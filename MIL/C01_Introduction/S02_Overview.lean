import MIL.Common

open Nat

-- These are pieces of data.
#check 2 + 2

def f (x : ℕ) :=
  x + 3

#check f

-- These are propositions, of type `Prop`.
#check 2 + 2 = 4

def FermatLastTheorem :=
  ∀ x y z n : ℕ, n > 2 ∧ x * y * z ≠ 0 → x ^ n + y ^ n ≠ z ^ n

#check FermatLastTheorem

-- These are proofs of propositions.
theorem easy : 2 + 2 = 4 :=
  rfl

#check easy

theorem hard : FermatLastTheorem :=
  sorry

#check hard
-- Here are some proofs.
example : ∀ m n : ℕ , Even n → Even (m * n) := fun m n ⟨k, (hk : n = k + k)⟩ ↦
  have hmn : m * n = m * k + m * k := by rw [hk, mul_add]
  show ∃ l, m * n = l + l from ⟨_, hmn⟩

example : ∀ m n : Nat, Even n → Even (m * n) :=
fun m n ⟨k, hk⟩ ↦ ⟨m * k, by rw [hk, mul_add]⟩

example : ∀ m n : Nat, Even n → Even (m * n) := by
  -- Say `m` and `n` are natural numbers, and assume `n = 2 * k`.
  rintro m n ⟨k, hk⟩
  -- We need to prove `m * n` is twice a natural number. Let's show it's twice `m * k`.
  use m * k
  -- Substitute for `n`,
  rw [hk]
  -- and now it's obvious.
  ring

example : ∀ m n : Nat, Even n → Even (m * n) := by
  rintro m n ⟨k, hk⟩; use m * k; rw [hk]; ring

example : ∀ m n : Nat, Even n → Even (m * n) := by
  intros; simp [*, parity_simps]

theorem and_commutative (p q : Prop) : p ∧ q → q ∧ p :=
  fun hpq : p ∧ q =>
  have hp : p := And.left hpq
  have hq : q := And.right hpq
  show q ∧ p from And.intro hq hp

/- Define some constants. -/

def m : ℕ := 1       -- m is a natural number
def n : ℕ := 0
def b1 : Bool := true  -- b1 is a Boolean
def b2 : Bool := false

#check ℕ × ℕ
#check (0,10)

#check ℕ

#check λ x => x + 5

-- Interesting how I can define a Lamda and currying

#check λ x: ℕ => λ y: ℕ => x + y

#eval (λ x => x +2) 2

#eval let y := 2 + 2; y

variable (α β γ : Type)
variable (g : β → γ) (f : α → β) (h : α → α)
variable (x : α)

def compose := g (f x)
def doTwice := h (h x)
def doThrice := h (h (h x))

#print compose


example (a b c : ℝ) : a * b * c = b * (a * c) := by
rw [mul_comm a b]
rw [mul_assoc b a c]


namespace MyRing
variable { R : Type* } [CommRing R]
variable (a b c d : R)

#check (add_assoc : ∀ a b c : R, a + b + c = a + (b + c))
example : a + b + c = a + (b + c) := by ring
#check (add_comm : ∀ a b : R, a + b = b + a)
example : a + b = b + a := by ring
#check (zero_add : ∀ a : R, 0 + a = a)
example : 0 + a = a := by ring
#check (neg_add_cancel : ∀ a : R,-a + a = 0)
example : 0 + a = a := by ring
#check (mul_assoc : ∀ a b c : R, a * b * c = a * (b * c))
example : a * b * c = a * (b * c) := by ring
#check (mul_one : ∀ a : R, a * 1 = a)
example : a * 1 = a := by ring
#check (one_mul : ∀ a : R, 1 * a = a)
example : 1 * a = a := by ring
#check (mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c)
example : a * (b + c) = a * b + a * c := by ring
#check (add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c)
example : (a + b) * c = a * c + b * c := by ring

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]
theorem add_neg_cancel (a : R) : a + -a = 0 := by rw [add_comm, neg_add_cancel]

#check MyRing.add_zero
#check add_zero


theorem neg_add_cancel_left (a b : R) : -a + (a + b) = b := by
  -- 1. ← add_assoc (backwards):
  --   - add_assoc says: a + b + c = a + (b + c) (left-to-right groups to the right)
  --   - Backwards: replaces a + (b + c) with a + b + c (groups to the left)
  --   - So -a + (a + b) becomes (-a + a) + b
  -- 2. neg_add_cancel (forwards, no arrow):
  --   - Replaces -a + a with 0
  --   - So (-a + a) + b becomes 0 + b
  -- 3. zero_add (forwards):
  --   - Replaces 0 + b with b
rw [← add_assoc, neg_add_cancel, zero_add]

theorem add_neg_cancel_right (a b : R): a + b + -b = a := by
  -- rw [add_assoc, add_neg_cancel, add_zero]
  -- 1. add_assoc: transforms a + b + -b into a + (b + -b)
  -- 2. add_neg_cancel (without ←): replaces b + -b with 0, giving a + 0
  -- 3. add_zero: simplifies a + 0 to a
rw [add_assoc, add_neg_cancel, add_zero]

theorem add_left_cancel (h : a + b = a + c) : b = c := by
  -- Given: a + b = a + c, prove: b = c
  -- Strategy: Apply -a + to both sides to cancel out the a on the left
  -- 1. ← neg_add_cancel_left a b (backwards): rewrites b as -a + (a + b)
  -- 2. h: substitutes a + b with a + c, giving -a + (a + c)
  -- 3. neg_add_cancel_left (forwards): simplifies -a + (a + c) to c
  -- Result: b = c
  rw [← neg_add_cancel_left a b, h, neg_add_cancel_left]
theorem add_right_cancel (h : a + b = c + b) : a = c := by
  -- Given: a + b = c + b, prove: a = c
  -- Strategy: Apply + -b to both sides to cancel out the b on the right
  -- 1. ← add_neg_cancel_right a b (backwards): rewrites a as a + b + -b
  -- 2. h: substitutes a + b with c + b, giving c + b + -b
  -- 3. add_neg_cancel_right (forwards): simplifies c + b + -b to c
  -- Result: a = c
  rw [← add_neg_cancel_right a b, h, add_neg_cancel_right]

end MyRing


example (x q : ℕ) : 37 * x + q = 37 * x + q := by
rfl
-- reflexivity: both sides are definitionally equal

example (x y : ℕ) (h : y = x + 7) : 2 * y = 2 * (x + 7) := by
rw [h]

theorem one_eq_succ_zero : 1 = Nat.succ 0 := by
rfl

theorem two_eq_succ_one : 2 = Nat.succ 1 := by
rfl

theorem three_eq_succ_two : 3 = Nat.succ 2 := by
rfl

theorem four_eq_succ_three : 4 = Nat.succ 3 := by
rfl

example : 2 = succ (succ 0) := by
rw [<- one_eq_succ_zero]

example (a b c : ℕ) : a + (b + 0) + (c + 0) = a + b + c := by
rw [Nat.add_zero, Nat.add_zero]
