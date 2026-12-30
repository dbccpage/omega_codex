import Gln.GaussianModel.FiniteCovers.Defs
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations Set Real

structure ReadingData where
  ι : Type
  [fintype : Fintype ι]
  B : ℕ
  pos : 0 < B
  β : ι → ℝ

attribute [instance] ReadingData.fintype

structure Push where
  κ : Type
  [fintype : Fintype κ]
  [nonempty : Nonempty κ]
  u : κ → ℝ

attribute [instance] Push.fintype Push.nonempty

namespace Push

def entropy (u : Push) : ℝ := log (Fintype.card u.κ)

open Classical in
def long {ι : Type} [Fintype ι] (t : ℕ) (s : ι → ℝ) : Push := { κ := ι → Fin (2 ^ t), u := fun x => ∑ l, (x l : ℕ) * s l }

def IsLong (u : Push) (n : ℕ) (Q : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (t : ℕ) (s : ι → ℝ),
  u = long t s ∧ Q * log n ≤ t ∧ t ≤ n ∧ Fintype.card ι ≤ n ∧ ∀ l, |s l| ≤ 4 ^ n

end Push

namespace ReadingData
variable (k : ReadingData)

instance : NeZero k.B := ⟨k.pos.ne'⟩

def read (x : ℝ) (l : k.ι) : ZMod k.B := ⌊k.β l * x⌋

def shift (x : ℝ) (l : k.ι) : ZMod k.B := round (k.β l * x)

def cap : ℝ := Fintype.card k.ι * log k.B

def Tame (n : ℕ) : Prop := ∀ l, |k.β l| ∈ Icc (2 ^ (-(n / 4 : ℝ))) (2 ^ (n / 4 : ℝ))

def Full (n : ℕ) (η : ℝ) : Prop := ∀ x c : ℝ, |c| ∈ Icc (2 ^ (-(n / 8 : ℝ))) (2 ^ (n / 8 : ℝ)) → ∀ y,
  {j : ℕ | j < 4 ^ n ∧ k.read (x + c * j / 2 ^ n) = y}.ncard ≤ 4 ^ n * exp (η - k.cap)

def IsLong (n : ℕ) (Q : ℝ) : Prop := k.cap = 0 ∨ ∃ t : ℕ, k.B = 2 ^ t ∧ Q * log n ≤ t ∧ k.Full n (k.cap / Q)

def Sharp (η : ℝ) (S : Set ℝ) (g : ℝ) : Prop := ∃ ε ≥ 0, Fintype.card k.ι * √ε ≤ η ∧
  ∀ u ∈ S, ∀ l, |k.β l * (u * g) - round (k.β l * (u * g))| ≤ ε

structure Silent (η : ℝ) (S : Set ℝ) (g : ℝ) : Prop where
  sharp : k.Sharp η S g
  few : ((fun u => k.shift (u * g)) '' S).ncard ≤ exp η

structure Audible (η : ℝ) (u : Push) (g : ℝ) : Prop where
  sharp : k.Sharp η (range u.u) g
  injective : Function.Injective fun x => k.shift (u.u x * g)

end ReadingData

def toleranceBound (b : ℕ) : ℝ := ((b : ℝ) ^ 8)⁻¹

structure Comb where
  (b J : ℕ)
  ℓ : ℝ
  (ξ h : Fin J → ℝ)
  two_le : 2 ≤ b
  ℓ_pos : 0 < ℓ
  ℓ_le : ℓ ≤ toleranceBound b
  h_pos (i) : 0 < h i
  apart {i j} : i < j → ξ i + 2 * ℓ ≤ ξ j
  mass_le (i) : h i * ℓ ≤ 2 * b * toleranceBound b
  total : ∑ i, h i * ℓ = 2 * b

structure Comb.Bounded (c : Comb) (Q : ℝ) : Prop where
  b : 2 * c.b + 2 ≤ Q
  J : c.J ≤ Q
  ℓ : Q⁻¹ ≤ c.ℓ
  h (i) : c.h i ∈ Icc Q⁻¹ Q
  ξ (i) : exp |c.ξ i| ≤ Q

theorem tolerance_pos₂ {b : ℕ} (h : 0 < b) : 0 < toleranceBound b := by unfold toleranceBound; positivity

theorem tolerance_le_half {b : ℕ} (h : 2 ≤ b) : toleranceBound b ≤ 1 / 2 := by
  have : (2 : ℝ) ≤ b := by exact_mod_cast h
  rw [toleranceBound, one_div]; gcongr
  exact this.trans (le_self_pow₀ (by linarith) (by norm_num))

def Comb.regular {b : ℕ} (hb : 2 ≤ b) {s : ℝ} (hs : 0 < s) : Comb where
  b := b
  J := b ^ 8
  ℓ := toleranceBound b * min s 1
  ξ i := (i : ℕ) * s
  h _ := 2 * b / min s 1
  two_le := hb
  ℓ_pos := mul_pos (tolerance_pos₂ (by omega)) (lt_min hs one_pos)
  ℓ_le := mul_le_of_le_one_right (tolerance_pos₂ (by omega)).le (min_le_right ..)
  h_pos _ := by have : 0 < b := by omega
                positivity
  apart {i j} h := by
    have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    nlinarith [tolerance_le_half hb, min_le_left s 1, lt_min hs one_pos]
  mass_le _ := by have := lt_min hs one_pos; apply le_of_eq; field_simp
  total := by
    have := lt_min hs one_pos
    have : 0 < b := by omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, toleranceBound]; push_cast; field_simp

structure IsChain (k : ℕ → ReadingData) (L n : ℕ) (δ : ℝ) : Prop where
  pos : 0 < (k 0).cap
  le : (k 0).cap ≤ n
  last : (k L).cap = 0
  tame : ∀ j ≤ L, (k j).Tame n
  full : ∀ j ∈ Ioo 0 L, (k j).Full n (δ * (k 0).cap)
  determines : ∀ j < L, Function.FactorsThrough (k (j + 1)).read (k j).read

variable {Z : Flow} (Λ : Local Z) (f : Z → ℝ)

def deviatingPrimes (k : ReadingData) (η : ℝ) (S : Set ℝ) : Set Nat.Primes := {q ∈ Λ.good | ∃ y, IsConj (Λ.cls q) y ∧ ¬k.Silent η S (f y)}

structure Isolates (b : ℕ) (s : ℝ) (n : ℕ) (η : ℝ) (k k' : ReadingData) (z : Z) (u : Push) : Prop where
  entropy : u.entropy = k.cap - k'.cap
  small (x) : |u.u x| ≤ 2 ^ (n / 2 : ℝ)
  audible : k.Audible η u (f z)
  silent : k'.Silent η (range u.u) (f z)
  others : ∃ E : Finset Nat.Primes, (∑ q ∈ E, log q / q ≤ toleranceBound b * min s 1 ∨ E.card ≤ 2 * exp (Z.pos z / 2)) ∧
    (∀ q ∈ deviatingPrimes Λ f k η (range u.u), Z.pos z - log q ∈ Icc (s / 2) (b ^ 8 * s) → q ∈ E) ∧
    ∀ q ∈ deviatingPrimes Λ f k' η (range u.u), log q - Z.pos z ∈ Icc (s / 2) (b ^ 8 * s) → q ∈ E

def IsRangeCovering (S : Set ℝ) (n' n'' : ℕ) : Prop := ∀ x ∈ Icc (0 : ℝ) (2 ^ (n'' + 1)), ∃ u ∈ S, |u - x| ≤ 2 ^ (n' / 2 : ℝ)

def FewDeviatingPrimes (k : ReadingData) (η : ℝ) (S : Set ℝ) (Q : ℝ) (C : ℕ) : Prop :=
  ∀ x ∈ Icc 1 (Q ^ C), {q ∈ deviatingPrimes Λ f k η S | (q : ℝ) ≤ x}.ncard ≤ Q * x ^ (1 / 4 : ℝ)

variable (a : ℕ) (strength : Comb → ReadingData → ℕ → ℝ) (C : ℕ)

def Lemma71 : Prop := ∀ ⦃c : Comb⦄ ⦃k : ReadingData⦄ ⦃n : ℕ⦄ ⦃Q : ℝ⦄, C ≤ c.b → C ≤ n → c.Bounded Q → C * a * log Q ≤ n → 0 < k.cap →
  k.Full n (k.cap / C) → k.cap / (C * n) ≤ strength c k n

def Proposition74 : Prop := ∀ ⦃b : ℕ⦄ (hb : 2 ≤ b) ⦃s : ℝ⦄ (hs : 0 < s) ⦃k : ℕ → ReadingData⦄ ⦃L n : ℕ⦄ ⦃Q : ℝ⦄, IsChain k L n (toleranceBound b) →
  C * L / b ≤ strength (.regular hb hs) (k 0) n → C ≤ b → b ^ C ≤ 2 ^ n → b ≤ Q → s⁻¹ ≤ Q → exp (b ^ 8 * s) ≤ Q → C * a * log Q ≤ n →
  (a = 0 ∨ n ≤ Q ∨ ∀ j < L, (k j).IsLong n (Q ^ C)) → ∀ T : Finset Nat.Primes,
  (∀ p ∈ T, p ∈ Λ.good ∧ ∃ z, Λ.IsPower p z ∧ C * a * Z.pos z ≤ n ∧ ∀ j < L, ∃ u : Push,
    Isolates Λ f b s n (toleranceBound b * (k 0).cap) (k j) (k (j + 1)) z u ∧ (a = 0 ∨ n ≤ Q ∨ u.IsLong n (Q ^ C))) → ∑ p ∈ T, log p ≤ Q ^ C

def Proposition75 : Prop := ∀ p ∈ Λ.good, ∀ b ≥ C, ∃ (c : Comb) (Q : ℕ), c.b = b ∧ 0 < Q ∧ ∀ r ≥ Q, ∀ ⦃z⦄, IsConj (Λ.cls p ^ r) z →
  ∀ ⦃k : ReadingData⦄ ⦃u : Push⦄ ⦃n : ℕ⦄, Q ≤ n → C * a * Z.pos z ≤ n → k.cap ∈ Ioc 0 (n : ℝ) → k.Tame n → (a = 0 ∨ k.IsLong n Q ∧ u.IsLong n Q) →
  C / b ≤ strength c k n → u.entropy = k.cap → (∀ x, |u.u x| ≤ 2 ^ (n / 2 : ℝ)) →
  {q ∈ deviatingPrimes Λ f k (toleranceBound b * k.cap) (range u.u) | log q ≤ Z.pos z + Q * log p}.ncard ≤ exp (Z.pos z / 2) → ¬k.Audible (toleranceBound b * k.cap) u (f z)

variable {Λ f a strength C} in
theorem Proposition75.wide (h : Proposition75 Λ f a strength C) : ∀ p ∈ Λ.good, ∀ b ≥ C, ∃ (c : Comb) (Q : ℕ), c.b = b ∧ 0 < Q ∧ ∀ r ≥ Q, ∀ ⦃z⦄,
    IsConj (Λ.cls p ^ r) z → ∀ ⦃k : ReadingData⦄ ⦃u : Push⦄ ⦃n : ℕ⦄, Q ≤ n → C * a * Z.pos z ≤ n → k.cap ∈ Ioc 0 (n : ℝ) → k.Tame n →
    (a = 0 ∨ k.IsLong n Q ∧ u.IsLong n Q) → C / b ≤ strength c k n → u.entropy = k.cap → (∀ x, |u.u x| ≤ 2 ^ (n / 2 : ℝ)) →
    {q ∈ deviatingPrimes Λ f k (toleranceBound b * k.cap) (range u.u) | log q ≤ 2 * Z.pos z}.ncard ≤ exp (Z.pos z / 2) → ¬k.Audible (toleranceBound b * k.cap) u (f z) := by
  intro p good b l
  obtain ⟨c, Q, e, pos, H⟩ := h p good b l
  refine ⟨c, Q, e, pos, fun r big z conj k u n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ few => H r big conj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ (le_trans ?_ few)⟩
  have : Q * log p ≤ Z.pos z := by obtain ⟨y, rfl⟩ := isConj_iff.1 conj; simp [Z.pos_mul, Λ.pos_cls]; gcongr
  exact Nat.cast_le.2 (ncard_le_ncard (fun q m => ⟨m.1, by linarith [m.2]⟩)
    (((finite_Iic ⌊exp (2 * Z.pos z)⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset fun q m => Nat.le_floor (le_exp_of_log_le m.2)))

def Proposition81 : Prop := ∀ ⦃c : Comb⦄ ⦃k : ReadingData⦄ ⦃I : ℕ⦄ (N : ℕ → ℕ) (Q δ : ℕ → ℝ), C ≤ c.b → 0 < I → k.cap ∈ Ioc 0 (N 0 : ℝ) → k.Tame (N 0) →
  k.Full (N I) (k.cap / C) → ∑ i ∈ Finset.range I, (√(δ i) + (Q i)⁻¹) ≤ (C : ℝ)⁻¹ →
  (∀ i < I, 2 * N i ≤ N (i + 1) ∧ c.Bounded (Q i) ∧ N (i + 1) ≤ Q i * k.cap ∧ Q i ^ C ≤ 2 ^ N i ∧ (a = 0 ∨ N I ≤ Q i) ∧
    ∃ S, IsRangeCovering S (N i) (N (i + 1)) ∧ FewDeviatingPrimes Λ f k (δ i * k.cap) S (Q i) C) → k.cap / (C * N 0) ≤ strength c k (N I)

def Proposition81Long : Prop := ∀ ⦃c : Comb⦄ ⦃k : ReadingData⦄ ⦃n₀ n t : ℕ⦄ ⦃Q : ℝ⦄ (s : Fin ((n - n₀) / t + 2) → ℝ), C ≤ c.b → k.cap ∈ Ioc 0 (n₀ : ℝ) →
  k.Tame n₀ → k.IsLong n (Q ^ C) → 2 * n₀ ≤ n → c.Bounded Q → n ≤ Q * k.cap → Q ^ C * log n ≤ t → Q ^ C * t ≤ k.cap →
  (∀ l, |s l - 2 ^ (n₀ + l * t) / 2 ^ t| ≤ 2 ^ (n₀ / 2 : ℝ)) → FewDeviatingPrimes Λ f k (k.cap / C) (range (Push.long t s).u) Q C →
  k.cap / (C * n₀) ≤ strength c k n

structure Rules : Prop where
  two_le : 2 ≤ C
  lemma71 : Lemma71 a strength C
  proposition74 : Proposition74 Λ f a strength C
  proposition75 : Proposition75 Λ f a strength C
  proposition81 : Proposition81 Λ f a strength C
  proposition81Long : Proposition81Long Λ f strength C

end FiniteCoverTheory.Isolation
