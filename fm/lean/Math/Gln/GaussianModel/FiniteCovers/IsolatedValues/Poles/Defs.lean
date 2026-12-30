import Gln.GaussianModel.FiniteCovers.IsolatedValues.Hypotheses

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations Set Real Filter

structure Setting (Z : Flow) where
  Λ : Local Z
  f : Z → ℝ
  (a C V : ℕ)
  strength : Comb → ReadingData → ℕ → ℝ
  rules : Rules Λ f a strength C
  few (z) : (f '' {y | IsConj z y}).encard ≤ V

namespace Setting
variable {Z : Flow} (S : Setting Z)

open Classical in
def values (p : Nat.Primes) : Finset ℝ := if p ∈ S.Λ.good then (finite_of_encard_le_coe (S.few (S.Λ.cls p))).toFinset else ∅

theorem mem_values {p g} : g ∈ S.values p ↔ p ∈ S.Λ.good ∧ ∃ y, IsConj (S.Λ.cls p) y ∧ S.f y = g := by
  unfold values; split <;> simp [*, -isConj_iff]

theorem card_values (p) : (S.values p).card ≤ S.V := by
  unfold values; split
  · have := S.few (S.Λ.cls p)
    rwa [(finite_of_encard_le_coe this).encard_eq_coe_toFinset_card, Nat.cast_le] at this
  · simp

theorem mem_loud_iff_exists_not_silent {k η A q} : q ∈ deviatingPrimes S.Λ S.f k η A ↔ ∃ g ∈ S.values q, ¬k.Silent η A g := by
  simp only [mem_values]
  exact ⟨fun ⟨h, y, c, n⟩ => ⟨_, ⟨h, y, c, rfl⟩, n⟩, fun ⟨_, ⟨h, y, c, e⟩, n⟩ => ⟨h, y, c, e ▸ n⟩⟩

end Setting

theorem _root_.FiniteCoverTheory.Local.isPower_of_isConj {Z : Flow} {Λ : Local Z} {p z} (h : IsConj (Λ.cls p) z) : Λ.IsPower p z := ⟨1, one_pos, by rwa [pow_one]⟩

theorem pos_of_isConj_pow {Z : Flow} {Λ : Local Z} {p z} {r : ℕ} (h : IsConj (Λ.cls p ^ r) z) : Z.pos z = r * log p := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  simp [Z.pos_mul, Λ.pos_cls]

theorem pos_of_isConj {Z : Flow} {Λ : Local Z} {p z} (h : IsConj (Λ.cls p) z) : Z.pos z = log p := by
  simpa using pos_of_isConj_pow (r := 1) (by rwa [pow_one])

theorem log_prime_ge (p : Nat.Primes) : 1 / 2 ≤ log p :=
  le_trans (by have := one_sub_inv_le_log_of_pos two_pos; linarith) (log_le_log two_pos (mod_cast p.2.two_le))

theorem log_prime_pos (p : Nat.Primes) : 0 < log p := by linarith [log_prime_ge p]

theorem tendsto_log_prime : Tendsto (fun p : Nat.Primes => log p) cofinite atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite))

theorem finite_log_le (X : ℝ) : {p : Nat.Primes | log p ≤ X}.Finite := by simpa using tendsto_log_prime.eventually_gt_atTop X

theorem ncard_log_le (X : ℝ) : {p : Nat.Primes | log p ≤ X}.ncard ≤ exp X := by
  refine le_trans (Nat.cast_le.2 ?_) (Nat.floor_le (exp_pos X).le)
  refine (ncard_le_ncard_of_injOn (t := (Finset.Ioc 0 ⌊exp X⌋₊ : Finset ℕ)) (fun p : Nat.Primes => (p : ℕ)) (fun p h => ?_)
    Nat.Primes.coe_nat_injective.injOn).trans (by simp)
  simpa [p.2.pos] using Nat.le_floor ((log_le_iff_le_exp (mod_cast p.2.pos)).1 h)

def Sparse (A : Set Nat.Primes) : Prop := ∃ C : ℝ, ∀ X, {p ∈ A | log p ≤ X}.ncard ≤ C * exp (X / 8)

variable {α A : Type*} [CommMonoidWithZero A] (v : Nat.Primes → Finset α)

def FirstJumpProperty (ht : α → ℝ) : Prop := ∃ K ≥ (1 : ℝ), ∃ C : ℝ, ∀ H ≥ K, ∀ s ∈ Icc 1 H, ∀ T : Finset Nat.Primes,
  (∀ p ∈ T, log p ≤ H ∧ (∃ g ∈ v p, ht g ∈ Ioc (K * H) (2 * K * H)) ∧
    {q : Nat.Primes | log q ≤ log p - s ∧ ∃ g ∈ v q, H < ht g}.ncard ≤ exp (log p / 2)) → ∑ p ∈ T, log p ≤ exp (C * s)

structure Ordinary (ht : α → ℝ) (O : Set Nat.Primes) : Prop where
  sparse : Sparse Oᶜ
  le : ∃ C : ℕ, ∀ p ∈ O, ∀ g ∈ v p, ht g ≤ log p ^ C

def PartDvd (P d D : A) : Prop := ∃ e, IsRelPrime e P ∧ d ∣ D * e

def SecondJumpProperty (O : Set Nat.Primes) (den : α → A) (deg : A → ℝ) : Prop := ∃ C : ℕ, ∀ M : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (D P : A) (H s : ℝ),
  D ≠ 0 → P ≠ 0 → ¬IsUnit P → X ≤ H ^ M → deg P ≤ H → H ≤ X ^ M → s ∈ Icc (X ^ M)⁻¹ 1 →
  (∀ q ∈ O, log q ∈ Icc X (C * X) → ∀ g ∈ v q, deg (den g) ≤ H) → ∀ T : Finset Nat.Primes,
  (∀ p ∈ T, p ∈ O ∧ log p ∈ Icc (X / 8) X ∧ (∃ g ∈ v p, PartDvd P (den g) (D * P) ∧ PartDvd P (D * P) (den g)) ∧
    {q ∈ O | log q ≤ log p + s ∧ ∃ g ∈ v q, ¬PartDvd P (den g) (if log q < log p then D else D * P)}.ncard ≤ exp (log p / 2)) →
  ∑ p ∈ T, log p ≤ (2 * H / (s * deg P)) ^ C

end FiniteCoverTheory.Isolation
