import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.Statements₅

open PadicSections.G.ThetaVarieties

def dd {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (F : IntermediateField K Ω) (n : ℕ) : ℕ :=
  Module.finrank F (Submodule.span F (T.Sec F n 0))

def SectionCountCardinality : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ m : ℕ, 2 ≤ m → ¬ p ∣ m → Nat.card (T.TorsionQuotient m) = dd T (k0 K k Ω) (m ^ 2)

def SectionCountPower : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ m : ℕ, ¬ p ∣ m → ∀ j : ℕ, Nat.card (T.TorsionQuotient (m ^ j)) = Nat.card (T.TorsionQuotient m) ^ j

def SectionCountPositivity : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ m : ℕ, ¬ p ∣ m → 1 ≤ Nat.card (T.TorsionQuotient m)

def PUp : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → dd T (k0 K k Ω) n ≤ (C * n) ^ h

def SectionCountLowerBound : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∃ E : ℕ, ∀ n : ℕ, 2 ≤ n → n ^ h ≤ E * dd T (k0 K k Ω) n

def PSq : Prop := ∀ a b C E : ℕ, 1 ≤ b → (∀ j : ℕ, 1 ≤ j → a ^ j ≤ C * b ^ j) →
  (∀ j : ℕ, 1 ≤ j → b ^ j ≤ E * a ^ j) → a = b

theorem glue (hC : SectionCountCardinality) (hP : SectionCountPower) (hQ : SectionCountPositivity) (hU : PUp) (hL : SectionCountLowerBound) (hS : PSq) : ThetaFunctionFifthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT m hpm
  have hm0 : m ≠ 0 := by rintro rfl; exact hpm (dvd_zero p)
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have hm1 : m = 1 := by omega
    subst hm1
    have e := hP p K k Ω hp hUm h T hT 1 hpm 2
    have q := hQ p K k Ω hp hUm h T hT 1 hpm
    simp only [one_pow] at e ⊢
    generalize Nat.card (T.TorsionQuotient 1) = c at e q ⊢
    have : c * 1 = c * c := by rw [mul_one]; nth_rewrite 1 [e]; ring
    exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
  · obtain ⟨C, hCu⟩ := hU p K k Ω hp hUm h T hT
    obtain ⟨E, hEl⟩ := hL p K k Ω hp hUm h T hT
    have hpj : ∀ j, ¬ p ∣ m ^ j := fun j hd => hpm (hp.dvd_of_dvd_pow hd)
    have h2j : ∀ j, 1 ≤ j → 2 ≤ m ^ j := fun j hj =>
      le_trans hm (Nat.le_self_pow (by omega) m)
    have key : ∀ j, 1 ≤ j → Nat.card (T.TorsionQuotient m) ^ j = dd T (k0 K k Ω) ((m ^ j) ^ 2) := fun j hj => by
      rw [← hP p K k Ω hp hUm h T hT m hpm j]
      exact hC p K k Ω hp hUm h T hT (m ^ j) (h2j j hj) (hpj j)
    have h22 : ∀ j, 1 ≤ j → 2 ≤ (m ^ j) ^ 2 := fun j hj =>
      le_trans (h2j j hj) (Nat.le_self_pow (by norm_num) _)
    have hb : ∀ j, (m ^ (2 * h)) ^ j = ((m ^ j) ^ 2) ^ h := fun j => by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    apply hS _ _ (C ^ h) E (Nat.one_le_pow _ _ (by omega))
    · intro j hj
      rw [key j hj, hb j]
      calc dd T (k0 K k Ω) ((m ^ j) ^ 2) ≤ (C * (m ^ j) ^ 2) ^ h := hCu _ (h22 j hj)
        _ = C ^ h * ((m ^ j) ^ 2) ^ h := mul_pow _ _ _
    · intro j hj
      rw [key j hj, hb j]
      exact hEl _ (h22 j hj)

end PadicSections.G.Statements₅
