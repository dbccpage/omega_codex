import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PolarPartGaps
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def ExistsFunctionPolarAtDiscCentre : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (j : Fin (r + 1)) (n : ℕ),
  ∃ x : F, S.C.co (X.ex x) j (-((n : ℤ) + 1)) ≠ 0 ∧ (∀ i < -((n : ℤ) + 1), S.C.co (X.ex x) j i = 0) ∧
    ∀ j', j' ≠ j → ∀ i < (0 : ℤ), S.C.co (X.ex x) j' i = 0

theorem gapPartIndependentOfLift_of_existsFunctionPolar (hPf : ExistsFunctionPolarAtDiscCentre) : GapPartIndependentOfLift := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X s _ _ _ _ ζ₁ ζ₂ s₁ s₂ hZ₁ hZ₂ hex₁ hex₂
  have hsy : ∀ (ζ : S.K ≃+* S.K) (s' : Module.End ℚ_[l] S.Z), AutomorphismActsOnCover S ζ s' → (∀ x, X.ex (s.σ x) = ζ (X.ex x)) →
      ∀ c y, ζ.symm (S.C.c c * X.ex y) = S.C.c c * X.ex (s.σ.symm y) := by
    intro ζ s' hZ hex c y
    rw [RingEquiv.symm_apply_eq, map_mul, hZ.2.2.1 c, ← hex, RingEquiv.apply_symm_apply]
  let δ : S.K →+ S.K := AddMonoidHom.mk' (fun x => S.C.h (ζ₁.symm x) - S.C.h (ζ₂.symm x)) (by
    intro x y; simp only [map_add]; abel)
  have hδ : ∀ x, δ x = S.C.h (ζ₁.symm x) - S.C.h (ζ₂.symm x) := fun x => rfl
  have hB : ∀ x ∈ S.C.B, δ x = 0 := by
    intro x hx
    have h1 : S.C.h (ζ₁.symm x) = 0 := gapPart_of_mem_B S.C.toCe ((hZ₁.2.1 x).2.2 hx)
    have h2 : S.C.h (ζ₂.symm x) = 0 := gapPart_of_mem_B S.C.toCe ((hZ₂.2.1 x).2.2 hx)
    rw [hδ, h1, h2, sub_self]
  have hA : ∀ x ∈ S.C.A, δ x = 0 := by
    intro x hx
    have h1 : S.C.h (ζ₁.symm x) = 0 := gapPart_of_mem_A S.C.toCe ((hZ₁.2.1 x).2.1 hx)
    have h2 : S.C.h (ζ₂.symm x) = 0 := gapPart_of_mem_A S.C.toCe ((hZ₂.2.1 x).2.1 hx)
    rw [hδ, h1, h2, sub_self]
  have hP : ∀ (j : Fin (r + 1)) (n : ℕ) (c : ℂ_[l]), ∃ y, δ y = 0 ∧ S.C.co y j (-((n : ℤ) + 1)) = c ∧
      (∀ i < -((n : ℤ) + 1), S.C.co y j i = 0) ∧ ∀ j', j' ≠ j → ∀ i < (0 : ℤ), S.C.co y j' i = 0 := by
    intro j n c
    obtain ⟨x, hx0, hxb, hxo⟩ := hPf l f r k ρ R Ω κ P b S F M τ X j n
    refine ⟨S.C.c (c * (S.C.co (X.ex x) j (-((n : ℤ) + 1)))⁻¹) * X.ex x, ?_, ?_, ?_, ?_⟩
    · rw [hδ, hsy ζ₁ s₁ hZ₁ hex₁, hsy ζ₂ s₂ hZ₂ hex₂, sub_self]
    · rw [Q.co_c_mul_eq_mul_co S.C.toLr, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    · intro i hi; rw [Q.co_c_mul_eq_mul_co S.C.toLr, hxb i hi, mul_zero]
    · intro j' hj' i hi; rw [Q.co_c_mul_eq_mul_co S.C.toLr, hxo j' hj' i hi, mul_zero]
  intro x
  have e : δ x = δ (S.C.h x) := by
    conv_lhs => rw [← (S.C.sp x).1]
    rw [map_add, map_add, hA _ (projection_A_mem_A S.C.toCe x), hB _ (projection_B_mem_B S.C.toCe x), zero_add, zero_add]
  have h0 : δ x = 0 := by rw [e]; exact additive_gapPart_eq_zero S.C δ hB hP x
  rw [hδ] at h0
  exact sub_eq_zero.1 h0

end PadicSections.G.LocalCurveModels
