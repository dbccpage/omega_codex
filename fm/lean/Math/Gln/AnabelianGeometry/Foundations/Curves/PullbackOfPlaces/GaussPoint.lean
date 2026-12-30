import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.LocalDivisor
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXdF
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem valuation_eq_one_iff_mem_and_inv_mem₁₆ {K : Type} [Field K] (A : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  constructor
  · intro h
    refine ⟨(A.valuation_le_one_iff _).1 h.le, (A.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨h1, h2⟩
    have e : A.valuation x * A.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    have a1 := (A.valuation_le_one_iff _).2 h1
    have a2 := (A.valuation_le_one_iff _).2 h2
    refine le_antisymm a1 ?_
    by_contra hlt; push Not at hlt
    have h3 := lt_of_le_of_lt (mul_le_of_le_one_right' a2) hlt
    rw [e] at h3; exact lt_irrefl _ h3
theorem gs_comap_of_gs_map {E : Type} [Field E] [Algebra Ω E] (p : F →ₐ[Ω] E) {t : F} {U : ValuationSubring E}
    (h : LiesOverGaussPoint₂ b (p t) U) : LiesOverGaussPoint₂ b t (U.comap p.toRingHom) := by
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · rw [ValuationSubring.mem_comap]; show p (algebraMap Ω F c) ∈ U ↔ _; rw [AlgHom.commutes]; exact h.1 c
  · have hv := h.2 c hc
    have e : p t - algebraMap Ω E c = p (t - algebraMap Ω F c) := by rw [map_sub, AlgHom.commutes]
    rw [e] at hv
    have hx0 : t - algebraMap Ω F c ≠ 0 := fun h0 => by rw [h0, map_zero, map_zero] at hv; exact zero_ne_one hv
    rw [valuation_eq_one_iff_mem_and_inv_mem₁₆ _ hx0, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    rw [valuation_eq_one_iff_mem_and_inv_mem₁₆ _ ((map_ne_zero p).2 hx0)] at hv
    simpa [map_inv₀] using hv
end PXdF
end PadicSections.G.LocalCurveModels
