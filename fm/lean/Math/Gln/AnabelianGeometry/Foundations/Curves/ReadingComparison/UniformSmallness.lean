import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsV1
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {N : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K}
theorem coeff_const_mul_smallness (s : ℂ_[l]) (y : K) (j : Fin (r + 1)) (n : ℤ) : C.co (C.c s * y) j n = s * C.co y j n := by
  have h := C.mu (C.c s) y j n
  have h2 : HasSum (fun i : ℤ => C.co (C.c s) j i * C.co y j (n - i)) (s * C.co y j n) := by
    convert hasSum_single (0 : ℤ) (fun i hi => ?_) using 1
    · simp [C.cs]
    · simp [C.cs, hi]
  exact h.unique h2
theorem exists_uniform_coeff_bound_lt_one (X' : ModelInDiscsAtInfinity N τ C) (i₀ : Fin N.n) (a : F) (ha : a ∈ N.V i₀) (h0 : N.red i₀ a = 0) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ ∀ j, (X'.w j).1 = i₀ → ∀ n, ‖C.co (X'.ex a) j n‖ ≤ γ := by
  by_cases ha0 : a = 0
  · refine ⟨0, le_rfl, zero_lt_one, fun j _ n => ?_⟩
    rw [ha0, map_zero, map_zero]; simp
  obtain ⟨c, hc⟩ := LtL_holds N i₀ a ha0
  have hG : LiesOverGaussPoint₂ b N.t (N.V i₀) := (N.ff.2.2.2 (N.V i₀)).2 ⟨i₀, rfl⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hred : N.R i₀ ⟨a, ha⟩ = 0 := by
    have : N.red i₀ a = N.R i₀ ⟨a, ha⟩ := by unfold GaussModel.red; rw [dif_pos ha]
    rw [← this]; exact h0
  have hnu : ¬ IsUnit (⟨a, ha⟩ : N.V i₀) := by
    intro hu
    have := (hu.map (N.R i₀))
    rw [hred] at this
    exact not_isUnit_zero this
  have hlt : (N.V i₀).valuation a < 1 := by
    have := (ValuationSubring.valuation_lt_one_iff (N.V i₀) ⟨a, ha⟩).1 hnu
    simpa using this
  have hca : algebraMap Ω F c * a ∈ N.V i₀ := by
    rw [← ValuationSubring.valuation_le_one_iff, hc]
  have hca0 : algebraMap Ω F c * a ≠ 0 := by
    intro h; rw [h, map_zero] at hc; exact zero_ne_one hc
  have hdv : (N.V i₀).valuation (algebraMap Ω F c⁻¹) < 1 := by
    have e : algebraMap Ω F c⁻¹ = a * (algebraMap Ω F c * a)⁻¹ := by
      rw [map_inv₀]; field_simp
    rw [e, map_mul, map_inv₀, hc, inv_one, mul_one]; exact hlt
  have hdO : c⁻¹ ∈ b.O := (hG.1 c⁻¹).1 ((ValuationSubring.valuation_le_one_iff _ _).1 hdv.le)
  have hd : ‖b.j c⁻¹‖ < 1 := by
    rcases ((b.ok.2.2.1 c⁻¹).1 hdO).lt_or_eq with h | h
    · exact h
    exfalso
    have hcO : c ∈ b.O := by
      apply (b.ok.2.2.1 c).2
      have : ‖b.j c‖ * ‖b.j c⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, norm_one]
      rw [h, mul_one] at this; exact this.le
    have hcV := (hG.1 c).2 hcO
    have hdV := (hG.1 c⁻¹).2 hdO
    have hu : IsUnit (⟨algebraMap Ω F c⁻¹, hdV⟩ : N.V i₀) :=
      IsUnit.of_mul_eq_one (b := (⟨algebraMap Ω F c, hcV⟩ : N.V i₀)) (Subtype.ext (by
        show algebraMap Ω F c⁻¹ * algebraMap Ω F c = 1
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]))
    have := (ValuationSubring.valuation_lt_one_iff (N.V i₀) ⟨_, hdV⟩).2 hdv
    exact this hu
  refine ⟨‖b.j c⁻¹‖, norm_nonneg _, hd, fun j hj n => ?_⟩
  have e : a = algebraMap Ω F c⁻¹ * (algebraMap Ω F c * a) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
  have hx := X'.xp
  rw [e, map_mul, hx.1, coeff_const_mul_smallness, norm_mul]
  have hb : ‖C.co (X'.ex (algebraMap Ω F c * a)) j n‖ ≤ 1 := by
    have h4 := ((hx.2.2 (algebraMap Ω F c * a)).2.2.2 j).1
    rw [hj] at h4
    exact h4.1 hca n
  calc ‖b.j c⁻¹‖ * ‖C.co (X'.ex (algebraMap Ω F c * a)) j n‖ ≤ ‖b.j c⁻¹‖ * 1 :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ‖b.j c⁻¹‖ := mul_one _
end PXsV1
end PadicSections.G.LocalCurveModels
