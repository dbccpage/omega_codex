import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.EchelonForm
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Subalgebra
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem equalReductionCongruentExpansion_isAwayFromConstantTerms (h0 : L0) (h1 : M1) : EqualReductionCongruentExpansion := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X f a hf ha hr j n
  have he : X.e f j n - X.e a j n = X.e (f - a) j n := by rw [echelonSpanning_sub h0]; rfl
  rw [he]
  have hx : f - a ∈ M.V (X.w j).1 := sub_mem (hf _) (ha _)
  have hrx : M.red (X.w j).1 (f - a) = 0 := by rw [IntegralClosureSubalgebra.red_sub (hf _) (ha _), hr, sub_self]
  by_cases hx0 : f - a = 0
  · rw [hx0, discExpansion_zero h0 X]; simp
  obtain ⟨c, hc⟩ := (h1 l Ω κ F b M M.t (Or.inl rfl)).2.1 (X.w j).1 (f - a) hx0
  have hnu : ¬ IsUnit (⟨f - a, hx⟩ : M.V (X.w j).1) := fun hu => by
    have hu' := hu.map (M.R (X.w j).1)
    rw [← IntegralClosureSubalgebra.red_of hx, hrx] at hu'
    exact not_isUnit_zero hu'
  have hv : (M.V (X.w j).1).valuation (f - a) < 1 :=
    (ValuationSubring.valuation_lt_one_iff _ _).1 ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hnu))
  have hcv : 1 < (M.V (X.w j).1).valuation (algebraMap Ω F c) := by
    rw [map_mul] at hc
    by_contra hle
    push_neg at hle
    have hlt : (M.V (X.w j).1).valuation (algebraMap Ω F c) * (M.V (X.w j).1).valuation (f - a) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hle) hv
    rw [hc] at hlt
    exact lt_irrefl _ hlt
  have hcO : c ∉ b.O := fun hcO => by
    have hG' : LiesOverGaussPoint₂ b M.t (M.V (X.w j).1) := (M.ff.2.2.2 _).2 ⟨_, rfl⟩
    have hm := (hG'.1 c).2 hcO
    exact not_lt.2 (((M.V (X.w j).1).valuation_le_one_iff _).2 hm) hcv
  have hjc : 1 < ‖b.j c‖ := by
    by_contra h
    push_neg at h
    exact hcO ((b.ok.2.2.1 c).2 h)
  have hy : algebraMap Ω F c * (f - a) ∈ M.V (X.w j).1 := ((M.V (X.w j).1).valuation_le_one_iff _).1 hc.le
  have hb := ((X.xp.2 _).2.2 j).1.1 hy n
  rw [echelonSpanning_smul h0, norm_mul] at hb
  by_contra hge
  push_neg at hge
  have h2 : ‖b.j c‖ * 1 ≤ ‖b.j c‖ * ‖X.e (f - a) j n‖ := mul_le_mul_of_nonneg_left hge (norm_nonneg _)
  linarith
end PadicSections.G.LocalCurveModels
