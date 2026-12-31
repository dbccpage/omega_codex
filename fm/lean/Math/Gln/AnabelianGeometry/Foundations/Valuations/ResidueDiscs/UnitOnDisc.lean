import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.GoodReductionStatements
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.GaussRingUnits
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.ValueAsSum
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open PadicSections.B PadicSections.V

theorem discUnitReduction_holds : DiscUnitReduction := by
  intro E _ O F _ _ Fb _ _ S hS R f hfA hfv W hdisc P hP
  have : IsAlgClosed E := hS.1
  have hE := isClosedEquicharValuedField_closedRk1G hS
  have hreg : ∀ V : HPlace E F, R.Gr.RedAt V W → f ∈ V.1 := fun V hV =>
    (V.1.valuation_le_one_iff _).1 (hdisc V hV).le
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hfv
    exact zero_ne_one hfv
  have hiA : f⁻¹ ∈ R.Gr.A := by
    rw [← R.Gr.A.valuation_le_one_iff, map_inv₀, hfv, inv_one]
  have hiv : R.Gr.A.valuation f⁻¹ = 1 := by rw [map_inv₀, hfv, inv_one]
  have hireg : ∀ V : HPlace E F, R.Gr.RedAt V W → f⁻¹ ∈ V.1 := fun V hV => by
    rw [← V.1.valuation_le_one_iff, map_inv₀, hdisc V hV, inv_one]
  have h1 := (gauss_unit_reduction_on_residue_disc hS R W hfA hfv hreg).1
  have h2 := (gauss_unit_reduction_on_residue_disc hS R W hiA hiv hireg).1
  have hmul : R.Gr.red f * R.Gr.red f⁻¹ = 1 := by
    rw [Defs_red_mem _ hfA, Defs_red_mem _ hiA, ← map_mul]
    have he : (⟨f, hfA⟩ * ⟨f⁻¹, hiA⟩ : R.Gr.A) = 1 := Subtype.ext (mul_inv_cancel₀ hf0)
    rw [he, map_one]
  have hW1 : W.1.valuation (R.Gr.red f) = 1 := by
    have a1 := (W.1.valuation_le_one_iff _).2 h1
    have a2 := (W.1.valuation_le_one_iff _).2 h2
    have hp : W.1.valuation (R.Gr.red f) * W.1.valuation (R.Gr.red f⁻¹) = 1 := by
      rw [← map_mul, hmul, map_one]
    by_contra hne
    have hlt : W.1.valuation (R.Gr.red f) < 1 := lt_of_le_of_ne a1 hne
    have h4 := (mul_le_of_le_one_right' a2).trans_lt hlt
    rw [hp] at h4
    exact lt_irrefl _ h4
  refine ⟨hW1, ?_⟩
  have hdeg : P.deg = 1 := (PadicSections.V.CBaseT_base E F R.Gr.fun_F).2.2.2.2.2.1 P
  obtain ⟨a, ha⟩ := K.exists_const_valuation_sub_lt_one_of_deg_eq_one hdeg (hreg P hP)
  have haO : a ∈ O := K.value_mem_of_regular_on_residueDisc discUnitReductionVanishing_holds hE R.Gr R.nd R.h W hfA hreg hP ha
  refine ⟨a, haO, ha, ?_⟩
  have hcA : algebraMap E F a ∈ R.Gr.A := (R.Gr.int_iff a).2 haO
  have huA : f - algebraMap E F a ∈ R.Gr.A := R.Gr.A.sub_mem hfA hcA
  have hureg : ∀ V' : HPlace E F, R.Gr.RedAt V' W → f - algebraMap E F a ∈ V'.1 := fun V' hV' =>
    V'.1.sub_mem (hreg V' hV') (V'.2.1 a)
  have hred : R.Gr.red (f - algebraMap E F a) = R.Gr.red f -
      algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O ⟨a, haO⟩) := by
    rw [Defs_red_mem _ huA, Defs_red_mem _ hfA]
    have he : (⟨f - algebraMap E F a, huA⟩ : R.Gr.A) = ⟨f, hfA⟩ - ⟨algebraMap E F a, hcA⟩ := rfl
    rw [he, map_sub, R.Gr.res_const a haO]
  rw [← hred]
  have hle : R.Gr.A.valuation (f - algebraMap E F a) ≤ 1 := (R.Gr.A.valuation_le_one_iff _).2 huA
  rcases hle.lt_or_eq with hlt | heq
  · rw [Defs_red_mem _ huA, (R.Gr.res_eq_zero ⟨_, huA⟩).2 hlt, map_zero]
    exact zero_lt_one
  · exact (gauss_unit_reduction_on_residue_disc hS R W huA heq hureg).2.1 ⟨P, hP, ha⟩

end FrobeniusTraceConstantExtension
end G
end PadicSections
