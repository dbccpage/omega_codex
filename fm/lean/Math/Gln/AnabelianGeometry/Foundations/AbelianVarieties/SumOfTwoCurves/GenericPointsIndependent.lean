import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.CompositumTranscendenceDegree
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.RationalLift
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.IndependentPoints
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.FiniteTranscendence
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section K

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem GenericPointsIndependent.exists_closure_point_field (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (P : C.CurvePlace₂) :
    ∃ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L ∧ C.ptF (k0 K k Ω) P ≤ L ∧
      ∀ a ∈ L, IsAlgebraic (C.ptF (k0 K k Ω) P) a := by
  have hC0 := c0_of p K k Ω hp hU
  have htr := trdeg_pointField_lt_aleph0 gn_holds₃ genericValuesStatement_holds hp hU C hC (k0 K k Ω) hC0.1.2 P
  obtain ⟨L, hL, hle, halg⟩ := hC0.2.2.1 _ _ htr htr
  exact ⟨L, hL, le_sup_left.trans hle, fun a ha => AlgebraicAscentPullback.alg_up (sup_le le_rfl le_rfl) (halg a ha)⟩

theorem GenericPointsIndependent.gpk (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {P V : C.CurvePlace₂}
    (hV : GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P V) : C.IsGenericPointOver (k0 K k Ω) V := by
  obtain ⟨L, hL, hle, halg⟩ := GenericPointsIndependent.exists_closure_point_field hp hU hC P
  exact generic_place_anti C ((le_pointField₄ C _ P).trans hle) V (hV L hL hle halg)

theorem GenericPointsIndependent.frA (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {P V : C.CurvePlace₂}
    (hP : C.IsGenericPointOver (k0 K k Ω) P) (hV : C.IsGenericPointOver (k0 K k Ω) V) {t : C.F} (ht0 : t ∈ C.F₀)
    (htc : t ∉ Set.range (algebraMap Ω C.F))
    (hy : Transcendental (C.ptF (k0 K k Ω) P) (C.vl V t)) : IndependentMovedPoints.Fr k C P V := by
  have htP : t ∈ P.1 := RationalPointLift.base_function_mem_generic_place hp hU hC hP ht0
  have htV : t ∈ V.1 := RationalPointLift.base_function_mem_generic_place hp hU hC hV ht0
  have hAx := (((genericValuesStatement_holds p K k Ω hp hU C hC (k0 K k Ω)).2 P).2.2.2 t
    (Subfield.subset_closure (Or.inl ht0)) htP htc).2
  have hBy := (((genericValuesStatement_holds p K k Ω hp hU C hC (k0 K k Ω)).2 V).2.2.2 t
    (Subfield.subset_closure (Or.inl ht0)) htV htc).2
  have hx : Transcendental (k0 K k Ω) (C.vl P t) :=
    (RationalPointLift.gpT hp hU hC _ P ht0 htc htP).mp hP
  unfold IndependentMovedPoints.Fr
  exact CompositumTranscendenceDegree.fr (k0 K k Ω) (C.ptF (k0 K k Ω) P) (C.ptF (k0 K k Ω) V) (le_pointField₄ C _ P)
    (C.vl P t) (C.vl V t) (RationalPointLift.value_mem_pointField₂ _ P ht0 htP) (RationalPointLift.value_mem_pointField₂ _ V ht0 htV) hAx hBy hx hy

theorem GenericPointsIndependent.frG (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {P V : C.CurvePlace₂}
    (hP : C.IsGenericPointOver (k0 K k Ω) P) (hV : GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P V) : IndependentMovedPoints.Fr k C P V := by
  obtain ⟨t, ht0, htc⟩ := Cv.exists_nonconstant_of_Md0 C hC
  obtain ⟨L, hL, hle, halg⟩ := GenericPointsIndependent.exists_closure_point_field hp hU hC P
  have hVL := hV L hL hle halg
  have hV0 := GenericPointsIndependent.gpk hp hU hC hV
  have htV : t ∈ V.1 := RationalPointLift.base_function_mem_generic_place hp hU hC hV0 ht0
  have hyL := (RationalPointLift.gpT hp hU hC L V ht0 htc htV).mp hVL
  exact GenericPointsIndependent.frA hp hU hC hP hV0 ht0 htc (AlgebraicTranscendentalTransfer.transc_down hle hyL)

end K

end PadicSections.G.Mv
