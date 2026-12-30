import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.ReductionTorsion

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem compositeKeepsClassModLattice_of_ps (hPs : ThetaFunctionFourthStatement) : CompositeKeepsClassModLattice := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x s₁ h1O h11 h12 V'
  have hC0 : C.IsCurveModel := hC'.1
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hs0 : s₁.IsSpecializationOver (k0 K k Ω) := ov_of_ov_ptF C _ _ s₁ h1O
  have hG2 : C.IsGenericPointOver (k0 K k Ω) S.P₂ := hS'.2.2.2.2.2.1.1
  have hreg2 : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ S.P₂.1 := ((genericValuesStatement_holds p K k Ω hp hU C hC0 (k0 K k Ω)).2 S.P₂).1.1 hG2
  obtain ⟨s₂, hext, hrp⟩ := (placeDivisorEleventhStatement_of jR_holds p K k Ω hp hU C hC0 (k0 K k Ω) S.P₂ le_rfl hG2).1
    (TrivialSpecialization Ω) V' (trivialSpecialization_ov _)
  have hs2 : s₂.IsSpecializationOver (k0 K k Ω) := fun c hc => hext c hc c (trivialSpecialization_to c)
  obtain ⟨u, rd, rp, hR⟩ := jR_holds p K k Ω hp hU C hC0 s₂ hs2
  have hCt2 : PlaceSpecializesTo C (k0 K k Ω) s₂ S.P₂ V' := ct_of_reduction_eq C _ s₂ u rd rp hR _ _ (hrp u rd rp hR)
  refine ⟨SpecializationComposition.comp s₁ s₂, SpecializationComposition.specializationOver_comp hs0 hs2,
    fun f hf hfV => SpecializationComposition.to_comp (h11 f hf (hreg2 f hf)) (hCt2 f hf hfV),
    fun f hf hfV => SpecializationComposition.to_comp (h12 f hf (hreg2 f hf)) (hCt2 f hf hfV), ?_⟩
  set W : T.M := T.red s₁ (S.rep x) with hW
  have hu := reduction_sub_mem_lattice_of_values_extra_points hp hU hT' hPs (SpecializationComposition.comp s₁ s₂) (SpecializationComposition.specializationOver_comp hs0 hs2) (S.rep x)
    (T.red s₂ W) {W} (by
      intro n B hB hsum hDX hDZ hDF f hf
      have hRg := hf B hB hsum
      exact SpecializationComposition.to_comp (hRg.2 s₁ (S.rep x) hs0 (hDF W (Finset.mem_singleton_self W)))
        (hRg.2 s₂ W hs2 hDZ))
  have hm : ¬ p ∣ S.m := hS'.2.2.2.2.1
  have htor := red_rep_mem_torsion_of_diagonal_centre hp hU hT' S hπ hS' x s₁ S.P₂ hs0 h11 h12
  have hfl := PadicSections.G.PointFieldGenericSum.tors_le hT' hm htor (k0 K k Ω) hk0.1
  have hfix := PadicSections.G.ReductionFixedConstant.red_fix hT' hk0 _ hfl s₂ hs2
  rw [PadicSections.G.PointFieldHomFixed.cl_eq_iff] at hfix
  have e : T.red (SpecializationComposition.comp s₁ s₂) (S.rep x) - W =
      (T.red (SpecializationComposition.comp s₁ s₂) (S.rep x) - T.red s₂ W) + (T.red s₂ W - W) := by abel
  rw [e]
  exact T.Λ.add_mem hu hfix

end PadicSections.G
