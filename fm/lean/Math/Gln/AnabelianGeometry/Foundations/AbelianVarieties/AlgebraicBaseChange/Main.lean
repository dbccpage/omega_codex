import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.Axioms

noncomputable section

open Classical

namespace PadicSections.G.AlgebraicBaseChangeMain

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeConstants PadicSections.G.BaseChangeSections₂ PadicSections.G.BaseChangeAdjoin PadicSections.G.ConditionAscendsToExtension

theorem gc_up {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (T : ThetaVarietyData K Ω) {r : ℕ} (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M)
    (h : ZarhinThetaJacobians.PointsGenerateAfterReduction k T E z) : ZarhinThetaJacobians.PointsGenerateAfterReduction k (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) E z := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨a, b, s, hs, c⟩ := h1 i
    refine ⟨a, ?_, s, (ov_k0_self_iff s).2 hs, c⟩
    have : IntermediateField.adjoin k (T.fl (z i) : Set Ω) ≤ E i := (le_up_iff _ _).2 (fun x hx => b hx)
    exact this
  · have e : {x : T.M | ∃ (s : Sp Ω) (i : Fin r), s.IsSpecializationOver (k0 k k Ω) ∧ x = T.red s (z i)} =
        {x : T.M | ∃ (s : Sp Ω) (i : Fin r), s.IsSpecializationOver (k0 K k Ω) ∧ x = T.red s (z i)} := by
      ext x; simp only [Set.mem_ofPred_eq, ov_k0_self_iff (K := K)]
    have h3 : AddSubgroup.closure {x : T.M | ∃ (s : Sp Ω) (i : Fin r), s.IsSpecializationOver (k0 k k Ω) ∧ x = T.red s (z i)}
        ⊔ T.Λ = ⊤ := by rw [e]; exact h2
    exact h3

theorem bcK_of (hC0 : C0) : BcK := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT
  have hk : ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L := fun L hL => ((hC0 p K k Ω hp hU).2.1 L hL).1
  exact ⟨um_self_of_um hU, condition_ascends_to_extension hU hk T hT, fun n A => sec_k0 T n A, fun X => fx_upk_k0_iff T X,
    fun X => gen_k0 T h X, fun r E z hz => gc_up T E z hz⟩

end PadicSections.G.AlgebraicBaseChangeMain
