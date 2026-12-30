import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem eval_map_evalRingHom_eq_evalEval (g : ℂ[X][X]) (z y : ℂ) :
    (g.map (evalRingHom z)).eval y = g.evalEval z y := by
  rw [eval_map, ← coe_evalEvalRingHom, evalEvalRingHom_eq]
  rfl

theorem separableRootCover_of_inputs : galoisActionAuxiliaryImplication := by
  intro hRo S g _hS hm hsep p hp
  have hdeg : ∀ z : Lf S, (g.map (evalRingHom z.1)).natDegree = g.natDegree ∧
      (g.map (evalRingHom z.1)).Separable := fun z => ⟨hm.natDegree_map _, hsep z.1 z.2⟩
  have hcont : ∀ k, Continuous fun z : Lf S => (g.map (evalRingHom z.1)).coeff k := by
    intro k
    simp only [coeff_map, coe_evalRingHom]
    exact (Polynomial.continuous _).comp continuous_subtype_val
  have hc := hRo (Lf S) g.natDegree (fun z => g.map (evalRingHom z.1)) hcont hdeg
  have hset : {w : Lf S × ℂ | g.evalEval w.1.1 w.2 = 0} =
      {w : Lf S × ℂ | (g.map (evalRingHom w.1.1)).eval w.2 = 0} := by
    ext w; simp only [Set.mem_ofPred_eq, eval_map_evalRingHom_eq_evalEval]
  have he : (p : _ → Lf S) = (fun w : {w : Lf S × ℂ // (g.map (evalRingHom w.1.1)).eval w.2 = 0} =>
      w.1.1) ∘ Homeomorph.setCongr hset := by
    funext w; simp [hp]; rfl
  refine ⟨he ▸ hc.comp_homeomorph _, fun x => ?_⟩
  have hne : g.map (evalRingHom x.1) ≠ 0 := (hm.map _).ne_zero
  have hfin := Polynomial.finite_setOfPred_isRoot hne
  refine Set.Finite.of_finite_image (f := fun w => w.1.2) ?_ ?_
  · refine hfin.subset ?_
    rintro _ ⟨w, hw, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hp] at hw
    have := w.2
    simp only [Set.mem_ofPred_eq, IsRoot.def]
    rw [eval_map_evalRingHom_eq_evalEval, ← hw]; exact this
  · intro a ha b hb hab
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hp] at ha hb
    apply Subtype.ext; apply Prod.ext
    · exact Subtype.ext (ha.trans hb.symm ▸ rfl)
    · exact hab

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
