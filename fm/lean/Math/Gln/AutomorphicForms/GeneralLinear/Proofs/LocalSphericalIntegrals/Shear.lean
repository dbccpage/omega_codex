import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement

open MeasureTheory

namespace GeneralLinearForms.Proofs₂.SphericalIntegralShear

theorem main : GeneralLinearForms.LocalSphericalIntegrals.St_shear := by
  intro A ι _ _ _ _ μ _ _ p c hc h0 hdep
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => A) p
  have hE : MeasurePreserving e (Measure.pi fun _ => μ)
      ((Measure.pi fun _ : Subtype p => μ).prod (Measure.pi fun _ : {i // ¬p i} => μ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => μ) p
  let s : ({i // p i} → A) → {i // ¬p i} → A := fun u j => c (e.symm (u, 0)) j
  have hs : Measurable s := by
    refine measurable_pi_lambda fun j => ?_
    exact (measurable_pi_apply (j : ι)).comp
      (hc.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))
  let g : ({i // p i} → A) → ({i // ¬p i} → A) → ({i // ¬p i} → A) := fun u w => w + s u
  have hgm : Measurable (Function.uncurry g) := measurable_snd.add (hs.comp measurable_fst)
  have hg : ∀ u, Measure.map (g u) (Measure.pi fun _ : {i // ¬p i} => μ) = Measure.pi fun _ => μ :=
    fun u => map_add_right_eq_self _ (s u)
  have hS := MeasurePreserving.skew_product (MeasurePreserving.id (Measure.pi fun _ : Subtype p => μ))
    hgm (Filter.Eventually.of_forall hg)
  have hT := (MeasurePreserving.symm e hE).comp (hS.comp hE)
  have key : ∀ x, c (e.symm ((e x).1, 0)) = c x := by
    intro x
    apply hdep
    intro i hi
    show (e.symm ((e x).1, 0)) i = x i
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
  convert hT using 1
  funext x
  apply e.injective
  rw [Function.comp_apply, Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · show x i + c x i = x i
    rw [h0 x i i.2, add_zero]
  · show x j + c x j = x j + c (e.symm ((e x).1, 0)) j
    rw [key]

end GeneralLinearForms.Proofs₂.SphericalIntegralShear
