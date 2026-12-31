import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IwasawaIntegrationMatrices

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula

theorem map_withDensity_of {α : Type} [MeasurableSpace α] (M : Measure α) (ρ : α → ℝ≥0∞) (hρ : Measurable ρ)
    (L Li : α → α) (hL : Measurable L) (hLi : Measurable Li) (hli : ∀ x, Li (L x) = x) (c e : ℝ≥0∞)
    (hM : M.map L = c • M) (he : ∀ x, ρ (Li x) = e * ρ x) :
    (M.withDensity ρ).map L = (c * e) • M.withDensity ρ := by
  ext s hs
  rw [Measure.map_apply hL hs, withDensity_apply _ (hL hs), Measure.smul_apply, withDensity_apply _ hs,
    smul_eq_mul]
  have h1 : ∫⁻ x in L ⁻¹' s, ρ x ∂M = ∫⁻ x in L ⁻¹' s, (ρ ∘ Li) (L x) ∂M := by
    simp [Function.comp, hli]
  rw [h1, ← setLIntegral_map hs (hρ.comp hLi) hL, hM, Measure.restrict_smul, lintegral_smul_measure]
  simp only [Function.comp, he]
  rw [lintegral_const_mul _ hρ]
  ring

theorem shear_snd {Y D : Type} [MeasurableSpace Y] [MeasurableSpace D] [AddGroup Y] [MeasurableAdd₂ Y]
    (μY : Measure Y) [SFinite μY] [μY.IsAddLeftInvariant] (μD : Measure D) [SFinite μD]
    (f : D → Y) (hf : Measurable f) :
    MeasurePreserving (fun p : Y × D => (f p.2 + p.1, p.2)) (μY.prod μD) (μY.prod μD) := by
  have h := MeasurePreserving.skew_product (μa := μD) (μb := μD) (μc := μY) (μd := μY) (f := id)
    (MeasurePreserving.id μD) (g := fun d y => f d + y)
    ((hf.comp measurable_fst).add measurable_snd) (ae_of_all _ fun d => map_add_left_eq_self μY (f d))
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

theorem shear_fst {A Y D : Type} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace D] [AddGroup Y]
    [MeasurableAdd₂ Y] (μA : Measure A) [SFinite μA] (μY : Measure Y) [SFinite μY] [μY.IsAddLeftInvariant]
    (μD : Measure D) [SFinite μD] (f : A → Y) (hf : Measurable f) :
    MeasurePreserving (fun p : A × (Y × D) => (p.1, (f p.1 + p.2.1, p.2.2)))
      (μA.prod (μY.prod μD)) (μA.prod (μY.prod μD)) := by
  refine MeasurePreserving.skew_product (f := id) (MeasurePreserving.id μA)
    (g := fun (a : A) (q : Y × D) => (f a + q.1, q.2)) ?_ (ae_of_all _ fun a => ?_)
  · exact ((hf.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  · have : (fun q : Y × D => (f a + q.1, q.2)) = Prod.map (f a + ·) id := rfl
    rw [this, ← Measure.map_prod_map _ _ (measurable_const_add _) measurable_id, map_add_left_eq_self,
      Measure.map_id]

theorem shear_inner {A Y D : Type} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace D] [AddGroup Y]
    [MeasurableAdd₂ Y] (μA : Measure A) [SFinite μA] (μY : Measure Y) [SFinite μY] [μY.IsAddLeftInvariant]
    (μD : Measure D) [SFinite μD] (f : D → Y) (hf : Measurable f) :
    MeasurePreserving (fun p : A × (Y × D) => (p.1, (f p.2.2 + p.2.1, p.2.2)))
      (μA.prod (μY.prod μD)) (μA.prod (μY.prod μD)) := by
  have h2 := shear_snd μY μD f hf
  exact MeasurePreserving.skew_product (f := id) (MeasurePreserving.id μA)
    (g := fun (_ : A) (q : Y × D) => (f q.2 + q.1, q.2)) (h2.measurable.comp measurable_snd :) (ae_of_all _ fun _ => h2.map_eq)

theorem map_prod_prod_eq_smul_of_map_eq_smul {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) [SFinite μa] [SFinite μb] [SFinite μc]
    {f : α → α} {g : β → β} {h : γ → γ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {ca cb cc : ℝ≥0∞} (h1 : μa.map f = ca • μa) (h2 : μb.map g = cb • μb) (h3 : μc.map h = cc • μc) :
    (μa.prod (μb.prod μc)).map (fun x => (f x.1, (g x.2.1, h x.2.2))) = (ca * cb * cc) • μa.prod (μb.prod μc) := by
  have e : (fun x : α × (β × γ) => (f x.1, (g x.2.1, h x.2.2))) = Prod.map f (Prod.map g h) := rfl
  rw [e, ← Measure.map_prod_map _ _ hf (hg.prodMap hh), ← Measure.map_prod_map _ _ hg hh, h1, h2, h3]
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  congr 1
  ring

end GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula
