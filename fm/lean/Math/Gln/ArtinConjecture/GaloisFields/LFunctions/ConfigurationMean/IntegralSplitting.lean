import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.ContinuationHypothesis
set_option autoImplicit false
open MeasureTheory Complex
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms

def e1 (h : ℕ) : (ℝ × ((Fin h → ℝ) × ℝ)) ≃ᵐ ((Fin h → ℝ) × (ℝ × ℝ)) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc)

theorem e1_mp (h : ℕ) : MeasurePreserving (e1 h) volume volume := by
  have := ((measurePreserving_prodAssoc volume volume volume).comp
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin h → ℝ)))).prod
      (MeasurePreserving.id (volume : Measure ℝ)))).comp (measurePreserving_prodAssoc volume volume volume).symm
  exact this

def e2 (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] : ((X × Y) × (X × Y)) ≃ᵐ ((X × X) × (Y × Y)) :=
  MeasurableEquiv.prodAssoc.trans (((MeasurableEquiv.refl X).prodCongr (MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Y)).trans MeasurableEquiv.prodAssoc))).trans
    MeasurableEquiv.prodAssoc.symm)

theorem e2_mp (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] :
    MeasurePreserving (e2 X Y) ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have h1 := measurePreserving_prodAssoc ν μ ν
  have := (measurePreserving_prodAssoc μ μ (ν.prod ν)).symm.comp
    (((MeasurePreserving.id μ).prod (((measurePreserving_prodAssoc μ ν ν).comp
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ν))).comp h1.symm)).comp
      (measurePreserving_prodAssoc μ ν (μ.prod ν)))
  exact this

def eT (h : ℕ) : (ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h) ≃ᵐ (((Fin h → ℝ) × (Fin h → ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
  ((e1 h).prodCongr (e1 h)).trans (e2 (Fin h → ℝ) (ℝ × ℝ))

theorem eT_mp (h : ℕ) : MeasurePreserving (eT h) volume volume :=
  (e2_mp _ _ volume volume).comp ((e1_mp h).prod (e1_mp h))

theorem eT_apply {h : ℕ} (t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h) :
    eT h t = ((t.1.2.1, t.2.2.1), ((t.1.1, t.1.2.2), (t.2.1, t.2.2.2))) := rfl

theorem split_bound {h : ℕ} (F : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h → ℂ) (O : (ℝ × ℝ) × (ℝ × ℝ) → ℂ)
    (Q : (ℝ × ℝ) × (ℝ × ℝ) → (Fin h → ℝ) × (Fin h → ℝ) → ℂ) (B : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (hF : ∀ t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h, F t = O ((t.1.1, t.1.2.2), (t.2.1, t.2.2.2)) *
      Q ((t.1.1, t.1.2.2), (t.2.1, t.2.2.2)) (t.1.2.1, t.2.2.1))
    (hFi : Integrable F) (hB : ∀ o, ‖∫ zz, Q o zz‖ ≤ B o) (hOB : Integrable fun o => ‖O o‖ * B o) :
    ‖∫ t, F t‖ ≤ ∫ o, ‖O o‖ * B o := by
  set F' : ((Fin h → ℝ) × (Fin h → ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) → ℂ := fun x => O x.2 * Q x.2 x.1 with hF'
  have hcomp : F = F' ∘ eT h := by funext t; rw [hF t]; rfl
  have hI : Integrable F' := by
    rw [hcomp] at hFi
    exact ((eT_mp h).integrable_comp_emb (eT h).measurableEmbedding).mp hFi
  have h1 : ∫ t, F t = ∫ x, F' x := by rw [hcomp]; exact (eT_mp h).integral_comp' F'
  rw [h1, Measure.volume_eq_prod, integral_prod_symm F' hI]
  refine norm_integral_le_of_norm_le hOB (Filter.Eventually.of_forall fun o => ?_)
  simp only [hF', integral_const_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hB o) (norm_nonneg _)

end ArtinGaloisProofs.NonemptyConfigurationTerms
