import Gln.ArtinConjecture.GaloisFields.Topology.RightTranslation.LabelledIntegral
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelTranslationSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

theorem translationLabelImplication_aux : TranslationLabelImplication := by
  intro hTw
  unfold ArtinGalois.LabelFubiniReduction.LabelTranslationCompat
  intro K _ _ N X Y o p c e ch ch' L L' b hΦ hpo hXs hYs hPX hPY hb A _ d hcob hsp hinv
  have hb' : ∀ u, u ∈ (lev X Y).U ↔ b⁻¹ * u * b ∈ X.U := hb
  have hd : ∀ t a, ∀ u ∈ X.U, d t (a * u) = d t a := fun t a u hu => by
    have := hinv 1 t a u hu
    simpa using this
  have hT := hTw K N (lev X Y) Y o p b c e (chS X Y b ch) ch' (fun z => L (zT X Y b z)) L' hΦ hpo hYs hYs
    (fun u hu w => hXs _ ((hb u).1 hu) w) (pkg_S hb' hXs o c ch L hPX) hPY rfl A (fun t a => d t (a * b)) ?_ ?_ ?_
  · rw [hT, integ_S hb' ch L d hd]
  · funext t a
    rw [cob_apply t (fun t a => d t (a * b)) a, ← cob_apply t d (a * b), hcob]
    rfl
  · intro t ht
    funext a
    show d t (a * b) = 0
    rw [hsp t ht]
    rfl
  · intro γ t a u hu
    show d _ (iK K N γ * a * u * b) = d t (a * b)
    rw [show iK K N γ * a * u * b = iK K N γ * (a * b) * (b⁻¹ * u * b) by group]
    exact hinv γ t (a * b) _ ((hb u).1 hu)

end ArtinGaloisProofs.LabelTranslationSplit
theorem ArtinGalois.TwistedCoverLabel.translationLabelImplication_holds : ArtinGalois.TwistedCoverLabel.TranslationLabelImplication := by
  unfold ArtinGalois.TwistedCoverLabel.TranslationLabelImplication
  exact ArtinGaloisProofs.LabelTranslationSplit.translationLabelImplication_aux
