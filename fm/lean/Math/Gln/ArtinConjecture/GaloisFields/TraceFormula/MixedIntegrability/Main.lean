import Gln.ArtinConjecture.GaloisFields.TraceFormula.MixedIntegrability.TestFunction
import Gln.ArtinConjecture.GaloisFields.TraceFormula.MixedIntegrability.JointIntegrability
import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMove.UnipotentGluing
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ColumnMove
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.MixedParameterIntegrability
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal.QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem glue_int {G : Glob F k} (Q : QS G) (a b : ℕ) (hab : a + 1 = b) {β : Type} [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] (f : (QL.Tri b → Q.x.K) × β → ℂ)
    (hf : Integrable f ((Measure.pi fun _ => Q.splitQuotientMeasure).prod ν)) :
    Integrable (fun x : ((QL.Tri a → Q.x.K) × (Fin a → Q.x.K)) × β => f (extendByColumn Q hab x.1.1 x.1.2, x.2))
      (((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.splitQuotientMeasure)).prod ν) := by
  subst hab
  let Φ := (MeasurableEquiv.sumPiEquivProdPi fun _ : QL.Tri a ⊕ Fin a => Q.x.K).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : QL.Tri (a + 1) => Q.x.K) (ArtinGaloisProofs.ColumnReduction.triangularIndexSuccEquiv a))
  have hΦ : MeasurePreserving Φ ((Measure.pi fun _ : QL.Tri a => Q.splitQuotientMeasure).prod (Measure.pi fun _ : Fin a => Q.splitQuotientMeasure))
      (Measure.pi fun _ : QL.Tri (a + 1) => Q.splitQuotientMeasure) :=
    (measurePreserving_piCongrLeft (fun _ : QL.Tri (a + 1) => Q.splitQuotientMeasure) (ArtinGaloisProofs.ColumnReduction.triangularIndexSuccEquiv a)).comp
      (measurePreserving_sumPiEquivProdPi_symm fun _ : QL.Tri a ⊕ Fin a => Q.splitQuotientMeasure)
  have hj : ∀ U c, Φ (U, c) = extendByColumn Q rfl U c := fun U c => by
    funext t
    obtain ⟨s, rfl⟩ := (ArtinGaloisProofs.ColumnReduction.triangularIndexSuccEquiv a).surjective t
    show MeasurableEquiv.piCongrLeft (fun _ : QL.Tri (a + 1) => Q.x.K) (ArtinGaloisProofs.ColumnReduction.triangularIndexSuccEquiv a) _
      (ArtinGaloisProofs.ColumnReduction.triangularIndexSuccEquiv a s) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply, ArtinGaloisProofs.ColumnReduction.glue_apply_triangularIndexSuccEquiv]
    rcases s with p | i <;> rfl
  have hP := hΦ.prod (MeasurePreserving.id ν)
  have hE : MeasurableEmbedding (Prod.map Φ id) := (Φ.prodCongr (MeasurableEquiv.refl β)).measurableEmbedding
  refine ((hP.integrable_comp_emb hE).mpr hf).congr (Filter.Eventually.of_forall fun x => ?_)
  show f (Φ (x.1.1, x.1.2), x.2) = _
  rw [hj]

theorem ae_integrable_gluedIntegrand (hOJ : SplitOrbitalJointIntegrable (F := F) (k := k)) (G : Glob F k) (Q : QS G) (n r j : ℕ) (h1 : 2 * r < n) (h2 : 0 < r)
    (h3 : r < j) (h4 : j < n) (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hΦ : Q.Test ω Φ)
    (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (hη1 : IsLocallyConstant η) (hη2 : HasCompactSupport η)
    (g₁ g₂ : Q.x.G r) (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) :
    ∀ᵐ U ∂(Measure.pi fun _ : QL.Tri (j - 1 + r - n + 1) => Q.splitQuotientMeasure),
      Integrable (fun x : MixedParameterSpace Q n r j × (Fin (j - 1 + r - n + 1) → Q.x.K) =>
        MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByColumn Q h U x.2) x.1 *
          (SR Q n r j η g₁.val g₂.val (extendByColumn Q h U x.2) (firstColumn Q x.1.2.2.1.2) (firstColumn Q x.1.2.2.2.2) *
            conj (if hc : 0 < j - 1 + r - n + 1 then (Q.D.ψ (x.2 ⟨j - 1 + r - n, by omega⟩) : ℂ) else 1)))
        ((MixedParameterMeasure Q n r j).prod (Measure.pi fun _ => Q.splitQuotientMeasure)) := by
  have hJ := joint_moved hOJ G Q n r j h1 h2 h3 h4 ω Φ hΦ η hη1 hη2 g₁ g₂
  have hG := glue_int Q (j - 1 + r - n + 1) (j + r - n + 1) h (MixedParameterMeasure Q n r j) _ hJ
  have hA : Integrable (fun y : (QL.Tri (j - 1 + r - n + 1) → Q.x.K) × ((Fin (j - 1 + r - n + 1) → Q.x.K) × MixedParameterSpace Q n r j) =>
      MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByColumn Q h y.1 y.2.1) y.2.2 *
        SR Q n r j η g₁.val g₂.val (extendByColumn Q h y.1 y.2.1) (firstColumn Q y.2.2.2.2.1.2) (firstColumn Q y.2.2.2.2.2.2))
      ((Measure.pi fun _ : QL.Tri (j - 1 + r - n + 1) => Q.splitQuotientMeasure).prod
        ((Measure.pi fun _ : Fin (j - 1 + r - n + 1) => Q.splitQuotientMeasure).prod (MixedParameterMeasure Q n r j))) :=
    ((measurePreserving_prodAssoc (Measure.pi fun _ : QL.Tri (j - 1 + r - n + 1) => Q.splitQuotientMeasure)
      (Measure.pi fun _ : Fin (j - 1 + r - n + 1) => Q.splitQuotientMeasure) (MixedParameterMeasure Q n r j)).integrable_comp_emb
        MeasurableEquiv.prodAssoc.measurableEmbedding).mp hG
  filter_upwards [hA.prod_right_ae] with U hU
  have hs := hU.swap
  have e : (fun c : Fin (j - 1 + r - n + 1) → Q.x.K =>
      conj (if hc : 0 < j - 1 + r - n + 1 then (Q.D.ψ (c ⟨j - 1 + r - n, by omega⟩) : ℂ) else 1)) =
      fun c => conj ((Q.D.ψ (c ⟨j - 1 + r - n, by omega⟩) : ℂ)) := by
    funext c; rw [dif_pos (Nat.succ_pos _)]
  have hc : Continuous (fun c : Fin (j - 1 + r - n + 1) → Q.x.K =>
      conj (if hc : 0 < j - 1 + r - n + 1 then (Q.D.ψ (c ⟨j - 1 + r - n, by omega⟩) : ℂ) else 1)) := by
    rw [e]
    exact Complex.continuous_conj.comp ((continuous_subtype_val.comp Q.D.cont).comp (continuous_apply _))
  have hm : AEStronglyMeasurable (fun x : MixedParameterSpace Q n r j × (Fin (j - 1 + r - n + 1) → Q.x.K) =>
      conj (if hc : 0 < j - 1 + r - n + 1 then (Q.D.ψ (x.2 ⟨j - 1 + r - n, by omega⟩) : ℂ) else 1))
      ((MixedParameterMeasure Q n r j).prod (Measure.pi fun _ => Q.splitQuotientMeasure)) :=
    (hc.measurable.comp measurable_snd).aestronglyMeasurable
  refine (hs.bdd_mul hm (c := 1) (Filter.Eventually.of_forall fun x => ?_)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  · rw [dif_pos (Nat.succ_pos _)]
    simp
  · simp only [Function.comp, Prod.swap]
    ring

end ArtinGaloisProofs.MixedParameterIntegrability

theorem ArtinGalois.EllipticWhittakerLocal.xMixInt2_holds : ArtinGalois.EllipticWhittakerLocal.XMixInt2 := by
  unfold ArtinGalois.EllipticWhittakerLocal.XMixInt2
  intro F k _ _ _ _ _ hO hOJ G Q n r j h1 h2 h3 h4 h5 hN ω Φ hΦ η hη1 hη2 g₁ g₂ h
  exact ⟨ArtinGaloisProofs.MixedParameterIntegrability.conj1 hO hOJ G Q n r j h1 h2 h3 h4 h5 hN ω Φ hΦ η hη1 hη2 g₁ g₂,
    ArtinGaloisProofs.MixedParameterIntegrability.ae_integrable_gluedIntegrand hOJ G Q n r j h1 h2 h3 h4 ω Φ hΦ η hη1 hη2 g₁ g₂ h⟩
