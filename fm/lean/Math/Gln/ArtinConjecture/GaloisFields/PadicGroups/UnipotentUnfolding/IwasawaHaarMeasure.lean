import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.IwasawaBochnerIntegral
import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.Unfolding
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence SymplecticTransfer ArtinGaloisProofs.SupercuspidalFixedPlace
noncomputable section
namespace ArtinGaloisProofs.IwasawaHaarMeasure

theorem uM_eq_unipG {x : LocalCorrespondence.LF} {n : ℕ} (b : ArtinGalois.LocalZetaUnfolding.UnipotentIndex n → x.K) : uM b = ArtinGalois.LocalZetaUnfolding.unipotentGL₂ b := by
  refine Units.ext ?_
  rw [unipotentChart_val₂, ArtinGalois.LocalZetaUnfolding.val_unipotentGL]
  ext i j
  simp only [ArtinGalois.LocalZetaUnfolding.unip, nM, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne]
  · simp
  · simp [h.ne', not_lt.2 h.le]

end ArtinGaloisProofs.IwasawaHaarMeasure

theorem ArtinGalois.LocalZetaUnfolding.haarMeasureIwasawaFormula_holds : ArtinGalois.LocalZetaUnfolding.HaarMeasureIwasawaFormula := by
  unfold ArtinGalois.LocalZetaUnfolding.HaarMeasureIwasawaFormula
  intro x n μ D hμ
  haveI := hμ
  obtain ⟨C, C0, hC⟩ := ArtinGaloisProofs.IwasawaHaarMeasure.bochner D μ
  obtain ⟨cJ, cJ0, hJ⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property x D n
  refine ⟨(C : ℂ) / cJ, fun f hf => ?_⟩
  rw [hC f hf, hJ, AutomorphicRepresentationsGL.intN]
  have e : ∀ (a : Fin n → ℤ) (k : SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)),
      ∫ b, f (uM b * SymplecticTransfer.tμ n x.v a * k.1) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx) =
      ∫ v, f (ArtinGalois.LocalZetaUnfolding.unipotentGL₂ (n := n) v * (SymplecticTransfer.tμ n x.v a * k.1)) ∂Measure.pi fun _ => D.dx := fun a k => by
    simp only [ArtinGaloisProofs.IwasawaHaarMeasure.uM_eq_unipG, mul_assoc]
  simp only [e]
  field_simp

theorem ArtinGalois.LocalZetaUnfolding.uni_holds : ArtinGalois.LocalZetaUnfolding.Uni := by
  unfold ArtinGalois.LocalZetaUnfolding.Uni
  intro x n μ hμ f
  haveI := hμ
  haveI := SymplecticTransfer.haar_inv_GL (F := x.F) (v := x.v) μ
  exact integral_inv_eq_self f μ
