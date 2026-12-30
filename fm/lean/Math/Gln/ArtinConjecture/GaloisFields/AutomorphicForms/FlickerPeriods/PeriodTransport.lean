import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.HaarTransport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.FixedPointsStatement
set_option autoImplicit false
open MeasureTheory Topology NumberField
noncomputable section
namespace ArtinGaloisProofs.PeriodTransport

theorem perMove_of_pts (hP : ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints.Pts) : ArtinGalois.AutomorphicHeckeAnalysis.SmoothPeriodTransfer.PerMove := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SmoothPeriodTransfer.PerMove
  intro hIn hCS hCI hT hSG k _ _ c hc n e hn he
  obtain ⟨E, hcl, hr, hΓ⟩ := hP hIn hCS hCI hT hSG k c hc n e hn he
  refine ⟨E, fun ψ hψ hper => ?_⟩
  let _ : MeasurableSpace (RamanujanSelberg.G k n) := borel _
  have : BorelSpace (RamanujanSelberg.G k n) := ⟨rfl⟩
  have : BorelSpace (AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin n)) := ⟨rfl⟩
  obtain ⟨μ, D, hc', hS, hinv, hD, hI⟩ := hper
  rw [← hr] at hS hinv
  obtain ⟨μ₁, D₁, hH, hFD, hI₁⟩ := transport (ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints.Φ e E) hcl _ _ hΓ μ D hc' hS hinv hD _ hI
  refine ⟨μ₁, D₁, hH, hFD, ?_⟩
  have hx : ∀ x, e (e.symm x) = x := e.apply_symm_apply
  have hΦx : ∀ g, ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints.Φ e E g = e.symm (E.ι g.1) := fun g => rfl
  simp only [hΦx, hx] at hI₁
  exact hI₁

end ArtinGaloisProofs.PeriodTransport

theorem ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints.perMoveOf_holds : ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints.PerMoveOf := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints.PerMoveOf
  exact ArtinGaloisProofs.PeriodTransport.perMove_of_pts
