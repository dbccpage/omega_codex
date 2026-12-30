import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.AsaiOnLine
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
open NumberField Complex Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AutomorphicHeckeAnalysis.Pt ArtinGalois.AutomorphicHeckeAnalysis.TruncationTailPieces
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem reg_v {m m' : ℕ} (ϑ σ θ : ℝ) (hϑ : 0 < ϑ) (hθ : θ < ϑ / 8) (hσ : 0 ≤ σ) (s : Fin m' → ℂ)
    (hs : ∀ j, |(s j).re - σ| ≤ θ) (v : Fin m → ℂ) (hv : ∀ a, 0 < (v a).re) :
    Reg ϑ σ (s, Fin.append (-s) v) := by
  have := reg_zP ϑ σ θ hϑ hθ s hs v hv 1 (by simpa using hσ)
  simpa [pathIntegrandPoint, sP_one_eq_self] using this

theorem X_pos {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : Fam Tw) :
    0 < (W0 T Tw n gc).X i := by
  show 0 < (Tw.T i.1) ^ (W0 T Tw n gc).N
  apply pow_pos
  unfold Tower.T
  exact Finset.prod_pos fun w _ => pow_pos (ArtinGaloisProofs.WeakTransferDataEquality.q_pos w) _

end ArtinGaloisProofs.MeanTailBound
