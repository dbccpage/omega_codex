import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.Statement
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.HaarProbability
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.SupNormBound
set_option autoImplicit false
open MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading
open NumberField DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

lemma worldOfWeightMass_haar_eq_choose (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw)
    (v : (places k).V) :
    (worldOfWeightMass T Tw n gc D).hμ v = Classical.choose (haar_exists n ((places k).split v)) := by
  show (if h : ∃ μ : Measure (grp n ((places k).split v)), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant
    then h.choose else 0) = _
  rw [dif_pos (haar_exists n _)]

lemma worldOfWeightMass_haar_isProbabilityMeasure (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw)
    (v : (places k).V) : IsProbabilityMeasure ((worldOfWeightMass T Tw n gc D).hμ v) := by
  rw [worldOfWeightMass_haar_eq_choose]; exact (Classical.choose_spec (haar_exists n ((places k).split v))).1

lemma worldOfWeightMass_haar_isMulLeftInvariant (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw)
    (v : (places k).V) : ((worldOfWeightMass T Tw n gc D).hμ v).IsMulLeftInvariant := by
  rw [worldOfWeightMass_haar_eq_choose]; exact (Classical.choose_spec (haar_exists n ((places k).split v))).2

end ArtinGaloisProofs.CompactGroupHaarGrading

theorem ArtinGalois.PW.haarProbabilityClause_holds : ArtinGalois.PW.HaarProbabilityClause := by
  intro _ k k' L K _ _ _ _ hS T c
  refine ⟨0, fun Tw n gc D _ _ _ => ?_⟩
  exact ⟨fun v => ArtinGaloisProofs.CompactGroupHaarGrading.worldOfWeightMass_haar_isProbabilityMeasure T Tw n gc D v, fun v => ArtinGaloisProofs.CompactGroupHaarGrading.worldOfWeightMass_haar_isMulLeftInvariant T Tw n gc D v⟩

theorem ArtinGalois.PW.supNormBoundClause_holds : ArtinGalois.PW.SupNormBoundClause := by
  intro hPl k k' L K _ _ _ _ hS T c
  refine ⟨0, fun Tw n gc D _ _ _ => ?_⟩
  exact ArtinGaloisProofs.CompactGroupHaarGrading.sup_gen (worldOfWeightMass T Tw n gc D) (hPl k) (fun v => ArtinGaloisProofs.CompactGroupHaarGrading.worldOfWeightMass_haar_isProbabilityMeasure T Tw n gc D v)
    (fun v => ArtinGaloisProofs.CompactGroupHaarGrading.worldOfWeightMass_haar_isMulLeftInvariant T Tw n gc D v)
