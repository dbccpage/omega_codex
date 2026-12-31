import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalValues.ConstantValue
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalValueIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity

theorem isProbabilityMeasure_localMeasure₂ {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (v : (places k).V) : IsProbabilityMeasure ((W0 T Tw n gc).hμ v) := by
  have hx := ArtinGaloisProofs.CompactGroupHaarGrading.haar_exists n ((places k).split v)
  show IsProbabilityMeasure (if h : ∃ μ : Measure (grp n ((places k).split v)),
    IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant then h.choose else 0)
  rw [dif_pos hx]
  exact hx.choose_spec.1

theorem isProbabilityMeasure_of_forall_local {B : Base} (W : TowerWithFamilies B) (h : ∀ v, IsProbabilityMeasure (W.hμ v)) : IsProbabilityMeasure W.μK := by
  have := h
  unfold TowerWithFamilies.μK
  infer_instance

theorem isProbabilityMeasure_globalMeasure {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) :
    IsProbabilityMeasure (W0 T Tw n gc).μK :=
  isProbabilityMeasure_of_forall_local (W0 T Tw n gc) (isProbabilityMeasure_localMeasure₂ T Tw n gc)

theorem th_pos (R : ℕ) : 0 < th R := by unfold th; positivity

end ArtinGaloisProofs.LocalValueIdentity
