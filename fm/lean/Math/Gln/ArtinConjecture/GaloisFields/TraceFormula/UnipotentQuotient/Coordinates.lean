import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.Reduction
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardLocalDatum
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut
variable {k : Fld} [NumberField k] [IsCMField k]
def ConjFixedAdelicUnipotent (g : GlobalChoices k) (N : ℕ) : Subgroup (RamanujanSelberg.G k N) :=
  AdelicUpperUnipotent k N ⊓ (Matrix.GeneralLinearGroup.map g.c.toRingHom).eqLocus (MonoidHom.id _)
def uH (g : GlobalChoices k) (N r : ℕ) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) : RamanujanSelberg.G k N :=
  GlobalChoices.un (of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩) else 0)
def μY (g : GlobalChoices k) (N r : ℕ) : Measure ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :=
  (Measure.pi fun _ => g.μm).prod (Measure.pi fun _ => g.μ)
def IsCoord (g : GlobalChoices k) (N : ℕ) (e : ConjFixedAdelicUnipotent g N × ((QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k)) ≃ᵐ AdelicUpperUnipotent k N) : Prop :=
  ∀ p, (e p).1 = p.1.1 * uH g N 0 p.2
def IsHaarProductCovolumeOne (g : GlobalChoices k) (N : ℕ) (e : ConjFixedAdelicUnipotent g N × ((QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k)) ≃ᵐ AdelicUpperUnipotent k N)
    (ν : Measure (ConjFixedAdelicUnipotent g N)) (D : Set (ConjFixedAdelicUnipotent g N)) : Prop :=
  SigmaFinite ν ∧ SigmaFinite (μY g N 0) ∧ IsFundamentalDomain ((ConjFixedRationalUnipotent g N).subgroupOf (ConjFixedAdelicUnipotent g N)) D ν ∧ ν D = 1 ∧
    (g.Z N).μU = (ν.prod (μY g N 0)).map e
def UnipotentMeasurableCoordinates : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ), ∃ e, IsCoord g N e
def UnipotentHaarCovolumeOne : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) e, IsCoord g N e → ∃ ν D, IsHaarProductCovolumeOne g N e ν D
def UnipotentFundamentalDomainIntegral : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) e ν D, IsConjInvolutive g → IsCoord g N e → IsHaarProductCovolumeOne g N e ν D →
  ∃ DF, IsFundamentalDomain ((ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N)) DF (g.Z N).μU ∧ ∀ Φ : RamanujanSelberg.G k N → ℂ,
    IntegrableOn (fOne g Φ) DF (g.Z N).μU → ∫ u in DF, fOne g Φ u ∂(g.Z N).μU = g.H N 0 Φ ab 1
end ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
theorem cInvAll_holds : CInvAll := fun k _ _ g => (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).1
theorem identityOrbitProductDecomposition_of_covolumeOne (ha : UnipotentFundamentalDomainIntegral) (he : UnipotentMeasurableCoordinates) (hh : UnipotentHaarCovolumeOne) : IdentityOrbitProductDecomposition := by
  intro k _ _ g N
  obtain ⟨e, he'⟩ := he k g N
  obtain ⟨ν, D, hH⟩ := hh k g N e he'
  exact ha k g N e ν D (cInvAll_holds k g) he' hH
theorem j2_of3 (ha : UnipotentFundamentalDomainIntegral) (he : UnipotentMeasurableCoordinates) (hh : UnipotentHaarCovolumeOne) : ArtinGalois.AutomorphicHeckeAnalysis.Orb2.J2 := j2_of (identityOrbitProductDecomposition_of_covolumeOne ha he hh) cInvAll_holds
theorem orbitalDecomposition_assembly (hC : Conv) (hB : Bad) (hO : One) (hR : RankOrbitContribution) (hL : ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumLocalOrbits) :
    ArtinGalois.KA.RelevantOrbitClassification → ArtinGalois.KA.RelevantOrbitMinorIndex → ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumOrbitSum := by
  intro h1 h1d
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumOrbitSum ArtinGalois.SliceCentralCharacter.ForallGlobalChoices ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hb g n O hn
  obtain ⟨κ1, c1⟩ := hC k k' L K hS T gc hb g n O hn
  obtain ⟨κ2, c2⟩ := hB h1 k k' L K hS T gc hb g n O hn
  obtain ⟨κ3, c3⟩ := hO k k' L K hS T gc hb g n O hn
  obtain ⟨κ4, c4⟩ := hR h1 h1d k k' L K hS T gc hb g n O hn
  obtain ⟨κ5, c5⟩ := hL k k' L K hS T gc hb g n O hn
  refine ⟨max (max (max κ1 κ2) (max κ3 κ4)) κ5, fun κ hκ Tw hN S i μ hW hμ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hκ
  rw [split_holds k g n _ (c1 κ hκ.1.1.1 Tw hN S i μ hμ), c2 κ hκ.1.1.2 Tw hN S i μ hμ, c3 κ hκ.1.2.1 Tw hN S i μ hμ,
    c5 κ hκ.2 Tw hN S i μ hW hμ, add_zero, Finset.sum_congr rfl (c4 κ hκ.1.2.2 Tw hN S i μ hμ)]
theorem orbitSum_of_haarCovolumeOne (ha : UnipotentFundamentalDomainIntegral) (he : UnipotentMeasurableCoordinates) (hh : UnipotentHaarCovolumeOne) : ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumOrbitSumOfInputs := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumOrbitSumOfInputs
  intro hZ _ _ h1 h1d hC hR hL hB
  exact orbitalDecomposition_assembly hC hB (one_of hZ cInvAll_holds hC (identityOrbitUnfolding_of_parametrisation identityOrbitParametrisation_holds unipotentCosetSumUnfolding_holds) (identityOrbitProductDecomposition_of_covolumeOne ha he hh)) hR hL h1 h1d
end ArtinGaloisProofs.OrbitalDecomposition
