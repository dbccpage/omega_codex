import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LevelAndConductorCount
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.OrbitsWithCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.FinitenessOverCMFields
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TwistNormalisation
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part01
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.L4
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def CapMeas : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (r : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (p : InfinitePlace k) (cj : Bool)
  (u : ℂ), ∃ e : ArtinGalois.Pair.Dat k → ℂ, Measurable e ∧ ∀ S x, IsDatumOfIsobaricSum Sg r S x → e x = capEig S p cj u
def XCapMeas : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → CapMeas
def YArchCap : Prop := CapMeas → ArchCap
end ArtinGalois.AutomorphicHeckeAnalysis.L4
namespace ArtinGalois.AutomorphicHeckeAnalysis.Vn
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces
def IsNonContributing {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (M : Matrix (Fin N) (Fin N) k) : Prop :=
  ∃ (u v : Matrix (Fin N) (Fin N) k) (z : k), ArtinGalois.KA.IsUpperUnitriangular₆ u ∧ v * u = 1 ∧ z * IsCMField.complexConj k z = 1 ∧
    v * M * conjMatrix₂ u = z • M ∧ IsCMField.complexConj k (ArtinGalois.KA.superdiagonalSum u) ≠ ArtinGalois.KA.superdiagonalSum u
def IsUnipotentStable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (A : Set (g.RationalSymmetricSpaceModCenter N)) : Prop :=
  ∀ s ∈ A, ∀ (s' : g.RationalSymmetricSpaceModCenter N) (u v : Matrix (Fin N) (Fin N) k) (z : k), ArtinGalois.KA.IsUpperUnitriangular₆ u → v * u = 1 →
    z * IsCMField.complexConj k z = 1 → v * representativeRationalMatrix g s * conjMatrix₂ u = z • representativeRationalMatrix g s' → s' ∈ A
def cmComplexConjugation (k : Fld) [NumberField k] [IsCMField k] : ArtinGalois.KA.Conj (maximalRealSubfield k) k where
  σ := IsCMField.complexConj k
  inv := IsCMField.complexConj_apply_apply k
  fix x := by
    rw [IsCMField.complexConj_eq_self_iff]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  ne := IsCMField.complexConj_ne_one k
def InUnipotentCentreOrbit {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (r : ℕ) (M : Matrix (Fin N) (Fin N) k) : Prop :=
  ∃ (u v : Matrix (Fin N) (Fin N) k) (z : k) (a : Matrix (Fin r) (Fin r) k), ArtinGalois.KA.IsUpperUnitriangular₆ u ∧ v * u = 1 ∧
    z * IsCMField.complexConj k z = 1 ∧ IsUnit a.det ∧ v * M * conjMatrix₂ u = z • ArtinGalois.KA.sCirc (cmComplexConjugation k) N r a
def RkSet {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ) : Set (g.RationalSymmetricSpaceModCenter N) := {s | InUnipotentCentreOrbit r (representativeRationalMatrix g s)}
def Van : Prop := SysCen → Conv → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) i μ, IsSupportedOffS T Tw n gc μ → ∀ A : Set (g.RationalSymmetricSpaceModCenter (2 * n + 1)), IsUnipotentStable g A →
    (∀ s ∈ A, IsNonContributing (representativeRationalMatrix g s)) → partI g (S.Φ i μ) A = 0

def OrbitVanishingOfUnimodular : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → Van
def BadOrbitsOfVanishing : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.Conv → Van → ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.Bad
def XRk : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.Conv → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → Van → ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.RankOrbitContribution
end ArtinGalois.AutomorphicHeckeAnalysis.Vn
namespace ArtinGalois.AutomorphicHeckeAnalysis.SmoothingApproximation
open ArtinGalois.AdelicMeasuresSpectralDensities
def WcK : Prop := Ker → ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (β : RamanujanSelberg.G k r → ℂ), IsAdelicTestFunction₂ Sg β →
  ∃ κ, Z.L2 Sg κ ∧ ∀ w, Z.L2 Sg w → Z.WhittakerCoefficientAt (Z.R β w) 1 = ∫ g in Z.D, w g * star (κ g) ∂Z.μ
def SmoothingPreservesHilbertSpace : Prop := Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (β w : RamanujanSelberg.G k r → ℂ), IsAdelicTestFunction₂ Sg β →
  (∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, β (RamanujanSelberg.finitePlaceEmbedding v x * g) = β g) → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg (Z.R β w)
def Fam : Prop := Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (L : ℕ), 0 < L →
  ∃ α : ℕ → RamanujanSelberg.G k r → ℂ, (∀ i, IsAdelicTestFunction₂ Sg (α i) ∧ Lev L (fun g => α i g⁻¹) ∧
      ∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, α i (RamanujanSelberg.finitePlaceEmbedding v x * g) = α i g) ∧
    ∀ (w : RamanujanSelberg.G k r → ℂ) (j : ℕ) (B : ℝ), Z.L2 Sg w → Lev L w → Z.Sob j B w → ∀ e > (0 : ℝ), ∀ᶠ i in atTop,
      Z.Sob j e (Z.R (α i) w - w)
def WhittakerKernelOfUnimodular : Prop := Unimod → WcK
def SmoothingPreservesOfUnimodular : Prop := Unimod → SmoothingPreservesHilbertSpace
def J : Prop := Unimod → WcK → SmoothingPreservesHilbertSpace → ArtinGalois.BaseChangeLemmaOfInputs.ApproximationOfKernel
end ArtinGalois.AutomorphicHeckeAnalysis.SmoothingApproximation
namespace ArtinGalois.AutomorphicHeckeAnalysis.S3
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def HeckePreservesSphericalL2 : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (u : RamanujanSelberg.G k r → ℂ) (p : RamanujanSelberg.Pl k)
  (y : GL (Fin r) (p.adicCompletion k)), Z.L2 Sg u → p ∉ Sg → Z.L2 Sg (RamanujanSelberg.hecke p y u)
def HeckeAdjointSphericalL2 : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (u u' : RamanujanSelberg.G k r → ℂ) (p : RamanujanSelberg.Pl k)
  (y : GL (Fin r) (p.adicCompletion k)), Z.L2 Sg u → Z.L2 Sg u' → p ∉ Sg →
  ∫ g in Z.D, RamanujanSelberg.hecke p y u g * star (u' g) ∂Z.μ = ∫ g in Z.D, u g * star (RamanujanSelberg.hecke p y⁻¹ u' g) ∂Z.μ
def HeckeCommuteSphericalL2 : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (u : RamanujanSelberg.G k r → ℂ) (p p' : RamanujanSelberg.Pl k)
  (y : GL (Fin r) (p.adicCompletion k)) (y' : GL (Fin r) (p'.adicCompletion k)), Z.L2 Sg u → p ∉ Sg → p' ∉ Sg →
  RamanujanSelberg.hecke p y (RamanujanSelberg.hecke p' y' u) = RamanujanSelberg.hecke p' y' (RamanujanSelberg.hecke p y u)
def St3Dens : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (h : RamanujanSelberg.G k r → ℂ), Continuous h →
  HasCompactSupport h → (∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g ∧ h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) →
  ∃ (n : ℕ) (φ : Fin n → RamanujanSelberg.G k r → ℂ) (l : Fin n → LocalElementWord k r), (∀ i, Continuous (φ i) ∧ HasCompactSupport (φ i) ∧
    ∀ v ∉ Sg, (∀ x ∈ RamanujanSelberg.KO v r, ∀ g, φ i (g * RamanujanSelberg.finitePlaceEmbedding v x) = φ i g ∧ φ i (RamanujanSelberg.finitePlaceEmbedding v x * g) = φ i g) ∧
      ∀ g, φ i g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r) ∧ (∀ i, ∀ p ∈ l i, p.1 ∉ Sg) ∧ Z.P h = ∑ i, hkW (l i) (Z.P (φ i))
def XHk : Prop := Unimod → HeckePreservesSphericalL2 ∧ HeckeAdjointSphericalL2
def SphericalHeckeCommuteClaim : Prop := HeckeCommuteSphericalL2
def J : Prop := HeckePreservesSphericalL2 → HeckeAdjointSphericalL2 → HeckeCommuteSphericalL2 → ArtinGalois.BaseChangeLemmaOfInputs.CStep3
end ArtinGalois.AutomorphicHeckeAnalysis.S3
namespace ArtinGalois.ConditionalImplications
def XFin2 : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG → ArtinGalois.AutomorphicHeckeAnalysis.S3.HeckeAdjointSphericalL2 → ArtinGalois.AutomorphicHeckeAnalysis.Sp.FinitenessOfBrumleyThornerZaman
def SliceMeasureOfTowerNorm : Prop := ArtinGalois.PW.TwNorm → SliceMeasureOfMeasurability
end ArtinGalois.ConditionalImplications
