import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.OrbitSum
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.IdentityOrbitIntegral
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces
variable {k : Fld} [NumberField k] [IsCMField k]
def FixedRationalUnipotent (g : GlobalChoices k) (N : ℕ) : Subgroup (RamanujanSelberg.G k N) :=
  AdelicUpperUnipotent k N ⊓ RationalGeneralLinear k N ⊓ (Matrix.GeneralLinearGroup.map g.c.toRingHom).eqLocus (MonoidHom.id _)
def FixedAdelicUnipotent (g : GlobalChoices k) (N : ℕ) : Subgroup (RamanujanSelberg.G k N) :=
  AdelicUpperUnipotent k N ⊓ (Matrix.GeneralLinearGroup.map g.c.toRingHom).eqLocus (MonoidHom.id _)
def uH (g : GlobalChoices k) (N r : ℕ) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) : RamanujanSelberg.G k N :=
  GlobalChoices.un (of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩) else 0)
def μY (g : GlobalChoices k) (N r : ℕ) : Measure ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :=
  (Measure.pi fun _ => g.μm).prod (Measure.pi fun _ => g.μ)
def IsCoord (g : GlobalChoices k) (N : ℕ) (e : FixedAdelicUnipotent g N × ((QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k)) ≃ᵐ AdelicUpperUnipotent k N) : Prop :=
  ∀ p, (e p).1 = p.1.1 * uH g N 0 p.2
def UnipotentProductMeasure (g : GlobalChoices k) (N : ℕ) (e : FixedAdelicUnipotent g N × ((QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k)) ≃ᵐ AdelicUpperUnipotent k N)
    (ν : Measure (FixedAdelicUnipotent g N)) : Prop :=
  SigmaFinite ν ∧ SigmaFinite (μY g N 0) ∧ (g.Z N).μU = (ν.prod (μY g N 0)).map e
def UnipotentFundamentalDomainExists : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) e ν, IsCoord g N e → UnipotentProductMeasure g N e ν →
  ∃ D, IsFundamentalDomain ((FixedRationalUnipotent g N).subgroupOf (FixedAdelicUnipotent g N)) D ν
def UnipotentQuotientVolumeOne : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) e ν D, IsCoord g N e → UnipotentProductMeasure g N e ν →
  IsFundamentalDomain ((FixedRationalUnipotent g N).subgroupOf (FixedAdelicUnipotent g N)) D ν → ν D = 1
end ArtinGalois.AutomorphicHeckeAnalysis.IdentityOrbitIntegral
