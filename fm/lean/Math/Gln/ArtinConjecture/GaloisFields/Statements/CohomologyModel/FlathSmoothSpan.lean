import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.FlathParts
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
section carriers3
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A)
def PSp (p0 : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) : Submodule ℂ M.u.d.g.π.E :=
  Submodule.span ℂ (⋃ g : AutomorphicCohomology.GfN D.K M.n, actF M g '' (PUp M p0 : Set M.u.d.g.π.E))
def LevelFixedVectors₂ (W : Submodule ℂ M.u.d.g.π.E) : Submodule ℂ M.u.d.g.π.E :=
  W ⊓ ⨅ k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K, LinearMap.ker (actF M k.1 - LinearMap.id)
end carriers3
def SpanSmoothIrreducible : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (hS : S.Finite) p0, M.l.ex = 0 →
  Lev D U Uw S → Set.InjOn (cochainEntry M p0) (X3 M D.β) → (∀ w : RamanujanSelberg.Pl D.K, M.Pi.IsLoc w (M.Pi.loc w)) →
  FiniteDimensional ℂ (PUp M p0) → (∀ w : hS.toFinset, LocalFixedVectors M w ≠ ⊥) →
  (∀ x ∈ PSp M p0, ∃ H : Subgroup (AutomorphicCohomology.GfN D.K M.n), H ≤ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K ∧ (H.subgroupOf (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K).FiniteIndex ∧
    ∀ h ∈ H, actF M h x = x) ∧
  (∀ W ≤ PSp M p0, (∀ g, ∀ x ∈ W, actF M g x ∈ W) → W = ⊥ ∨ W = PSp M p0) ∧
  LevelFixedVectors₂ M (PSp M p0) = PUp M p0
def BernsteinHeckeIrreducible : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) p0, M.l.ex = 0 →
  Lev D U Uw S → Set.InjOn (cochainEntry M p0) (X3 M D.β) → (∀ w : RamanujanSelberg.Pl D.K, M.Pi.IsLoc w (M.Pi.loc w)) →
  FiniteDimensional ℂ (PUp M p0) →
  (∀ x ∈ PSp M p0, ∃ H : Subgroup (AutomorphicCohomology.GfN D.K M.n), H ≤ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K ∧ (H.subgroupOf (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K).FiniteIndex ∧
    ∀ h ∈ H, actF M h x = x) →
  (∀ W ≤ PSp M p0, (∀ g, ∀ x ∈ W, actF M g x ∈ W) → W = ⊥ ∨ W = PSp M p0) →
  LevelFixedVectors₂ M (PSp M p0) = PUp M p0 →
  ∀ L : Submodule ℂ (PUp M p0), (∀ (w : RamanujanSelberg.Pl D.K) tw, ∀ z ∈ L, ∀ z' : PUp M p0,
    (z' : M.u.d.g.π.E) = finiteAdelicHeckeAction M (hkG M w tw) z → z' ∈ L) → L = ⊥ ∨ L = ⊤
def SphericalHeckeActsByScalars : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) p0, M.l.ex = 0 →
  Lev D U Uw S → Set.InjOn (cochainEntry M p0) (X3 M D.β) → (∀ w : RamanujanSelberg.Pl D.K, M.Pi.IsLoc w (M.Pi.loc w)) →
  FiniteDimensional ℂ (PUp M p0) → ∀ w : RamanujanSelberg.Pl D.K, w ∉ S → ∀ tw, ∃ c : ℂ, ∀ z ∈ PUp M p0,
    finiteAdelicHeckeAction M (hkG M w tw) z = c • z
def FgJointOf : Prop := SpanSmoothIrreducible → BernsteinHeckeIrreducible → SphericalHeckeActsByScalars → FgJoint
end ArtinGalois.HarmonicCochainModel
