import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.Flath
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def FgEasy : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (hS : S.Finite) p0, M.l.ex = 0 →
  Lev D U Uw S → Set.InjOn (cochainEntry M p0) (X3 M D.β) →
  FiniteDimensional ℂ (PUp M p0) ∧
  (∀ (w : hS.toFinset) tw, ∃ T : LocalFixedVectors M w →ₗ[ℂ] LocalFixedVectors M w, IsLocalHeckeOnFixed M w (cG M.hN _ tw) T) ∧
  (∀ (w : hS.toFinset) tw, ∀ z ∈ PUp M p0, finiteAdelicHeckeAction M (hkG M w.1 tw) z ∈ PUp M p0) ∧
  (∀ w w' : hS.toFinset, w ≠ w' → ∀ tw tw', ∀ z ∈ PUp M p0,
    finiteAdelicHeckeAction M (hkG M w.1 tw) (finiteAdelicHeckeAction M (hkG M w'.1 tw') z) = finiteAdelicHeckeAction M (hkG M w'.1 tw') (finiteAdelicHeckeAction M (hkG M w.1 tw) z))
def FgIsLoc : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (hS : S.Finite) p0, M.l.ex = 0 →
  Lev D U Uw S → Set.InjOn (cochainEntry M p0) (X3 M D.β) → ∀ w : RamanujanSelberg.Pl D.K, M.Pi.IsLoc w (M.Pi.loc w)
def FgZero : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (hS : S.Finite) p0, M.l.ex = 0 →
  Lev D U Uw S → Set.InjOn (cochainEntry M p0) (X3 M D.β) → (∀ w : RamanujanSelberg.Pl D.K, M.Pi.IsLoc w (M.Pi.loc w)) →
  (∃ w : hS.toFinset, LocalFixedVectors M w = ⊥) → PUp M p0 = ⊥
def FgEmb : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (hS : S.Finite) p0, M.l.ex = 0 →
  Lev D U Uw S → Set.InjOn (cochainEntry M p0) (X3 M D.β) → (∀ w : RamanujanSelberg.Pl D.K, M.Pi.IsLoc w (M.Pi.loc w)) →
  FiniteDimensional ℂ (PUp M p0) → (∀ w : hS.toFinset, LocalFixedVectors M w ≠ ⊥) →
  PUp M p0 ≠ ⊥ ∧ ∀ w : hS.toFinset, ∃ j : LocalFixedVectors M w →ₗ[ℂ] PUp M p0, Function.Injective j ∧ ∀ tw (T : LocalFixedVectors M w →ₗ[ℂ] LocalFixedVectors M w),
    IsLocalHeckeOnFixed M w (cG M.hN _ tw) T → ∀ v, ((j (T v) : PUp M p0) : M.u.d.g.π.E) = finiteAdelicHeckeAction M (hkG M w.1 tw) (j v)
def FgIrr : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (hS : S.Finite) p0, M.l.ex = 0 →
  Lev D U Uw S → Set.InjOn (cochainEntry M p0) (X3 M D.β) → (∀ w : RamanujanSelberg.Pl D.K, M.Pi.IsLoc w (M.Pi.loc w)) →
  (∀ w : hS.toFinset, LocalFixedVectors M w ≠ ⊥) → ∀ (w : hS.toFinset) (L : Submodule ℂ (LocalFixedVectors M w)),
    (∀ tw (T : LocalFixedVectors M w →ₗ[ℂ] LocalFixedVectors M w), IsLocalHeckeOnFixed M w (cG M.hN _ tw) T → ∀ v ∈ L, T v ∈ L) → L = ⊥ ∨ L = ⊤
def FgJoint : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (hS : S.Finite) p0, M.l.ex = 0 →
  Lev D U Uw S → Set.InjOn (cochainEntry M p0) (X3 M D.β) → (∀ w : RamanujanSelberg.Pl D.K, M.Pi.IsLoc w (M.Pi.loc w)) →
  FiniteDimensional ℂ (PUp M p0) → (∀ (w : hS.toFinset) tw, ∀ z ∈ PUp M p0, finiteAdelicHeckeAction M (hkG M w.1 tw) z ∈ PUp M p0) →
  (∀ w : hS.toFinset, LocalFixedVectors M w ≠ ⊥) → ∀ L : Submodule ℂ (PUp M p0), (∀ (w : hS.toFinset) tw, ∀ z ∈ L, ∀ z' : PUp M p0,
    (z' : M.u.d.g.π.E) = finiteAdelicHeckeAction M (hkG M w.1 tw) z → z' ∈ L) → L = ⊥ ∨ L = ⊤
def FlathInputOfParts : Prop := FgEasy → FgIsLoc → FgZero → FgEmb → FgIrr → FgJoint → FlathAutomorphicInput
end ArtinGalois.HarmonicCochainModel
