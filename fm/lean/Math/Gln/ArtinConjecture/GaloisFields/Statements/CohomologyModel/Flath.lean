import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.FixedVectorSpace
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def FlathAutomorphicInput : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (hS : S.Finite) p0, M.l.ex = 0 →
  Lev D U Uw S → Set.InjOn (cochainEntry M p0) (X3 M D.β) →
  FiniteDimensional ℂ (PUp M p0) ∧
  (∀ (w : hS.toFinset) tw, ∃ T : LocalFixedVectors M w →ₗ[ℂ] LocalFixedVectors M w, IsLocalHeckeOnFixed M w (cG M.hN _ tw) T) ∧
  (∀ (w : hS.toFinset) tw, ∀ z ∈ PUp M p0, finiteAdelicHeckeAction M (hkG M w.1 tw) z ∈ PUp M p0) ∧
  ((∃ w : hS.toFinset, LocalFixedVectors M w = ⊥) → PUp M p0 = ⊥) ∧
  ((∀ w : hS.toFinset, LocalFixedVectors M w ≠ ⊥) → PUp M p0 ≠ ⊥ ∧
    (∀ w : hS.toFinset, FiniteDimensional ℂ (LocalFixedVectors M w)) ∧
    (∀ w w' : hS.toFinset, w ≠ w' → ∀ tw tw', ∀ z ∈ PUp M p0,
      finiteAdelicHeckeAction M (hkG M w.1 tw) (finiteAdelicHeckeAction M (hkG M w'.1 tw') z) = finiteAdelicHeckeAction M (hkG M w'.1 tw') (finiteAdelicHeckeAction M (hkG M w.1 tw) z)) ∧
    (∀ L : Submodule ℂ (PUp M p0), (∀ (w : hS.toFinset) tw, ∀ z ∈ L, ∀ z' : PUp M p0,
      (z' : M.u.d.g.π.E) = finiteAdelicHeckeAction M (hkG M w.1 tw) z → z' ∈ L) → L = ⊥ ∨ L = ⊤) ∧
    (∀ (w : hS.toFinset) (L : Submodule ℂ (LocalFixedVectors M w)), (∀ tw (T : LocalFixedVectors M w →ₗ[ℂ] LocalFixedVectors M w),
      IsLocalHeckeOnFixed M w (cG M.hN _ tw) T → ∀ v ∈ L, T v ∈ L) → L = ⊥ ∨ L = ⊤) ∧
    (∀ w : hS.toFinset, ∃ j : LocalFixedVectors M w →ₗ[ℂ] PUp M p0, Function.Injective j ∧ ∀ tw (T : LocalFixedVectors M w →ₗ[ℂ] LocalFixedVectors M w),
      IsLocalHeckeOnFixed M w (cG M.hN _ tw) T → ∀ v, ((j (T v) : PUp M p0) : M.u.d.g.π.E) = finiteAdelicHeckeAction M (hkG M w.1 tw) (j v)))
def FlathAtIndexOfInput : Prop := FlathAutomorphicInput → FlathAtIndex
end ArtinGalois.HarmonicCochainModel
