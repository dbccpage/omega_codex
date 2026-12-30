import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.TensorDescription
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
section carriers2
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A)
def cochainEntry (p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) : M.u.M.Y →ₗ[ℂ] M.u.d.g.π.E :=
  (LinearMap.proj p).comp M.u.i
def PUp (p0 : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) : Submodule ℂ M.u.d.g.π.E :=
  (X3 M D.β).map (cochainEntry M p0)
end carriers2
def KTypeMultiplicityOne : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A), M.l.ex = 0 → Lev D U Uw S →
  ∃ p0, Set.InjOn (cochainEntry M p0) (X3 M D.β)
def FlathAtIndex : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (hS : S.Finite) p0, M.l.ex = 0 →
  Lev D U Uw S → Set.InjOn (cochainEntry M p0) (X3 M D.β) →
  ∃ F : PUp M p0 ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, LocalFixedVectors M w), ∀ (w : hS.toFinset) tw,
    ∃ T : LocalFixedVectors M w →ₗ[ℂ] LocalFixedVectors M w, IsLocalHeckeOnFixed M w (cG M.hN _ tw) T ∧ ∀ z z' : PUp M p0,
      (z' : M.u.d.g.π.E) = finiteAdelicHeckeAction M (hkG M w.1 tw) z → F z' = PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w T) (F z)
def C3isoOf2 : Prop := KTypeMultiplicityOne → FlathAtIndex → LocalFixedVectorsAgree → BottomDegreeHarmonicIsomorphism
end ArtinGalois.HarmonicCochainModel
