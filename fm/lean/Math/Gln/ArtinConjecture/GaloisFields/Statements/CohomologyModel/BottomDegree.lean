import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.ZeroExponent
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def NoHarmonicCochainsBelowBottomDegree : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A), ∀ i < D.β, X3 M i = ⊥
def C3stab : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A),
  ∀ w ∈ S, ∀ tw, ∀ y ∈ X3 M D.β, M.u.M.π.asAlgebraHom (hkG M w tw) y ∈ X3 M D.β
def BottomDegreeHarmonicIsomorphism : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N)
  (hS : S.Finite), M.l.ex = 0 → Lev D U Uw S → Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) →
  ∀ σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, Loc w (hn ▸ f.φ) (σw w)) →
    ∃ e3 : X3 M D.β ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)),
      ∀ (w : hS.toFinset) tw (Tw : Fix (σw w) (Uw w) →ₗ[ℂ] Fix (σw w) (Uw w)), IsLocalHeckeOperator (σw w) (Uw w) tw Tw →
        ∀ y y' : X3 M D.β, (y' : M.u.M.Y) = M.u.M.π.asAlgebraHom (hkG M w.1 tw) y →
          e3 y' = PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw) (e3 y)
def HarmonicDegreeOfParts : Prop := NoHarmonicCochainsBelowBottomDegree → C3stab → BottomDegreeHarmonicIsomorphism → C3z
end ArtinGalois.HarmonicCochainModel
