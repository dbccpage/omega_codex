import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelGalois
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.LevelConjugation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.Fam
open ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
def C3d : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N)
  (hS : S.Finite), M.l.ex = 0 → Lev D U Uw S → Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → ∀ i : ℕ,
  (∀ w ∈ S, ∀ tw, ∀ y ∈ X3 M i, M.u.M.π.asAlgebraHom (hkG M w tw) y ∈ X3 M i) ∧
  ∀ σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, Loc w (hn ▸ f.φ) (σw w)) →
    ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module ℂ M')
      (e3 : X3 M i ≃ₗ[ℂ] M' ⊗[ℂ] (⨂[ℂ] w : hS.toFinset, ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w))),
      ∀ (w : hS.toFinset) tw (Tw : ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w) →ₗ[ℂ] ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w)),
        IsLocalHeckeOperator (σw w) (Uw w) tw Tw → ∀ y y' : X3 M i, (y' : M.u.M.Y) = M.u.M.π.asAlgebraHom (hkG M w.1 tw) y →
          e3 y' = TensorProduct.map LinearMap.id (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw)) (e3 y)

def DegDecN : Prop := CuspidalCohomologyHypothesesFlath → ModelExistsIntegralLevel → C2a → C2b → C4z → C3d → LevConjH → CoefficientModuleIsAlgebraic → DegDec
end ArtinGalois.Fam
