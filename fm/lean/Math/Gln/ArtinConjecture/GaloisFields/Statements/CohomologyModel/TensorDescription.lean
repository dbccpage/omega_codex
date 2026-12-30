import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.BottomDegree
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
section carriers
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A)
def toEnd (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : (E ≃ₗᵢ[ℂ] E) →* Module.End ℂ E where
  toFun f := f.toLinearEquiv.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
def finiteAdelicRepresentation : Representation ℂ (AutomorphicCohomology.GfN D.K M.n) M.u.d.g.π.E :=
  (toEnd M.u.d.g.π.E).comp (M.u.d.g.π.ρ.comp (M.u.d.g.e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr _ _)))
def actF (x : AutomorphicCohomology.GfN D.K M.n) : M.u.d.g.π.E →ₗ[ℂ] M.u.d.g.π.E := finiteAdelicRepresentation M x
def finiteAdelicHeckeAction (r : MonoidAlgebra ℂ (AutomorphicCohomology.GfN D.K M.n)) : M.u.d.g.π.E →ₗ[ℂ] M.u.d.g.π.E :=
  (finiteAdelicRepresentation M).asAlgebraHom r
def LevelFixedVectors₅ : Submodule ℂ M.u.d.g.π.E :=
  M.Zs ⊓ ⨅ k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K, LinearMap.ker (actF M k.1 - LinearMap.id)
def TransportedLocalLevel (w : RamanujanSelberg.Pl D.K) : Subgroup (GL (Fin (M.n + 1)) (w.adicCompletion D.K)) := (Uw w).map (cG M.hN _)
def LocalFixedVectors (w : RamanujanSelberg.Pl D.K) : Submodule ℂ (M.Pi.loc w).Y :=
  ⨅ g ∈ TransportedLocalLevel M w, LinearMap.ker ((M.Pi.loc w).π g - 1)
def IsLocalHeckeOnFixed (w : RamanujanSelberg.Pl D.K) (t : GL (Fin (M.n + 1)) (w.adicCompletion D.K)) (T : LocalFixedVectors M w →ₗ[ℂ] LocalFixedVectors M w) : Prop :=
  ∀ v : LocalFixedVectors M w, ((T v : LocalFixedVectors M w) : (M.Pi.loc w).Y) =
    ∑ᶠ h ∈ MulAction.orbit (TransportedLocalLevel M w) (t : GL (Fin (M.n + 1)) (w.adicCompletion D.K) ⧸ TransportedLocalLevel M w), (M.Pi.loc w).π (Quotient.out h) v
end carriers
def HarmonicHighestWeightCount : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A), M.l.ex = 0 → Lev D U Uw S →
  ∃ e : X3 M D.β ≃ₗ[ℂ] LevelFixedVectors₅ M, ∀ w ∈ S, ∀ tw, ∀ y y' : X3 M D.β, (y' : M.u.M.Y) = M.u.M.π.asAlgebraHom (hkG M w tw) y →
    ((e y' : LevelFixedVectors₅ M) : M.u.d.g.π.E) = finiteAdelicHeckeAction M (hkG M w tw) (e y)
def FlathFixedVectors : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (hS : S.Finite), M.l.ex = 0 →
  Lev D U Uw S → ∃ F : LevelFixedVectors₅ M ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, LocalFixedVectors M w), ∀ (w : hS.toFinset) tw,
    ∃ T : LocalFixedVectors M w →ₗ[ℂ] LocalFixedVectors M w, IsLocalHeckeOnFixed M w (cG M.hN _ tw) T ∧ ∀ z z' : LevelFixedVectors₅ M,
      (z' : M.u.d.g.π.E) = finiteAdelicHeckeAction M (hkG M w.1 tw) z → F z' = PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w T) (F z)
def LocalFixedVectorsAgree : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N),
  M.l.ex = 0 → Lev D U Uw S → Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) →
  ∀ σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, Loc w (hn ▸ f.φ) (σw w)) → ∀ w ∈ S,
    ∃ b : LocalFixedVectors M w ≃ₗ[ℂ] Fix (σw w) (Uw w), ∀ tw (T' : LocalFixedVectors M w →ₗ[ℂ] LocalFixedVectors M w)
      (T : Fix (σw w) (Uw w) →ₗ[ℂ] Fix (σw w) (Uw w)), IsLocalHeckeOnFixed M w (cG M.hN _ tw) T' → IsLocalHeckeOperator (σw w) (Uw w) tw T →
        ∀ v, b (T' v) = T (b v)
def C3isoOf : Prop := HarmonicHighestWeightCount → FlathFixedVectors → LocalFixedVectorsAgree → BottomDegreeHarmonicIsomorphism
end ArtinGalois.HarmonicCochainModel
