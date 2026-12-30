import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.SomeDegree
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.ZCoh
def HeckeCompatible (L : NumberFieldOddRank) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin L.N) L.K) V) (U : Subgroup (FiniteAdelicGL₁₂ L))
    (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K))) (S : Set (RamanujanSelberg.Pl L.K)) (hS : S.Finite)
    (A : RamanujanSelberg.Pl L.K → Multiset ℂ) (σw : ∀ w : RamanujanSelberg.Pl L.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N)
    (e : GeneralisedEigenspace L U σ S A (β L) ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w))) : Prop :=
  ∀ (w : hS.toFinset) (t : FiniteAdelicGL₁₂ L) (tw : GL (Fin L.N) (w.1.adicCompletion L.K))
    (φ : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ)) (Tw : ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w) →ₗ[ℂ] ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w)),
    (∀ w' : RamanujanSelberg.Pl L.K, w' ≠ w.1 → comp L t w' = 1) → comp L t w.1 = tw.val → IsHeckeOperator L U σ t φ →
    ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw w) (Uw w) tw Tw → ∀ y,
      CohomologyEndomorphism₃ L U σ φ (β L) (e.symm y : HcV L U σ (β L)) =
        (e.symm (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw) y) : HcV L U σ (β L))
def Core2L (L : NumberFieldOddRank) [IsTotallyComplex L.K] : Prop := ArtinGalois.CuspidalCohomologyInputs.CuspidalCohomologyHypothesesFlath → ∀ (wt : (L.K →+* ℂ) → Fin L.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin L.N) L.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (f : RamanujanSelberg.Form L.K) (A : RamanujanSelberg.Pl L.K → Multiset ℂ) (hn : f.n = L.N) (hS : S.Finite),
  Lev L U Uw S → ArtinGalois.Aut.Sph f.φ →
  (∃ f' : RamanujanSelberg.Form L.K, ArtinGalois.Aut.Sph f'.φ ∧ (∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a) ∧ UnitaryTraceFormula.RegAlg f') →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedEigenspace L U σ S A i ≠ ⊥) →
  (∀ i < β L, GeneralisedEigenspace L U σ S A i = ⊥) ∧
  ∀ σw : ∀ w : RamanujanSelberg.Pl L.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N, (∀ w, ArtinGalois.Aut.Loc w (hn ▸ f.φ) (σw w)) →
    ∃ e : GeneralisedEigenspace L U σ S A (β L) ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w)), HeckeCompatible L σ U Uw S hS A σw e
def SphLineL (L : NumberFieldOddRank) : Prop := ∀ (f : RamanujanSelberg.Form L.K) (hn : f.n = L.N) (w : RamanujanSelberg.Pl L.K) (a : Multiset ℂ)
  (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N), ArtinGalois.Aut.Sph f.φ → RamanujanSelberg.Sat w f.φ a → ArtinGalois.Aut.Loc w (hn ▸ f.φ) σ →
  Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix σ (RamanujanSelberg.KO w L.N)) = 1
def LocExL (L : NumberFieldOddRank) : Prop := ∀ (f : RamanujanSelberg.Form L.K) (hn : f.n = L.N), ArtinGalois.Aut.Sph f.φ →
  ∀ w : RamanujanSelberg.Pl L.K, ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N, ArtinGalois.Aut.Loc w (hn ▸ f.φ) σ
def HeckeOperatorExists (L : NumberFieldOddRank) : Prop := ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin L.N) L.K) V) U Uw S, Lev L U Uw S → ∀ t, ∃ φ, IsHeckeOperator L U σ t φ
def SphLineAll : Prop := ∀ L : NumberFieldOddRank, SphLineL L
def LocExAll : Prop := ∀ L : NumberFieldOddRank, LocExL L
def HeckeOperatorExistsAll : Prop := ∀ L : NumberFieldOddRank, HeckeOperatorExists L
def Core2All : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], Core2L L
def IsotypicSpaceOfSphericalLine : Prop := Core2All → SphLineAll → LocExAll → HeckeOperatorExistsAll → ArtinGalois.CuspidalOccurrence.LocIrr → ArtinGalois.CuspidalOccurrence.BurnsideSubalgebraEqTop → P2L
end ArtinGalois.ZCoh
