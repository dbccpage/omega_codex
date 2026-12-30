import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.RegularAlgebraicWeight
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.CuspidalOccurrence
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

def OccurrenceForSatakeEquivalentForm : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V]
  [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N) (hS : S.Finite),
  Lev D U Uw S → Sph f.φ →
  (∃ f' : RamanujanSelberg.Form D.K, Sph f'.φ ∧ (∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a) ∧ UnitaryTraceFormula.RegAlg f') →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  (∀ i < D.β, GeneralisedHeckeEigenspace₂ D U σ S A i = ⊥) ∧
  ∀ σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, Loc w (hn ▸ f.φ) (σw w)) →
    ∃ e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)), ArtinGalois.CuspidalOccurrence.IsHeckeCompatibleFactorisation D σ U Uw S hS A σw e

def LocEx : Prop := ∀ {B : Base} (D : Datum B) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N), Sph f.φ →
  ∀ w : RamanujanSelberg.Pl D.K, ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, Loc w (hn ▸ f.φ) σ

def BurnsideSubalgebraEqTop : Prop := ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (A : Subalgebra ℂ (Module.End ℂ M)),
  (∀ W : Submodule ℂ M, (∀ a ∈ A, ∀ y ∈ W, a y ∈ W) → W = ⊥ ∨ W = ⊤) → A = ⊤

def CuspidalDescriptionOfOccurrence : Prop := OccurrenceForSatakeEquivalentForm → ArtinGalois.CuspidalOccurrence.OccurrenceInDegreeBeta → ArtinGalois.CuspidalOccurrence.WtConv → ArtinGalois.CuspidalOccurrence.FixVec → ArtinGalois.CuspidalOccurrence.SphLine → ArtinGalois.CuspidalOccurrence.LocIrr → LocEx → BurnsideSubalgebraEqTop →
  ArtinGalois.CuspidalOccurrence.GlobalHeckeOperatorExists → CoefficientModuleIsAlgebraic → RegularAlgebraicModelOfHasWeight → CuspidalCohomologyOfFlath
end ArtinGalois.CuspidalOccurrence
