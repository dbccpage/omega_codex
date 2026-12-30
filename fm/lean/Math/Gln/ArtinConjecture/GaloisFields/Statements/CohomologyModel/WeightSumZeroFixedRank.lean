import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.IntegralLevels
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.Aut
def WtZero2 : Prop := ∀ {B : Base} (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.RCt.IsWt wt σ → ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ),
  f.n = D.N → Lev D U Uw S → Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  (∑ τ, ∑ j, (wt τ j : ℝ)) = 0
def IntegralLevelModelOfWeightSumZeroAtRank : Prop := ArtinGalois.RCt.GeneralLinearGeometryStatement → WtZero2 → ModelExistsIntegralLevel
end ArtinGalois.HarmonicCochainModel
