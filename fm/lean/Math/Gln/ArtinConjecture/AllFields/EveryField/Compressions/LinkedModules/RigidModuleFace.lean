import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.OccursOnFace
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.InductionStep
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱)

theorem exists_mass (dp : S.IsDeep) (hS : S.Large) : ∃ ℓ, IsMass (S := S) (𝔷 := 𝔷) ℓ := ⟨fun s c => ⟨_, Purity₃.BranchLemmas.ok_none_of_isDeepModulus 𝔷 dp hS (RigidFaces.own (S := S) 0).mdl s c.1 c.2⟩, fun _ _ => rfl⟩

theorem falls (e : C.k' = 0) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (fits : b + 2 * D.b ≤ C.k) :
    ∀ᶠ S in high A, ∀ ℓ, IsMass ℓ → ∃ d, (𝔷.zetaAlphabet true S).IsStep 𝔶 C d b ∧ Falls _ ℓ 𝔶 b C d ∧ Inherits _ ℓ 𝔶 b C d := by
  filter_upwards [𝔷.isStep' e y y' b, 𝔷.exists_units C y y' b, TowerConstituents.ready 𝔱 y', RigidFaces.on_face 𝔷 e y y' fits, RigidFaces.inherits 𝔷 e y y' fits] with S st ⟨u, hu⟩ r face inh ℓ mass
  obtain ⟨d, bd, can, -⟩ := ZetaOperatorFamily.exists_bd u (TowerConstituents.deep r) r.large e b
  refine ⟨d, st u d hu bd can, fun M 𝔣 on rig foot ch meets => ?_, inh u d ℓ hu bd mass⟩
  obtain ⟨ν, s, x, h⟩ := face r (TowerConstituents.deep r) ℓ mass M 𝔣 on rig foot ch meets
  exact TowerConstituents.onEnd e (TowerConstituents.deep r) r.large bd can (hu.face s) (.inr fits) on.2 h

end ArtinAllFields.EF.Rat.LinkedModules
