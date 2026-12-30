import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.LimitDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.CentralUnitAction
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open CategoryTheory IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (Oper TruncatedStageRing)
open ArtinAllFields.Cx (Af IsClassFn)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] [CommRing R] {D : Setting p} {n b : ℕ}
  {S : D.K.Lev} {𝔱 : ComplexChoices W D}

variable (𝔱) in
theorem exists_cen (dp : S.IsDeep) (hb : b + 2 * D.b ≤ n) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ ω : (Af 𝔱.𝔫.K)ˣ →* (TruncatedStageRing (𝔱.fr n S).Λ i.1)ˣ, IsLocallyConstant ω ∧
    ∀ k, ∀ z ∈ wildUnits p 𝔱.𝔫.K, ∀ v, (((𝔱.𝔫.sharp (𝔱.fr n S).y.st).obj (𝔱.crit n b S) i).X k).ρ
      (ArtinAllFields.Cx.part (𝔱.𝔫.lev S i.2) (𝔱.𝔫.X.nat (ArtinAllFields.Cx.diag fun _ => z))) v = (ω z).val • v :=
  (CentralUnitAction.crit 𝔱 dp hb).mono fun _ h => h.imp fun _ h => ⟨h.1, fun k z m => h.2 z m.1 m.2 k⟩

end ArtinAllFields.EF.Rat.CompressionRigidity
