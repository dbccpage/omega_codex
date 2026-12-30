import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.ChainsOfFields
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open scoped Classical
noncomputable section
namespace ArtinGalois.HidaSliceComparison
def BridgeJ : Prop := ArtinGalois.ZV.SliceTower → ArtinGalois.ZV.SliceMeasures → ArtinGalois.ReachedChainsBrauerSetting.ReachedChainsCompare → ArtinGalois.ReachedChainsBrauerSetting.BrSetC →
  (∀ (p : ℕ) [Fact p.Prime] (Bz : Z.Base p), Bz.IsStd → ArtinGalois.Z.KatzOp Bz ∧ Z.OneFormMeasureTheorem Bz) →
  ∀ {B : ArtinGalois.Fam.Base} {Bz : Z.Base B.p} (_ : Bz.IsStd) {Δ : ArtinSoluble.Main.Data B} {c : ArtinGalois.Fam.Coef B}
    {G : ArtinSoluble.Main.Ground Δ c} (M : G.Model Bz) {b : ArtinGalois.Fam.FiniteOrderDiamondBase G.D c} (Sl : ArtinGalois.Fam.Slice G.axis b),
    ∃ T : Z.Tower Bz M.S Sl.Λ, M.IsTower Sl T
end ArtinGalois.HidaSliceComparison
