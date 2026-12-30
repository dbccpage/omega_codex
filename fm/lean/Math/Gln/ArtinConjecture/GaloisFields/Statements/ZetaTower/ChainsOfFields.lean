import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeFamilies
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.CharactersToralPlaces
import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardData
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (CanP)
open DworkFamily.St (cyc)
open scoped Classical
noncomputable section
namespace ArtinGalois.ReachedChainsBrauerSetting
def ReachedChainsCompare : Prop := ∀ {B : ArtinGalois.Fam.Base} {Bz : Z.Base B.p} {Δ : ArtinSoluble.Main.Data B} {c : ArtinGalois.Fam.Coef B}
  {G : ArtinSoluble.Main.Ground Δ c} (M : G.Model Bz) (L : LimitField B.p), Z.Reached M.S L → ∃ R : ArtinGalois.ZW.Reached G.D G.A, R.L = L
def BrSetC : Prop := ∀ {B : ArtinGalois.Fam.Base} {Bz : Z.Base B.p} {Δ : ArtinSoluble.Main.Data B} {c : ArtinGalois.Fam.Coef B}
  {G : ArtinSoluble.Main.Ground Δ c} (M : G.Model Bz), cyc B.p ≤ G.D.K ∧ G.D.N = B.p ∧ ArtinGalois.ZW.Fits Bz ∧
    M.S.K = LimitField.ofField B.p G.D.K ∧ M.S.pR = ArtinGalois.Fam.FamilyThroughAnchor.SR G.D ∧ pPlaces B.p ∪ M.S.R = M.S.pR ∧
    ArtinGalois.ZX.InvolK G.D M.S.c
def BridgeJ : Prop := ArtinGalois.ZX.BaseChangeSliceTower → ArtinGalois.ZX.BaseChangeSliceMeasures → ReachedChainsCompare → BrSetC →
  (∀ (p : ℕ) [Fact p.Prime] (Bz : Z.Base p), Bz.IsStd → ArtinGalois.Z.KatzOp Bz ∧ Z.OneFormMeasureTheorem Bz) →
  ∀ {B : ArtinGalois.Fam.Base} {Bz : Z.Base B.p} (_ : Bz.IsStd) {Δ : ArtinSoluble.Main.Data B} {c : ArtinGalois.Fam.Coef B}
    {G : ArtinSoluble.Main.Ground Δ c} (M : G.Model Bz) {b : ArtinGalois.Fam.FiniteOrderDiamondBase G.D c} (Sl : ArtinGalois.Fam.Slice G.axis b), ∃ T : Z.Tower Bz M.S Sl.Λ, M.IsTower Sl T
end ArtinGalois.ReachedChainsBrauerSetting
