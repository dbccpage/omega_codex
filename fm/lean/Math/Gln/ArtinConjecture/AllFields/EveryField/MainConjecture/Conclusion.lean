import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Product
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Main
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {B : L.Base p} [B.Over K.G] {𝔨 : GlobalChoices₂ B} {𝔤 : Ground B K}

theorem GlobalChoices₂.IsGround.finalFields (h : 𝔨.IsGround n 𝔤) (inp : Inputs) (hn : 0 < n) : 𝔤.FinalFields n := TupleFiniteness.finalFields h inp hn

end ArtinAllFields.EF.MC
