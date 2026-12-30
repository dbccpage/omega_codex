import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.CoreDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElementPart02
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Values
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sign.Main
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {K : Fld E} [B.Over K.G] {ι R R' : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] (j : Blk.Unr p →+* R) {x : MatRep K.G ι R} {X S₀ S T : K.Lev}
variable (𝔤 : Ground B K) {O I J : Type} [CommRing O] [IsCNL O] [PComplete p O] [Ints p O] [Finite J] {mem : I → R →+* O} [∀ a, IsLocalHom (mem a)]

theorem Ground.stage (hm : Members j mem) (hx : Small S₀ x) (l : 𝔤.X ≤ S₀) (m : Mod S₀ S) {U : OpenSubgroup S.LevelClassGroup} (hU : IsKer 𝔤.X.set ∅ U)
    {𝔞 : J → Ideal R} (ne : ∀ k, 𝔞 k ≠ ⊤) (H : ∀ k, virtualCharacter U ∈ induced K 𝔤.X.set (𝔤.IsFinal j mem x (𝔞 k))) {a θ}
    (hθ : 𝔤.IsEigen S₀ (x.map (mem a)) θ) : Star ((⨅ k, 𝔞 k).map (mem a)) U (θ S) (Xi B 𝔤.t Ints.unr (x.map (mem a)) S) :=
  CharacterRelations.stage 𝔤 hm hx l m (CharacterRelations.triv_of_ker hU) H hθ

end ArtinAllFields.EF.MC
