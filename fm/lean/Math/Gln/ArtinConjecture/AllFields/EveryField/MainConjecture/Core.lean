import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Stage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.Point
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {K : Fld E} [B.Over K.G] {ι R R' : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] (j : Blk.Unr p →+* R) {x : MatRep K.G ι R} {X S₀ S T : K.Lev}
variable (𝔤 : Ground B K) {n : ℕ} {A : Type} [CommRing A] [IsCNL A] [Algebra ℤ_[p] A] {Q : K.Lev} {P : Rep p n A} {φ : A →+* R} [IsLocalHom φ] {θ : Sys K R}

theorem Ground.main [IsDomain R] [CharZero R] (fam : IsFamily Q P) (fin : 𝔤.FinalFields n) (int : 𝔤.Interpolates j Q P φ θ)
    (res : ∀ S ≥ 𝔤.X ⊔ Q, Associated (mapCoeff _ (residue _) (θ S)) (mapCoeff _ (residue _) (Xi B 𝔤.t j ((P.map φ).rep K) S))) (l : 𝔤.X ⊔ Q ≤ S) :
    Sim (tameKer 𝔤.X.set Q.set S) (θ S) (Xi B 𝔤.t j ((P.map φ).rep K) S) := CoreGluing.main 𝔤 fam fin int res l

end ArtinAllFields.EF.MC
