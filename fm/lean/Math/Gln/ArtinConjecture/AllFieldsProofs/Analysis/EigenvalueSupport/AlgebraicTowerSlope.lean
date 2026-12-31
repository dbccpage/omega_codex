import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.FiniteSlope
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.An.Block ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.EF.Sh
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : An.Block D 𝔫)

theorem isSlope_ind_alg' (𝒱' : Weight D.N) {R : ℕ → Type} [∀ n, CommRing (R n)] (hp : ∀ n, IsNilpotent (p : R n))
    (j : (i : ArtinAllFields.Pat.StageIndex₂) → (u : V.ι) → NormalClosureIntegers (V.𝒦 u) →+* R i.1) :
    Sh.IsSlope p V.set 1 fun i => Sh.one.obj (V.ind (V.alg' 𝒱' (j i))) :=
  V.toPlaces.isSlope_ind_rows' V.k hp j (fun u σ => if ArtinSoluble.L.side σ = V.s u then V.𝒱 else 𝒱')

end ArtinAllFieldsProofs.InducedTowerSupport
