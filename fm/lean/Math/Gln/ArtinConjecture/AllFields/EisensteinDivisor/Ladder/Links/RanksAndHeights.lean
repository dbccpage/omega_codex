import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.ContributingFamilies
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.IwasawaHeights.Dimension
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.IwasawaHeights.DualClasses
noncomputable section
namespace ArtinAllFields.EisensteinLadder.LinkLocus
open ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {S T U : F.Lev}

theorem isPlain_of_height {A} (hF : F.IsBase (n + 1) A) (hS : S.IsDeep) (hf : S.Full) (l : U ≤ S) {𝔩 : Ideal (Iwasawa O U.LevelClassGroup)} [𝔩.IsPrime]
    (hp : (p : Iwasawa O U.LevelClassGroup) ∈ 𝔩) (h : (raise 𝔩 l).height ≤ 3 + Gal.tamePrimeCount S.primes) : IsPlain U (zp 𝔩) :=
  ArtinAllFieldsProofs.IwasawaPointHeight.isPlain_of_height hF hS hf l hp h

variable (hS : S.IsDeep) (hU : U.IsDeep) (hd : ∀ w ∈ S, w ∈ U → w ∈ pPlaces p) (h1 : Gal.HomsTrivialOffAreMultiples (S ⊔ U) S.primes)
include hS hU hd h1

theorem height_raise (hf : S.Full) (𝔴 : Ideal (Iwasawa O U.LevelClassGroup)) [𝔴.IsPrime] :
    (raise 𝔴 (le_sup_right : U ≤ S ⊔ U)).height = 𝔴.height + Gal.tamePrimeCount S.primes :=
  ArtinAllFieldsProofs.IwasawaPointHeight.height_raise hS hU hd h1 hf 𝔴

theorem isFree {ι : Type} {v : ι → F.Prime} (inj : v.Injective) (hv : ∀ i, v i ∈ S.primes) {τ φ : ι → F.G}
    (h : ∀ i, Marked.IsDeep ⟨(v i).place, τ i, φ i⟩ F.G) :
    IsFreeFamily p (Sum.elim (fun i => (S ⊔ U).toCl (τ i)) fun i => (S ⊔ U).toCl (φ i)) ∧
      ∀ i, of ℤ_[p] (U.toCl (φ i)) - 1 ∈ nonZeroDivisors U.Λ :=
  ArtinAllFieldsProofs.IwasawaPointHeight.isFree h1 inj hv h

theorem exists_infinite_order {w} (hw : w ∈ S) (hw' : w ∉ U) : ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (U.toCl g) :=
  ArtinAllFieldsProofs.IwasawaPointHeight.exists_infinite_order hS h1 hw hw'

end ArtinAllFields.EisensteinLadder.LinkLocus
