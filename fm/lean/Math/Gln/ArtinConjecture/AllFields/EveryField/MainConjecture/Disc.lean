import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Main02
noncomputable section 
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K F : Fld E} {n e : ℕ} {R : Type} [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] {P : Rep p n R}
  {𝔞 : Ideal R} {Q S X : K.Lev} {keep : 𝔾 p} {A N N' : Set (Place p)}

theorem IsTuple.purges_reached (h : IsTuple (wildLev K) P) (op : maximalIdeal R ^ e ≤ 𝔞) (ne : 𝔞 ≠ ⊤) (c : Clean P 𝔞 A K) (keep)
    (hS : ∀ w ∈ S, w.IsFixed) : Purges keep S.setᶜ (Reached P 𝔞) K := FlagPathCongruence.main h op ne c keep hS

end ArtinAllFields.EF.MC
