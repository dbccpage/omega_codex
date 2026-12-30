import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Eigenvalues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Disc
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Hypotheses
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicity
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Main
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {B : L.Base p} {𝔨 : GlobalChoices₂ B} {𝔫 : Sh.Num F} (𝔬 : FieldChoices 𝔨 𝔫) {Q : F.Lev} {A O : Type}
  [CommRing A] [IsCNL A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℤ_[p] A] [CommRing O] [IsCNL O] [PComplete p O] [Algebra ℤ_[p] O]
  [Algebra (Witt p) O] [Ints p O] [Fits p O] {P : Rep p n A}

theorem IsTuple.exists_eig (h : IsTuple Q P) (inp : Inputs) (hn : 0 < n) (f : A →+* O) {δ : _ → Q.H →* Oˣ} (nb : Numbers δ (P.map f))
    (irr : ∀ w ∈ tames Q, ∀ i k, i ≠ k → ∃ g : F.G, ↑g ∈ w.D ∧ (δ i (Q.loc w g)).1 ≠ algebraMap ℤ_[p] O (F.ε g) * δ k (Q.loc w g)) :
    ∃ θ, 𝔬.patchedTheta.IsEig δ ((P.map f).rep F) θ := TupleDescent.exists_eig 𝔬 h inp hn f nb irr

end ArtinAllFields.EF.MC
