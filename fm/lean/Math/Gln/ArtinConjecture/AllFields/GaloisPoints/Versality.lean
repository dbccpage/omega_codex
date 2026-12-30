import Gln.ArtinConjecture.AllFields.GaloisPoints.VersalityProof
import Gln.ArtinConjecture.AllFields.GaloisPoints.RepresentationLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.Versality.Main
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.VersalityExtension.ThickRepresentations
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A k ι : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k]
  [Fintype ι] [DecidableEq ι] {S : F.Lev} {ρ : MatRep F.G ι k}
open Matrix

theorem Plain.eventually_versal (hρ : ρ.IsRep A S.set) (pl : Plain ρ) (hF : F.F1) (hS : S.L1)
    (h0 : ∀ v ∈ S.primes, localInv ρ.lin v.place = ⊥ ∧ localInv ρ.dual.lin v.place = ⊥) :
    ∀ᶠ T in big F, S ≤ T → (∀ w ∈ T.primes \ S.primes, (ρ (frob w) - 1).det ≠ 0) →
      IsVersal A T ρ {g | ∃ v ∈ S.primes, g ∈ Dec v} := VersalityProof.versal hρ pl hF hS h0

theorem isVersal_extend (hρ : ρ.IsRep A S.set) (B : Type) [CommRing B] [IsCNL B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra B k] [IsScalarTower A B k] {Z} : IsVersal B S ρ Z ↔ IsVersal A S ρ Z := by
  have hσ : sigma F k ∈ S.homs k := ArtinAllFieldsProofs.YVersal2.sigma_mem
  have hθ := ArtinAllFieldsProofs.YVersal2.isRep_thick hρ hσ
  rw [IsVersal, IsVersal, ArtinAllFieldsProofs.YVersal2.selmerCorank_extend hρ B, ArtinAllFieldsProofs.YVersal2.selmerCorank_extend hθ B]
  refine exists_congr fun m => exists_congr fun m' => exists_congr fun V =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hV => and_congr_right fun _ =>
      and_congr_right fun _ => forall₂_congr fun ξ hξ => ?_
  rw [ArtinAllFieldsProofs.YVersal2.selmerCorank_extend (ArtinAllFieldsProofs.YVersal2.isRep_thick hρ (hV hξ)) B,
    ArtinAllFieldsProofs.YVersal2.selmerCorank_extend (ArtinAllFieldsProofs.YVersal2.isRep_thick hθ (hV hξ)) B]

end ArtinAllFields.Gal
