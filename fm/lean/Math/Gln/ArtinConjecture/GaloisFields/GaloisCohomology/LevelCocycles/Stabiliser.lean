import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Obstructions.NewtonMethod

set_option autoImplicit false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ArtinGaloisProofs.StabilizerFiniteIndex

def Stab (F : Fld) {X : Type} (z : G → X) : Subgroup G where
  carrier := {g | g ∈ Gal F ∧ ∀ h ∈ Gal F, z (h * g) = z h}
  one_mem' := ⟨one_mem _, fun h _ => by rw [mul_one]⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, fun h hh => ?_⟩
    rw [← mul_assoc, hb' _ (mul_mem hh ha), ha' h hh]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, fun h hh => ?_⟩
    have := ha' (h * a⁻¹) (mul_mem hh (inv_mem ha))
    rw [inv_mul_cancel_right] at this
    exact this.symm

lemma stab_le (F : Fld) {X : Type} (z : G → X) : Stab F z ≤ Gal F := fun _ h => h.1

lemma stab_of_eq {F : Fld} {X : Type} [AddCommGroup X] {a : G → X → X} {z : G → X}
    (hz : ArtinGalois.Newton.Z1 (Gal F) a z) {g g' : G} (hg : g ∈ Gal F) (hg' : g' ∈ Gal F) (e : z g = z g') :
    g⁻¹ * g' ∈ Stab F z := by
  refine ⟨mul_mem (inv_mem hg) hg', fun h hh => ?_⟩
  have hh' : h * g⁻¹ ∈ Gal F := mul_mem hh (inv_mem hg)
  rw [← mul_assoc, hz _ hh' _ hg', ← e, ← hz _ hh' _ hg, inv_mul_cancel_right]

lemma stab_index {F : Fld} {X : Type} [AddCommGroup X] [Finite X] {a : G → X → X} {z : G → X}
    (hz : ArtinGalois.Newton.Z1 (Gal F) a z) : (Stab F z).relIndex (Gal F) ≤ Nat.card X := by
  rw [Subgroup.relIndex, Subgroup.index]
  refine Nat.card_le_card_of_injective (fun q => z (q.out : G)) fun q₁ q₂ e => ?_
  rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
  refine QuotientGroup.eq.2 ?_
  rw [Subgroup.mem_subgroupOf]
  exact stab_of_eq hz q₁.out.2 q₂.out.2 e

end ArtinGaloisProofs.StabilizerFiniteIndex
