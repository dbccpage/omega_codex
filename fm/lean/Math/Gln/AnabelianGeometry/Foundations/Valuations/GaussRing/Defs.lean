import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.MemOrInv

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingResidueMap

open Polynomial

variable {F : Type} [Field F] (u : ValuationSubring F)

def GaussValuationRing : ValuationSubring (RatFunc F) where
  carrier := {x | ∃ f g, Rep u x f g}
  mul_mem' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, rep_mul u h h'⟩
  one_mem' := ⟨1, 1, by simpa using rep_of u 1⟩
  add_mem' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, rep_add u h h'⟩
  zero_mem' := ⟨0, 1, rep_zero u⟩
  neg_mem' := fun ⟨_, _, h⟩ => ⟨_, _, rep_neg u h⟩
  mem_or_inv_mem' := mem_or_inv u

theorem mem_gaussValuationRing_iff_exists_rep {x : RatFunc F} : x ∈ GaussValuationRing u ↔ ∃ f g, Rep u x f g := Iff.rfl

theorem not_unit_of_inv {c : F} (hc : c ∈ u) (hinv : c⁻¹ ∉ u) : ¬ IsUnit (⟨c, hc⟩ : u) := by
  rintro ⟨v, hv⟩
  apply hinv
  have h0 : (c : F) * (((v⁻¹ : uˣ) : u) : F) = 1 := by
    have := congrArg (fun z : u => (z : F)) v.mul_inv
    rw [hv] at this; exact this
  rw [← eq_inv_of_mul_eq_one_right h0]; exact ((v⁻¹ : uˣ) : u).2

theorem gauss (f : Polynomial F) :
    algebraMap (Polynomial F) (RatFunc F) f ∈ GaussValuationRing u ↔ ∀ m, f.coeff m ∈ u := by
  constructor
  · rintro ⟨f1, g, hg, hrep⟩
    by_contra hne
    push Not at hne
    obtain ⟨m, hm⟩ := hne
    have hf : f ≠ 0 := by rintro rfl; exact hm (by simp)
    obtain ⟨c, hc, f0, hf0, hmap⟩ := lift_norm u f hf
    have hinv : c⁻¹ ∉ u := by
      intro hci
      apply hm
      have := congrArg (fun p => Polynomial.coeff p m) hmap
      simp only [coeff_map, coeff_C_mul] at this
      have e : f.coeff m = c⁻¹ * (f0.coeff m : F) := by
        rw [show ((f0.coeff m : u) : F) = u.subtype (f0.coeff m) from rfl, this]; field_simp
      rw [e]; exact mul_mem hci (f0.coeff m).2
    have hcu : c ∈ u := (u.mem_or_inv_mem c).resolve_right hinv
    have hres : IsLocalRing.residue u ⟨c, hcu⟩ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff]; exact not_unit_of_inv u hcu hinv
    have heq : C (⟨c, hcu⟩ : u) * f1 = f0 * g := by
      apply gaussRing_iA_injective u
      rw [map_mul, map_mul, iA_C_eq_algebraMap, ← hrep, iA_eq_mul_of_map_eq_C_mul u hmap]; ring
    have := congrArg (phi u) heq
    rw [map_mul, map_mul] at this
    simp only [phi, coe_mapRingHom, map_C, hres, map_zero, zero_mul] at this
    exact mul_ne_zero hf0 hg this.symm
  · intro h
    have hl : f ∈ Polynomial.lifts u.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro i; exact ⟨⟨_, h i⟩, rfl⟩
    obtain ⟨f', hf'⟩ := hl
    rw [Polynomial.coe_mapRingHom] at hf'
    refine ⟨f', 1, ?_⟩
    have := rep_of u f'
    rwa [iA_eq_algebraMap_map_subtype, hf'] at this

end GaussRingResidueMap
end G
end PadicSections
