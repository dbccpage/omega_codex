import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.InertiaClosed

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

def geometricFixingSubgroup (p : ℕ) (E : IntermediateField K (Cl K)) : Subgroup (GK K) :=
  fixingSubgroup (GK K) ((E : Set (Cl K)) ∪ kSet (K := K) p)

theorem mem_geometricFixingSubgroup_iff (p : ℕ) (E : IntermediateField K (Cl K)) (g : GK K) :
    g ∈ geometricFixingSubgroup p E ↔ g ∈ barPart (K := K) p E.fixingSubgroup := by
  unfold geometricFixingSubgroup barPart
  rw [mem_fixingSubgroup_iff, Set.mem_setOf_eq, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · exact h2 x hx

theorem geometricFixingSubgroup_closed (p : ℕ) (E : IntermediateField K (Cl K)) :
    IsClosed ((geometricFixingSubgroup p E : Subgroup (GK K)) : Set (GK K)) := by
  have := isClosed_setOf_forall_galois_apply (K := K) (fun a b => a ∈ (E : Set (Cl K)) ∪ kSet (K := K) p → b = a)
  convert this using 1
  ext g
  simp only [SetLike.mem_coe, Set.mem_setOf_eq]
  unfold geometricFixingSubgroup
  rw [mem_fixingSubgroup_iff]
  rfl

theorem geometricFixingSubgroup_closure (p : ℕ) (E : IntermediateField K (Cl K)) {y z : GK K}
    (hy : y ∈ barPart (K := K) p E.fixingSubgroup)
    (hz : z ∈ closure (Subgroup.zpowers y : Set (GK K))) : z ∈ barPart (K := K) p E.fixingSubgroup :=
  (mem_geometricFixingSubgroup_iff p E z).1 (closure_zpowers_subset_of_isClosed _ (geometricFixingSubgroup_closed p E)
    ((mem_geometricFixingSubgroup_iff p E y).2 hy) hz)

theorem pow_factorial_finrank_mem_fixingSubgroup (E : IntermediateField K (Cl K)) [FiniteDimensional K E] [IsGalois K E]
    (g : GK K) : g ^ (Module.finrank K E).factorial ∈ E.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hcard : Nat.card (E ≃ₐ[K] E) = Module.finrank K E := IsGalois.card_aut_eq_finrank K E
  have h1 : (AlgEquiv.restrictNormalHom E g) ^ (Module.finrank K E).factorial = 1 := by
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Module.finrank_pos (R := K) (M := E))
      (le_refl (Module.finrank K E))
    rw [hc, pow_mul, ← hcard, pow_card_eq_one', one_pow]
  have h2 : AlgEquiv.restrictNormalHom E (g ^ (Module.finrank K E).factorial) = 1 := by
    rw [map_pow, h1]
  have h3 := AlgEquiv.restrictNormal_commutes (g ^ (Module.finrank K E).factorial) E ⟨x, hx⟩
  have h4 : (AlgEquiv.restrictNormal (g ^ (Module.finrank K E).factorial) E) ⟨x, hx⟩ = ⟨x, hx⟩ := by
    have : AlgEquiv.restrictNormal (g ^ (Module.finrank K E).factorial) E = 1 := h2
    rw [this]; rfl
  rw [h4] at h3
  exact h3.symm

end G
end PadicSections

end
