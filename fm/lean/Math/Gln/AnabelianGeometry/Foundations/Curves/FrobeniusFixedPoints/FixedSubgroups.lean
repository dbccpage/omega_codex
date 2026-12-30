import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels

theorem exists_index_smul_mem {G : Type} [AddCommGroup G] (Am Aj : AddSubgroup G) (hle : Am ≤ Aj) :
    ∃ R : ℕ, Nat.card Am * R = Nat.card Aj ∧ ∀ x ∈ Aj, R • x ∈ Am := by
  set H := Am.addSubgroupOf Aj
  refine ⟨H.index, ?_, fun x hx => ?_⟩
  · rw [← AddSubgroup.card_mul_index H, Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv]
  · have h := AddSubgroup.nsmul_index_mem H (⟨x, hx⟩ : Aj)
    rw [AddSubgroup.mem_addSubgroupOf] at h
    simpa using h

def IterateFixedSubgroup {G : Type} [AddCommGroup G] (S : AddSubgroup G) (σ : G →+ G) (j : ℕ) : AddSubgroup G where
  carrier := {x | x ∈ S ∧ (⇑σ)^[j] x = x}
  zero_mem' := ⟨S.zero_mem, iterate_map_zero σ j⟩
  add_mem' := fun {a b} ha hb => ⟨S.add_mem ha.1 hb.1, by rw [iterate_map_add, ha.2, hb.2]⟩
  neg_mem' := fun {a} ha => ⟨S.neg_mem ha.1, by rw [iterate_map_neg, ha.2]⟩

theorem iterateFixedSubgroup_le_mul {G : Type} [AddCommGroup G] (S : AddSubgroup G) (σ : G →+ G) (m k : ℕ) :
    IterateFixedSubgroup S σ m ≤ IterateFixedSubgroup S σ (m * k) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have h : Function.IsPeriodicPt (⇑σ) m x := hx.2
  exact (h.mul_const k)

end PadicSections.G.LocalCurveModels
