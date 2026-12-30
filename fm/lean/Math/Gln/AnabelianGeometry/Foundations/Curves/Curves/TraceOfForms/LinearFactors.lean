import Mathlib

namespace PadicSections
namespace V

open Polynomial

theorem monicIndexedRoots_factor {k ι : Type} [Field k] [IsAlgClosed k] [DecidableEq ι] (s : Finset ι)
    (c : ι → k) (hc : Set.InjOn c s) (f : k[X]) (hf : f.Monic)
    (hr : ∀ a, f.IsRoot a → ∃ i ∈ s, c i = a) :
    ∃ m : ι → ℕ, f = ∏ i ∈ s, (X - C (c i)) ^ m i := by
  classical
  refine ⟨fun i => f.roots.count (c i), ?_⟩
  have h1 : (f.roots.map fun a => X - C a).prod = f :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf IsAlgClosed.card_roots_eq_natDegree
  rw [Finset.prod_multiset_map_count] at h1
  have hsub : f.roots.toFinset ⊆ s.image c := by
    intro a ha
    rw [Multiset.mem_toFinset, mem_roots hf.ne_zero] at ha
    obtain ⟨i, hi, rfl⟩ := hr a ha
    exact Finset.mem_image_of_mem c hi
  rw [Finset.prod_subset hsub (fun a _ ha => by
    rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at ha
    rw [ha, pow_zero]), Finset.prod_image (fun i hi j hj h => hc hi hj h)] at h1
  exact h1.symm

end V
end PadicSections
