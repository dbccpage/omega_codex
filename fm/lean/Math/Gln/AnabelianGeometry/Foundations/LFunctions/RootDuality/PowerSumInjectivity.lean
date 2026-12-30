import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem powerSum_eq_sum_count_of_toFinset_subset {F : Type} [Field F] (A : Multiset F) (S : Finset F) (hS : A.toFinset ⊆ S)
    (m : ℕ) : ps A m = ∑ c ∈ S, (A.count c : F) * c ^ m := by
  rw [ps, Finset.sum_multiset_map_count]
  rw [Finset.sum_subset hS]
  · exact Finset.sum_congr rfl fun c _ => by rw [nsmul_eq_mul]
  · intro c _ hc
    rw [Multiset.mem_toFinset] at hc
    simp [Multiset.count_eq_zero.mpr hc]

theorem multiset_eq_of_forall_powerSum_eq {F : Type} [Field F] [CharZero F] (A B : Multiset F) (hA : ∀ a ∈ A, a ≠ 0)
    (hB : ∀ b ∈ B, b ≠ 0) (h : ∀ m : ℕ, 1 ≤ m → ps A m = ps B m) : A = B := by
  set S := (A + B).toFinset with hSdef
  have hAS : A.toFinset ⊆ S := fun c hc => by
    rw [Multiset.mem_toFinset] at hc ⊢; exact Multiset.mem_add.mpr (Or.inl hc)
  have hBS : B.toFinset ⊆ S := fun c hc => by
    rw [Multiset.mem_toFinset] at hc ⊢; exact Multiset.mem_add.mpr (Or.inr hc)
  let d : S → F := fun c => ((A.count (c : F) : F) - B.count (c : F)) * c
  have hli := (linearIndependent_monoidHom (Multiplicative ℕ) F).comp
    (fun c : S => powersHom F (c : F))
    (fun a b hab => Subtype.ext ((powersHom F).injective hab))
  have h0 : ∑ c : S, d c • (fun c : S => ((powersHom F (c : F) : Multiplicative ℕ →* F) :
      Multiplicative ℕ → F)) c = 0 := by
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, powersHom_apply, Pi.zero_apply, d]
    have e := h (n.toAdd + 1) (by omega)
    rw [powerSum_eq_sum_count_of_toFinset_subset A S hAS, powerSum_eq_sum_count_of_toFinset_subset B S hBS] at e
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
    rw [← Finset.sum_coe_sort S] at e
    rw [← e]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hz := Fintype.linearIndependent_iff.mp hli d h0
  ext c
  by_cases hc : c ∈ S
  · have := hz ⟨c, hc⟩
    simp only [d, mul_eq_zero, sub_eq_zero] at this
    rcases this with h1 | h1
    · exact_mod_cast h1
    · have : c ∈ A ∨ c ∈ B := by
        rw [hSdef, Multiset.mem_toFinset, Multiset.mem_add] at hc; exact hc
      rcases this with h2 | h2
      · exact absurd h1 (hA c h2)
      · exact absurd h1 (hB c h2)
  · have hA' : c ∉ A := fun h' => hc (hAS (Multiset.mem_toFinset.mpr h'))
    have hB' : c ∉ B := fun h' => hc (hBS (Multiset.mem_toFinset.mpr h'))
    rw [Multiset.count_eq_zero.mpr hA', Multiset.count_eq_zero.mpr hB']

end FunctionFieldLFunctionRoots
end G
end PadicSections
