import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.Poles.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem powerSum_eq_sum_count_mul_pow {F : Type} [Field F] (X : Multiset F) (s : Finset F) (hs : X.toFinset ⊆ s) (m : ℕ) :
    ps X m = ∑ c ∈ s, (X.count c : F) * c ^ m := by
  unfold ps
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset hs
  intro c _ hc
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hc
  simp [hc]

theorem multiset_eq_of_powerSum_eq₂ {F : Type} [Field F] [CharZero F] (X Y : Multiset F) (hne : ∀ a ∈ X + Y, a ≠ 0)
    (h : ∀ m : ℕ, 1 ≤ m → ps X m = ps Y m) : X = Y := by
  set s := (X + Y).toFinset with hs
  have hXs : X.toFinset ⊆ s := by
    intro c hc; rw [hs, Multiset.mem_toFinset, Multiset.mem_add]; exact Or.inl (Multiset.mem_toFinset.1 hc)
  have hYs : Y.toFinset ⊆ s := by
    intro c hc; rw [hs, Multiset.mem_toFinset, Multiset.mem_add]; exact Or.inr (Multiset.mem_toFinset.1 hc)
  set e : F → F := fun c => (X.count c : F) - (Y.count c : F) with he
  have hsum : ∀ m : ℕ, 1 ≤ m → ∑ c ∈ s, e c * c ^ m = 0 := by
    intro m hm
    have := h m hm
    rw [powerSum_eq_sum_count_mul_pow X s hXs, powerSum_eq_sum_count_mul_pow Y s hYs] at this
    simp only [he, sub_mul, Finset.sum_sub_distrib]
    rw [this, sub_self]
  set k := s.card
  set v : Fin k → F := fun i => ((s.equivFin.symm i : s) : F) with hv
  have hvinj : Function.Injective v := by
    intro a b hab
    exact s.equivFin.symm.injective (Subtype.ext hab)
  have hv0 : ∀ i, v i ≠ 0 := by
    intro i
    apply hne
    rw [← Multiset.mem_toFinset, ← hs]
    exact (s.equivFin.symm i).2
  set w : Fin k → F := fun i => e (v i) * v i with hw
  have hM : (Matrix.vandermonde v).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact (Matrix.det_vandermonde_ne_zero_iff).2 hvinj
  have hmul : Matrix.mulVec (Matrix.vandermonde v).transpose w = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, hw,
      Pi.zero_apply]
    have := hsum ((j : ℕ) + 1) (by omega)
    rw [← Finset.sum_coe_sort s] at this
    rw [← (s.equivFin.symm).sum_comp] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hv]
    ring
  have hw0 := Matrix.eq_zero_of_mulVec_eq_zero hM hmul
  have hcount : ∀ c ∈ s, X.count c = Y.count c := by
    intro c hc
    set i := s.equivFin ⟨c, hc⟩
    have hvi : v i = c := by simp [hv, i]
    have h1 : w i = 0 := by rw [hw0]; rfl
    simp only [hw, hvi] at h1
    have h2 : e c = 0 := (mul_eq_zero.1 h1).resolve_right (by rw [← hvi]; exact hv0 i)
    simp only [he, sub_eq_zero] at h2
    exact_mod_cast h2
  ext c
  by_cases hc : c ∈ s
  · exact hcount c hc
  · have hX : c ∉ X := fun h' => hc (hXs (Multiset.mem_toFinset.2 h'))
    have hY : c ∉ Y := fun h' => hc (hYs (Multiset.mem_toFinset.2 h'))
    rw [Multiset.count_eq_zero.2 hX, Multiset.count_eq_zero.2 hY]

theorem poleUniq_holds : PoleUniq := by
  intro F _ _ A1 B1 A2 B2 hne hps
  apply multiset_eq_of_powerSum_eq₂
  · intro a ha
    apply hne
    simp only [Multiset.mem_add] at ha ⊢
    tauto
  · intro m hm
    have := hps m hm
    simp only [ps, Multiset.map_add, Multiset.sum_add] at this ⊢
    linear_combination this

end FunctionFieldLFunctionRoots
end G
end PadicSections
