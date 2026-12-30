import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.SparseExponentFamilies.Defs

namespace PadicSections
namespace G
namespace MaximalIndependentRelation

open LevelCasts SparseExponentFamily

def IndependentModSparse (q : ℕ) {r : ℕ} (e : Fin r → Fin 3 → (n : ℕ) → ZMod (q ^ n - 1)) (T : Finset (Fin r)) :
    Prop :=
  ∀ kk : Fin r → ℤ, (∀ i, i ∉ T → kk i = 0) → kk ≠ 0 → ∀ N₁ : ℕ, 1 ≤ N₁ →
    (fun w n => (N₁ : ZMod (q ^ n - 1)) * ∑ i, (kk i : ZMod (q ^ n - 1)) * e i w n) ∉ SparseExponentFamilies q (Fin 3)

theorem independentModSparse_empty (q : ℕ) {r : ℕ} (e : Fin r → Fin 3 → (n : ℕ) → ZMod (q ^ n - 1)) :
    IndependentModSparse q e ∅ := by
  intro kk hk hne
  exact absurd (funext fun i => hk i (Finset.notMem_empty i)) hne

theorem max_rel (q : ℕ) {r : ℕ} (e : Fin r → Fin 3 → (n : ℕ) → ZMod (q ^ n - 1)) :
    ∃ T : Finset (Fin r), IndependentModSparse q e T ∧ ∀ i0, ∃ K : ℤ, K ≠ 0 ∧ ∃ b : Fin r → ℤ,
      (∀ i, i ∉ T → b i = 0) ∧
      (fun w n => (K : ZMod (q ^ n - 1)) * e i0 w n +
        ∑ i, (b i : ZMod (q ^ n - 1)) * e i w n) ∈ SparseExponentFamilies q (Fin 3) := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin r))).filter (IndependentModSparse q e)
  have h0 : (∅ : Finset (Fin r)) ∈ S := by simp [S, independentModSparse_empty]
  obtain ⟨T, hTS, hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅, h0⟩
  have hT : IndependentModSparse q e T := (Finset.mem_filter.mp hTS).2
  refine ⟨T, hT, fun i0 => ?_⟩
  by_cases hi : i0 ∈ T
  · refine ⟨1, one_ne_zero, fun i => if i = i0 then -1 else 0, fun i hiT => ?_, ?_⟩
    · have : i ≠ i0 := fun h => hiT (h ▸ hi)
      simp [this]
    · refine congr_mem (f := 0) (fun n _ w => ?_) (SparseExponentFamilies q (Fin 3)).zero_mem
      simp [ite_mul, Finset.sum_ite_eq']
  · have hnot : ¬ IndependentModSparse q e (insert i0 T) := by
      intro hI
      have hmem : insert i0 T ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩
      have := hmax _ hmem
      rw [Finset.card_insert_of_notMem hi] at this
      omega
    unfold IndependentModSparse at hnot
    push Not at hnot
    obtain ⟨kk, hks, hkne, N₁, hN₁, hmem⟩ := hnot
    have hk0 : kk i0 ≠ 0 := by
      intro h0
      refine hT kk (fun i hiT => ?_) hkne N₁ hN₁ hmem
      by_cases h : i = i0
      · rw [h, h0]
      · exact hks i (by simp [h, hiT])
    refine ⟨N₁ * kk i0, mul_ne_zero (by exact_mod_cast (by omega : N₁ ≠ 0)) hk0,
      fun i => if i = i0 then 0 else N₁ * kk i, fun i hiT => ?_, ?_⟩
    · by_cases h : i = i0
      · simp [h]
      · simp [h, hks i (by simp [h, hiT])]
    · refine congr_mem (fun n _ w => ?_) hmem
      have hterm : ∀ i, (N₁ : ZMod (q ^ n - 1)) * ((kk i : ZMod (q ^ n - 1)) * e i w n) =
          ((if i = i0 then 0 else N₁ * kk i : ℤ) : ZMod (q ^ n - 1)) * e i w n +
          if i = i0 then ((N₁ * kk i0 : ℤ) : ZMod (q ^ n - 1)) * e i0 w n else 0 := by
        intro i
        by_cases h : i = i0
        · subst h; simp; ring
        · simp [h]; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      ring

end MaximalIndependentRelation
end G
end PadicSections
