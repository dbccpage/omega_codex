import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
namespace LaurentSeriesCauchyProduct
variable {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr 0 S K)
theorem coinj {x y : K} (h : L.co x = L.co y) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 (fun j i => by simp [map_sub, h])
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
theorem co_of (f : LaurentCoefficientFamily 0 S) (hb : ∃ B : ℝ, ∀ j i, ‖f j i‖ ≤ B) (ht : ∀ j, Tendsto (f j) atBot (𝓝 0)) :
    L.co (L.of f) = f := by
  unfold Lr.of
  exact epsilon_spec ((L.rg f).2 ⟨hb, ht⟩)
def ps (f : ℕ → S) : LaurentCoefficientFamily 0 S := fun _ n => if 0 ≤ n then f n.toNat else 0
theorem ps_tend (f : ℕ → S) (j : Fin 1) : Tendsto (ps f j) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot 0] with n hn
  simp [ps, not_le.2 hn]
theorem ps_co (f : ℕ → S) (hf : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B) : L.co (L.of (ps f)) = ps f := by
  obtain ⟨B, hB⟩ := hf
  refine co_of L _ ⟨max B 0, fun j i => ?_⟩ (ps_tend f)
  unfold ps
  split_ifs
  · exact (hB _).trans (le_max_left _ _)
  · simp
def cv (f g : ℕ → S) : ℕ → S := fun m => ∑ i ∈ Finset.range (m + 1), f i * g (m - i)
theorem conv_ps (f g : ℕ → S) (n : ℤ) :
    HasSum (fun i : ℤ => ps f 0 i * ps g 0 (n - i)) (ps (cv f g) 0 n) := by
  rcases lt_or_ge n 0 with hn | hn
  · have h0 : ∀ i : ℤ, ps f 0 i * ps g 0 (n - i) = 0 := by
      intro i
      unfold ps
      by_cases hi : 0 ≤ i
      · have : ¬ (0 ≤ n - i) := by omega
        rw [if_neg this, mul_zero]
      · simp [hi]
    have : ps (cv f g) 0 n = 0 := by simp [ps, not_le.2 hn]
    rw [this]
    simp only [h0]
    exact (hasSum_zero : HasSum (fun _ : ℤ => (0 : S)) 0)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (s := (Finset.range (m + 1)).image (fun i : ℕ => (i : ℤ)))
      (f := fun i : ℤ => ps f 0 i * ps g 0 ((m : ℤ) - i)) (by
        intro i hi
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hi
        unfold ps
        by_cases h1 : 0 ≤ i
        · have h2 : ¬ (0 ≤ (m : ℤ) - i) := by
            intro h2
            exact hi i.toNat (by omega) (by omega)
          rw [if_neg h2, mul_zero]
        · simp [h1])
    convert hs using 1
    rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)]
    simp only [ps, cv, Nat.cast_nonneg, if_true, Int.toNat_natCast]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ m := by simp at hi; omega
    have h3 : (0 : ℤ) ≤ (m : ℤ) - i := by omega
    rw [if_pos h3]
    congr 2
    omega
theorem mul_ps (f g : ℕ → S) (hf : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B) (hg : ∃ B : ℝ, ∀ n, ‖g n‖ ≤ B) :
    L.co (L.of (ps f) * L.of (ps g)) = ps (cv f g) := by
  funext j n
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  have h := L.mu (L.of (ps f)) (L.of (ps g)) 0 n
  rw [ps_co L f hf, ps_co L g hg] at h
  exact h.unique (conv_ps f g n)
end LaurentSeriesCauchyProduct
end PadicSections.G.LocalCurveModels
