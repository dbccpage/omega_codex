import Mathlib

open Filter Topology

namespace PadicSections
namespace G
namespace PowerSumRecurrence

theorem power_sum_tendsto_zero (t : Multiset ℂ) (ht : ∀ c ∈ t, ‖c‖ < 1) :
    Tendsto (fun m : ℕ => (t.map fun c => c ^ m).sum) atTop (𝓝 0) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : ‖a‖ < 1 := ht a (Multiset.mem_cons_self a t)
    have ih' := ih (fun c hc => ht c (Multiset.mem_cons_of_mem hc))
    have h1 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).add ih'
    simpa using h1

theorem exists_pow_near_one_simultaneous (t : Multiset ℂ) (ht : ∀ u ∈ t, ‖u‖ = 1) (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ d : ℕ, M ≤ d ∧ ∀ u ∈ t, ‖u ^ d - 1‖ < ε := by
  classical
  let T := t.toFinset
  let x : ℕ → (T → ℂ) := fun m y => (y : ℂ) ^ m
  have hK : IsCompact (Set.pi Set.univ (fun _ : T => Metric.closedBall (0 : ℂ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_closedBall 0 1)
  have hx : ∀ n, x n ∈ Set.pi Set.univ (fun _ : T => Metric.closedBall (0 : ℂ) 1) := by
    intro n y _
    have hy : ‖(y : ℂ)‖ = 1 := ht y (Multiset.mem_toFinset.mp y.2)
    simp [x, norm_pow, hy]
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (ε / 2) (by linarith)
  have hNN : N ≤ φ N := hφ.id_le N
  let k := φ N + M
  have hk1 : N ≤ k := by omega
  have hk2 : k ≤ φ k := hφ.id_le k
  refine ⟨φ k - φ N, by omega, ?_⟩
  intro u hu
  have huT : u ∈ T := Multiset.mem_toFinset.mpr hu
  have hu1 : ‖u‖ = 1 := ht u hu
  have e1 := hN k hk1
  have e2 := hN N le_rfl
  have d1 : dist (x (φ k) ⟨u, huT⟩) (a ⟨u, huT⟩) < ε / 2 :=
    lt_of_le_of_lt (dist_le_pi_dist _ _ _) e1
  have d2 : dist (x (φ N) ⟨u, huT⟩) (a ⟨u, huT⟩) < ε / 2 :=
    lt_of_le_of_lt (dist_le_pi_dist _ _ _) e2
  have d3 : dist (u ^ φ k) (u ^ φ N) < ε := by
    have := dist_triangle_right (x (φ k) ⟨u, huT⟩) (x (φ N) ⟨u, huT⟩) (a ⟨u, huT⟩)
    simp only [x] at this d1 d2
    linarith
  have hsplit : u ^ φ k = u ^ φ N * u ^ (φ k - φ N) := by
    rw [← pow_add]; congr 1; omega
  rw [dist_eq_norm, hsplit] at d3
  have : u ^ φ N * u ^ (φ k - φ N) - u ^ φ N = u ^ φ N * (u ^ (φ k - φ N) - 1) := by ring
  rw [this, norm_mul, norm_pow, hu1, one_pow, one_mul] at d3
  exact d3

end PowerSumRecurrence
end G
end PadicSections
