import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Norm

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem taylor_coeff_eq_sum_choose (f : ℂ_[p][X]) (r : ℂ_[p]) (k : ℕ) :
    (taylor r f).coeff k = ∑ n ∈ Finset.range (f.natDegree + 1),
      (((n + k).choose k : ℕ) : ℂ_[p]) * f.coeff (n + k) * r ^ n := by
  rw [taylor_coeff, eval_eq_sum_range' (n := f.natDegree + 1)
    (lt_of_le_of_lt (natDegree_hasseDeriv_le f k) (by omega))]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [hasseDeriv_coeff]

theorem taylor_bound (f : ℂ_[p][X]) {r : ℂ_[p]} (hr : ‖r‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i, ‖f.coeff i‖ ≤ B) (k : ℕ) : ‖(taylor r f).coeff k‖ ≤ B := by
  rw [taylor_coeff_eq_sum_choose]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB (fun n _ => ?_)
  rw [norm_mul, norm_mul, norm_pow]
  calc ‖(((n + k).choose k : ℕ) : ℂ_[p])‖ * ‖f.coeff (n + k)‖ * ‖r‖ ^ n ≤ 1 * B * 1 := by
        gcongr
        · exact IsUltrametricDist.norm_natCast_le_one _ _
        · exact hf _
        · exact pow_le_one₀ (norm_nonneg _) hr
    _ = B := by ring

theorem taylor_coeff_mem_subfield (S : Subfield ℂ_[p]) (f : ℂ_[p][X]) {r : ℂ_[p]} (hr : r ∈ S)
    (hf : ∀ i, f.coeff i ∈ S) (k : ℕ) : (taylor r f).coeff k ∈ S := by
  rw [taylor_coeff_eq_sum_choose]
  exact S.sum_mem (fun n _ => S.mul_mem (S.mul_mem (natCast_mem S _) (hf _)) (S.pow_mem hr _))

theorem exists_norm_eval_eq_norm_coeff_mul_pow (F : Set ℂ_[p]) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (N : ℕ)
    (hF : ∀ x ∈ F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = s ^ ((N : ℤ) * k)) (w : ℂ_[p]) (hw : ‖w‖ = s)
    (g : ℂ_[p][X]) (hg : ∀ i, g.coeff i ∈ F) (hdeg : g.natDegree < N) :
    (∀ k, ‖g.coeff k‖ * s ^ k ≤ ‖g.eval w‖) ∧
      (g.eval w ≠ 0 → ∃ k < N, g.coeff k ≠ 0 ∧ ‖g.eval w‖ = ‖g.coeff k‖ * s ^ k) := by
  classical
  set t : ℕ → ℂ_[p] := fun k => g.coeff k * w ^ k with ht
  have htn : ∀ k, ‖t k‖ = ‖g.coeff k‖ * s ^ k := fun k => by
    simp only [ht, norm_mul, norm_pow, hw]
  set T := (Finset.range N).filter (fun k => g.coeff k ≠ 0) with hT
  have heval : g.eval w = ∑ k ∈ T, t k := by
    rw [eval_eq_sum_range' hdeg, hT, Finset.sum_filter_of_ne]
    intro k _ hk h0
    exact hk (by simp only [ht, h0, zero_mul])
  have hzero : ∀ k, k ∉ T → g.coeff k = 0 := by
    intro k hk
    by_contra h0
    apply hk
    rw [hT, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, h0⟩
    by_contra hkN
    exact h0 (coeff_eq_zero_of_natDegree_lt (by omega))
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · have h0 : g.eval w = 0 := by rw [heval, hTe, Finset.sum_empty]
    refine ⟨fun k => ?_, fun h => absurd h0 h⟩
    rw [hzero k (by simp [hTe]), h0]; simp
  have hexp : ∀ k ∈ T, ∃ a : ℤ, ‖t k‖ = s ^ ((N : ℤ) * a + k) := by
    intro k hk
    obtain ⟨a, ha⟩ := hF _ (hg k) (Finset.mem_filter.1 hk).2
    refine ⟨a, ?_⟩
    rw [htn, ha, zpow_add₀ hs0.ne', zpow_natCast]
  have hpw : Set.Pairwise (T : Set ℕ) (fun i j => ‖t i‖ ≠ ‖t j‖) := by
    intro i hi j hj hij heq
    obtain ⟨a, ha⟩ := hexp i hi
    obtain ⟨b, hb⟩ := hexp j hj
    rw [ha, hb] at heq
    have he := zpow_right_injective₀ hs0 hs1.ne heq
    have hiN := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hjN := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    have h1 : ((N : ℤ) * a + i) % N = i := by
      rw [Int.add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : ((N : ℤ) * b + j) % N = j := by
      rw [Int.add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have : (i : ℤ) = j := by rw [← h1, ← h2]; exact congrArg (· % (N : ℤ)) he
    exact hij (by exact_mod_cast this)
  have hsup := IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne hTne hpw
  refine ⟨fun k => ?_, fun _ => ?_⟩
  · by_cases hk : k ∈ T
    · rw [← htn, heval, hsup]; exact Finset.le_sup' (fun i => ‖t i‖) hk
    · rw [hzero k hk, norm_zero, zero_mul]; exact norm_nonneg _
  · obtain ⟨k, hk, hke⟩ := Finset.exists_mem_eq_sup' hTne (fun i => ‖t i‖)
    refine ⟨k, Finset.mem_range.1 (Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2, ?_⟩
    rw [← htn, heval, hsup, hke]

end AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂
