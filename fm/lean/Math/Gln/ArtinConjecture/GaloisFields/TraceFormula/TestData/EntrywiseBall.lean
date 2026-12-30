import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalAveraging
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.TestFunctionNeighbourhoods

section gen
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def EntrywiseBallAtOne (r : ℕ) (ε : ℝ) : Set (Matrix (Fin r) (Fin r) K) :=
  {p | ∀ i j, ‖p i j - (1 : Matrix (Fin r) (Fin r) K) i j‖ ≤ ε}

theorem one_entry_le {r : ℕ} (i j : Fin r) : ‖(1 : Matrix (Fin r) (Fin r) K) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem norm_entry_le_one_of_mem_entrywiseBallAtOne {r : ℕ} {ε : ℝ} (hε : ε ≤ 1) {p : Matrix (Fin r) (Fin r) K} (hp : p ∈ EntrywiseBallAtOne r ε) (i j : Fin r) :
    ‖p i j‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (p i j - (1 : Matrix (Fin r) (Fin r) K) i j)
    ((1 : Matrix (Fin r) (Fin r) K) i j)
  rw [sub_add_cancel] at this
  exact this.trans (max_le ((hp i j).trans hε) (one_entry_le i j))

theorem mul_mem_entrywiseBallAtOne {r : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1) {p q : Matrix (Fin r) (Fin r) K} (hp : p ∈ EntrywiseBallAtOne r ε)
    (hq : q ∈ EntrywiseBallAtOne r ε) : p * q ∈ EntrywiseBallAtOne r ε := by
  intro i j
  have e : (p * q) i j - (1 : Matrix (Fin r) (Fin r) K) i j =
      (p - 1) i j + (q - 1) i j + ((p - 1) * (q - 1)) i j := by
    have : p * q - 1 = (p - 1) + (q - 1) + (p - 1) * (q - 1) := by noncomm_ring
    rw [← Matrix.sub_apply, this]; rfl
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · rw [Matrix.sub_apply]; exact hp i j
  · rw [Matrix.sub_apply]; exact hq i j
  · rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0 fun k _ => ?_
    rw [norm_mul, Matrix.sub_apply, Matrix.sub_apply]
    calc ‖p i k - (1 : Matrix (Fin r) (Fin r) K) i k‖ * ‖q k j - (1 : Matrix (Fin r) (Fin r) K) k j‖ ≤ ε * 1 :=
          mul_le_mul (hp i k) ((hq k j).trans hε) (norm_nonneg _) hε0
      _ = ε := mul_one ε

theorem prod_sub_prod_le {ι : Type} (s : Finset ι) (x y : ι → K) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (hy : ∀ i ∈ s, ‖y i‖ ≤ 1) (hxy : ∀ i ∈ s, ‖x i - y i‖ ≤ ε) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hε0]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        (x a - y a) * ∏ i ∈ s, x i + y a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) := by ring
    rw [e]
    have hpx : ‖∏ i ∈ s, x i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)) (fun i hi => hy i (Finset.mem_insert_of_mem hi))
      (fun i hi => hxy i (Finset.mem_insert_of_mem hi))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x a - y a‖ * ‖∏ i ∈ s, x i‖ ≤ ε * 1 :=
            mul_le_mul (hxy a (Finset.mem_insert_self a s)) hpx (norm_nonneg _) hε0
        _ = ε := mul_one ε
    · rw [norm_mul]
      calc ‖y a‖ * ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ 1 * ε :=
            mul_le_mul (hy a (Finset.mem_insert_self a s)) ih' (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε

theorem norm_sign_smul {r : ℕ} (σ : Equiv.Perm (Fin r)) (z : K) : ‖Equiv.Perm.sign σ • z‖ = ‖z‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, norm_neg]

theorem det_sub_one_le {r : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1) {p : Matrix (Fin r) (Fin r) K}
    (hp : p ∈ EntrywiseBallAtOne r ε) : ‖p.det - 1‖ ≤ ε := by
  have h1 : (1 : K) = (1 : Matrix (Fin r) (Fin r) K).det := Matrix.det_one.symm
  rw [h1, Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0 fun σ _ => ?_
  rw [← smul_sub, norm_sign_smul]
  exact prod_sub_prod_le _ _ _ hε0 (fun i _ => norm_entry_le_one_of_mem_entrywiseBallAtOne hε hp _ _) (fun i _ => one_entry_le _ _)
    (fun i _ => hp _ _)

theorem norm_det_eq_one_of_mem_Vb {r : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1) {p : Matrix (Fin r) (Fin r) K}
    (hp : p ∈ EntrywiseBallAtOne r ε) : ‖p.det‖ = 1 := by
  have hd := det_sub_one_le hε0 hε.le hp
  have e : p.det = 1 + (p.det - 1) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; linarith), norm_one]
  exact max_eq_left (by linarith)

theorem det_le_one {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [norm_sign_smul, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hM _ _

theorem norm_inv_apply_le_one_of_mem_Vb {r : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1) {p : Matrix (Fin r) (Fin r) K}
    (hp : p ∈ EntrywiseBallAtOne r ε) (i j : Fin r) : ‖p⁻¹ i j‖ ≤ 1 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, norm_det_eq_one_of_mem_Vb hε0 hε hp,
    inv_one, one_mul, Matrix.adjugate_apply]
  refine det_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact norm_entry_le_one_of_mem_entrywiseBallAtOne hε.le hp _ _

theorem isUnit_det_of_mem_Vb {r : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1) {p : Matrix (Fin r) (Fin r) K}
    (hp : p ∈ EntrywiseBallAtOne r ε) : IsUnit p.det := by
  rw [isUnit_iff_ne_zero]; intro h; have := norm_det_eq_one_of_mem_Vb hε0 hε hp; rw [h, norm_zero] at this; exact zero_ne_one this

theorem entrywiseBallAtOne_mem_nhds {r : ℕ} {ε : ℝ} (hε : 0 < ε) : EntrywiseBallAtOne (K := K) r ε ∈ 𝓝 1 := by
  show ∀ᶠ p in 𝓝 (1 : Matrix (Fin r) (Fin r) K), ∀ i j, ‖p i j - (1 : Matrix (Fin r) (Fin r) K) i j‖ ≤ ε
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  have hc : Continuous fun p : Matrix (Fin r) (Fin r) K => p i j := (continuous_apply j).comp (continuous_apply i)
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds ((1 : Matrix (Fin r) (Fin r) K) i j) hε)]
    with p hp
  simpa [Metric.mem_closedBall, dist_eq_norm] using hp

theorem isCompact_entrywiseBallAtOne [ProperSpace K] {r : ℕ} (ε : ℝ) : IsCompact (EntrywiseBallAtOne (K := K) r ε) := by
  have e : EntrywiseBallAtOne (K := K) r ε = Set.pi Set.univ fun i => Set.pi Set.univ fun j =>
      Metric.closedBall ((1 : Matrix (Fin r) (Fin r) K) i j) ε := by
    ext p
    show (∀ i j, ‖p i j - (1 : Matrix (Fin r) (Fin r) K) i j‖ ≤ ε) ↔
      ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, p i j ∈ Metric.closedBall ((1 : Matrix (Fin r) (Fin r) K) i j) ε
    simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_univ, true_implies]
  rw [e]
  exact isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall _ _

theorem exists_entrywiseBallAtOne_subset {r : ℕ} {U : Set (Matrix (Fin r) (Fin r) K)} (hU : U ∈ 𝓝 1) :
    ∃ ε > 0, EntrywiseBallAtOne (K := K) r ε ⊆ U := by
  let _ : NormedAddCommGroup (Matrix (Fin r) (Fin r) K) := Matrix.normedAddCommGroup
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨δ / 2, by linarith, fun p hp => hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, Matrix.norm_lt_iff hδ]
  intro i j
  rw [Matrix.sub_apply]
  exact lt_of_le_of_lt (hp i j) (by linarith)

end gen
end ArtinGaloisProofs.TestFunctionNeighbourhoods
