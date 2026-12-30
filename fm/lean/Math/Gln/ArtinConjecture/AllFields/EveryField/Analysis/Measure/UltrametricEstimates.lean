import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
namespace ArtinAllFields.EF.An.BoundedFunctionSets
open Filter Topology IsUltrametricDist
variable {L E V K R ι n : Type} [NontriviallyNormedField L] [CompleteSpace L] [NormedAddCommGroup E] [NormedSpace L E] [IsUltrametricDist E]
  [NormedAddCommGroup V] [IsUltrametricDist V] [NormedField K] [CommRing R] [Fintype n] {c r : ℝ}

theorem add_le {a b x : V} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) (e : x = a + b := by abel) : ‖x‖ ≤ r := e ▸ (norm_add_le_max a b).trans (max_le h k)
theorem sub_le {a b x : V} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) (e : x = a - b := by abel) : ‖x‖ ≤ r :=
  add_le h ((norm_neg b).trans_le k) (e.trans (sub_eq_add_neg a b))

theorem tensor {S : Finset ι} (𝔅 : Set (ι → L)) (Φ : ι → E →+ V) (c0 : 0 ≤ c)
    (h : ∀ (e : E) (a : ι → L) (r : ℝ), 0 ≤ r → (∀ g ∈ 𝔅, ‖∑ i ∈ S, a i * g i‖ ≤ r) → ‖∑ i ∈ S, Φ i (a i • e)‖ ≤ ‖e‖ * (c * r))
    (μ : ι → E) (r0 : 0 ≤ r) (le : ∀ g ∈ 𝔅, ‖∑ i ∈ S, g i • μ i‖ ≤ r) : ‖∑ i ∈ S, Φ i (μ i)‖ ≤ c * r := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset E, ∀ i ∈ S, μ i ∈ Submodule.span L (T : Set E) :=
    ⟨S.image μ, fun i hi => Submodule.subset_span (Finset.mem_image_of_mem μ hi)⟩
  induction T using Finset.induction_on generalizing μ r with
  | empty => rw [Finset.sum_eq_zero fun i m => by rw [show μ i = 0 by simpa using hT i m, map_zero], norm_zero]; positivity
  | insert v T _ ih =>
    rw [Finset.coe_insert] at hT
    by_cases hv : v ∈ Submodule.span L (T : Set E)
    · exact ih μ r0 le (Submodule.span_insert_eq_span hv ▸ hT)
    have δ0 := ((Submodule.span L (T : Set E)).closed_of_finiteDimensional.notMem_iff_infDist_pos ⟨0, zero_mem _⟩).1 hv
    choose! a z hz e using fun i m => Submodule.mem_span_insert.1 (hT i m)
    generalize Submodule.span L (T : Set E) = W at *
    have key (g) (m : g ∈ 𝔅) : ‖∑ i ∈ S, a i * g i‖ ≤ r / Metric.infDist v W := by
      by_cases ne : ∑ i ∈ S, a i * g i = 0
      · rw [ne, norm_zero]; positivity
      have := W.neg_mem (W.smul_mem (∑ i ∈ S, a i * g i)⁻¹ (W.sum_mem fun i m => W.smul_mem (g i) (hz i m)))
      grw [le_div_iff₀ δ0, Metric.infDist_le_dist_of_mem this, dist_eq_norm, ← norm_smul, sub_neg_eq_add, smul_add, smul_inv_smul₀ ne,
        Finset.sum_smul, ← Finset.sum_add_distrib]
      exact le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun i m => by rw [e i m]; module)) (le g m)
    refine (le_iff_forall_one_lt_le_mul₀ (by positivity)).2 fun t t1 => ?_
    obtain ⟨w, hw, lt⟩ := (Metric.infDist_lt_iff ⟨0, W.zero_mem⟩).1 (lt_mul_of_one_lt_right δ0 t1)
    have b : ‖v - w‖ * (r / Metric.infDist v W) ≤ r * t := by grw [← dist_eq_norm, lt]; exact le_of_eq (by field_simp)
    rw [mul_assoc]
    refine add_le ((h (v - w) a _ (by positivity) key).trans (by grw [mul_left_comm, b]))
      (ih (fun i => μ i - a i • (v - w)) (by positivity) (fun g m => ?_) fun i m => ?_) (by simp)
    · refine sub_le (b := (∑ i ∈ S, a i * g i) • (v - w)) ((le g m).trans (le_mul_of_one_le_right r0 t1.le))
        (by grw [norm_smul, key g m, mul_comm, b]) ?_
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by module
    · convert W.add_mem (hz i m) (W.smul_mem (a i) hw) using 1
      rw [e i m]; module

theorem det_add [DecidableEq n] (A B : Matrix n n R) (t : R) : t ∣ (A + t • B).det - A.det := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1; ext; simp

theorem dvd_pow {p : ℕ} {u : R} (h : (p : R) ∣ u - 1) (k : ℕ) : p ^ k * (u - 1) ∣ u ^ p ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := mul_dvd_mul (dvd_geom_sum₂_self (n := p) (h.trans (dvd_of_mul_left_dvd ih))) ih
    rwa [geom_sum₂_mul, one_pow, ← pow_mul, ← mul_assoc, ← pow_succ'] at this

theorem exists_radius {Ψ : (n → n → K) → R} (h : IsLocallyConstant Ψ) (k : HasCompactSupport Ψ) :
    ∃ M : ℝ, ∃ ε > 0, ∀ a, Ψ a ≠ 0 → (∀ i j, ‖a i j‖ ≤ M) ∧ ∀ x : n → n → K, (∀ i j, ‖x i j - a i j‖ < ε) → Ψ x = Ψ a := by
  obtain ⟨M, hM⟩ := k.isCompact.isBounded.exists_norm_le
  obtain ⟨ε, e0, he⟩ := lebesgue_number_lemma_of_metric k.isCompact h.isOpen_fiber fun x _ => Set.mem_iUnion.2 ⟨_, rfl⟩
  refine ⟨M, ε, e0, fun a m => ⟨fun i j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm a i)).trans (hM a (subset_tsupport _ m)), fun x hx => ?_⟩⟩
  obtain ⟨y, hy⟩ := he a (subset_tsupport _ m)
  exact (hy ((dist_pi_lt_iff e0).2 fun i => (dist_pi_lt_iff e0).2 fun j => (dist_eq_norm _ _).trans_lt (hx i j))).trans (hy (Metric.mem_ball_self e0)).symm

theorem mul_mul (a x b : Matrix n n R) (i j) : (a * x * b) i j = ∑ l, ∑ k, a i k * b l j * x k l := by
  simp only [Matrix.mul_apply, Finset.sum_mul, mul_right_comm]

variable [IsUltrametricDist K]

theorem norm_mul_mul {a x b : Matrix n n K} (h : ∀ i j k l, ‖a i k * b l j‖ ≤ c) (hx : ∀ i j, ‖x i j‖ ≤ r) (i j) : ‖(a * x * b) i j‖ ≤ c * r :=
  mul_mul a x b i j ▸ norm_sum_le_of_forall_le_of_nonempty ⟨i, Finset.mem_univ _⟩ fun l _ =>
    norm_sum_le_of_forall_le_of_nonempty ⟨i, Finset.mem_univ _⟩ fun k _ => norm_mul_le_of_le (h i j k l) (hx k l)

theorem norm_det_sub [DecidableEq n] {x a : Matrix n n K} (r0 : 0 ≤ r) (hx : ∀ i j, ‖x i j‖ ≤ 1) (ha : ∀ i j, ‖a i j‖ ≤ 1) (h : ∀ i j, ‖x i j - a i j‖ ≤ r) :
    ‖x.det - a.det‖ ≤ r := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg r0 fun σ _ => ?_
  grw [← mul_sub, norm_mul, norm_intCast_le_one, one_mul]
  induction (Finset.univ : Finset n) using Finset.cons_induction with
  | empty => simpa
  | cons i S _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, ← one_mul r]
    exact add_le (norm_mul_le_of_le (hx (σ i) i) ih) (norm_mul_le_of_le ((norm_prod S _).trans_le
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ha (σ i) i)) (h (σ i) i)) (by ring)

end ArtinAllFields.EF.An.BoundedFunctionSets
