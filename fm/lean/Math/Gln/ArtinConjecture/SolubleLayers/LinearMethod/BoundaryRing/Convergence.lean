import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Overconvergence
open Filter Topology Finset
noncomputable section
namespace ArtinSoluble.L
theorem le_of_pow_le_mul_pow {a b M : ℝ} (hb : 0 < b) (h : ∀ n : ℕ, a ^ n ≤ M * b ^ n) : a ≤ b := by
  by_contra! k
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M ((one_lt_div hb).2 k)
  rw [div_pow, lt_div_iff₀ (pow_pos hb n)] at hn
  exact (h n).not_gt hn

namespace Bdry.Conv
variable {α R R' C A : Type} [CommRing R] [CommRing R'] {I : Ideal R} {T : R} {I' : Ideal R'} {T' : R'}
  {x y : Bdry I T} {c c' m m' : ℕ} {b b' : ℕ → R} [NormedField C] [NormedCommRing A] [NormedAlgebra C A]
  {e : R → A} {t : C}

theorem mono (h : Conv I T c e t) (k : c' ≤ c) : Conv I T c' e t :=
  { h with small := h.small.imp fun _ a => a.imp fun _ a =>
    ⟨a.1, a.2.1.trans_le (pow_le_pow_of_le_one (norm_nonneg _) h.norm_lt.le k), a.2.2⟩ }

theorem pos (h : Conv I T c e t) : 0 < ‖t‖ := norm_pos_iff.2 h.ne_zero

theorem norm_term (h : Conv I T c e t) : ∃ M q : ℝ, 0 ≤ q ∧ q < 1 ∧
    ∀ m k, ∀ a ∈ I ^ k, ‖(t ^ (c * k + m))⁻¹ • e a‖ ≤ M * (‖t‖ ^ m)⁻¹ * q ^ k := by
  obtain ⟨M, ρ, h0, h1, H⟩ := h.small
  refine ⟨M, ρ / ‖t‖ ^ c, by positivity, (div_lt_one (pow_pos h.pos c)).2 h1, fun m k a ha => ?_⟩
  rw [norm_smul, norm_inv, norm_pow]
  exact (mul_le_mul_of_nonneg_left (H k a ha) (by positivity)).trans_eq (by ring)

theorem term_eq (h : Conv I T c e t) (a : R) {i j : ℕ} (k : i ≤ j) :
    (t ^ j)⁻¹ • e (T ^ (j - i) * a) = (t ^ i)⁻¹ • e a := by
  obtain ⟨e, rfl⟩ := h.hom
  rw [map_mul, map_pow, h.e_T, ← map_pow, ← Algebra.smul_def, smul_smul, pow_sub₀ _ h.ne_zero k,
    inv_mul_cancel_left₀ (pow_ne_zero _ h.ne_zero)]

theorem summable_norm (h : Conv I T c e t) (hb : HasExp c m x b) : Summable fun k => ‖(t ^ (c * k + m))⁻¹ • e (b k)‖ := by
  obtain ⟨M, q, h0, h1, H⟩ := h.norm_term
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => H m k _ (hb.mem k))
    ((summable_geometric_of_lt_one h0 h1).mul_left _)

theorem norm_e_le [NormMulClass A] [NormOneClass A] (h : Conv I T c e t) {k : ℕ} {a : R} (ha : a ∈ I ^ k) :
    ‖e a‖ ≤ ‖t‖ ^ (c * k) := by
  obtain ⟨e, rfl⟩ := h.hom
  obtain ⟨M, ρ, h0, h1, H⟩ := h.small
  have hM : 0 ≤ M := by simpa using H 0 0 (zero_mem _)
  refine le_of_pow_le_mul_pow (M := M) (pow_pos h.pos _) fun n => ?_
  rw [← norm_pow, ← map_pow]
  refine (H (k * n) _ (by rw [pow_mul]; exact Ideal.pow_mem_pow ha n)).trans ?_
  rw [pow_mul, pow_mul]; gcongr

variable [Regular I T] [CompleteSpace A]

theorem norm_tsum (h : Conv I T c e t) : ∃ M q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ m K (x : Bdry I T) b, HasExp c m x b →
    x ∈ ideal I T ^ K → ‖∑' k, (t ^ (c * k + m))⁻¹ • e (b k)‖ ≤ M * (‖t‖ ^ m)⁻¹ * q ^ K := by
  obtain ⟨M, q, h0, h1, H⟩ := h.norm_term
  refine ⟨M + M * q / (1 - q), q, h0, h1, fun m K x b hb hx => ?_⟩
  have h2 := norm_sub_le_of_geometric_bound_of_hasSum h1 (fun k => H m k _ (hb.mem k))
    (h.summable_norm hb).of_norm.hasSum (K + 1)
  have h3 := H m K _ (term_mem_iff.1 ((Submodule.sub_mem_iff_right _ hx).1
    (Ideal.pow_le_pow_right K.le_succ (hb.sub_term_mem K))))
  obtain ⟨e, rfl⟩ := h.hom
  rw [map_sum, smul_sum, sum_congr rfl fun k hk => h.term_eq (b k)
    (show c * k + m ≤ c * K + m by gcongr; exact mem_range_succ_iff.1 hk)] at h3
  have := norm_sub_le_of_le h3 h2
  rw [sub_sub_cancel] at this
  exact this.trans_eq (by ring)

theorem tsum_eq (h : Conv I T c e t) (hb : HasExp c m x b) (hb' : HasExp c m x b') :
    ∑' k, (t ^ (c * k + m))⁻¹ • e (b k) = ∑' k, (t ^ (c * k + m))⁻¹ • e (b' k) := by
  obtain ⟨M, q, h0, h1, H⟩ := h.norm_tsum
  rw [← sub_eq_zero, ← (h.summable_norm hb).of_norm.tsum_sub (h.summable_norm hb').of_norm]
  obtain ⟨e, rfl⟩ := h.hom
  simpa [smul_sub] using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul _)
    fun K => H m K _ _ (hb.sub hb') (by simp)

theorem hasSum (h : Conv I T c e t) (hb : HasExp c m x b) :
    HasSum (fun k => (t ^ (c * k + m))⁻¹ • e (b k)) (val e t x) := by
  have key {c' m' b'} (hb' : HasExp c' m' x b') (hc : c' ≤ c) :
      ∑' k, (t ^ (c * k + m))⁻¹ • e (b k) = ∑' k, (t ^ (c' * k + m'))⁻¹ • e (b' k) :=
    (tsum_congr fun k => (h.term_eq _ (by simp)).symm).trans <|
      (h.tsum_eq (hb.mono le_rfl (le_max_left m m')) (hb'.mono hc (le_max_right m m'))).trans <|
        tsum_congr fun k => h.term_eq _ (by gcongr; simp)
  classical
  have hx : IsOver x := ⟨c, m, b, hb⟩
  rw [(h.summable_norm hb).of_norm.hasSum_iff, val, dif_pos hx]
  exact key (Nat.find_spec hx).choose_spec.choose_spec (Nat.find_min' hx ⟨m, b, hb⟩)

theorem val_term (h : Conv I T c e t) (a : R) (j : ℕ) : val e t (algebraMap R _ a * inv I T ^ j) = (t ^ j)⁻¹ • e a := by
  obtain ⟨e, rfl⟩ := h.hom
  simpa using (h.hasSum (.single (m := j) (k := 0) (a := a) (by simp))).unique (hasSum_single 0 fun k hk => by simp [hk])

theorem val_algebraMap (h : Conv I T c e t) (a : R) : val e t (algebraMap R (Bdry I T) a) = e a := by
  simpa using h.val_term a 0
theorem val_zero (h : Conv I T c e t) : val e t (0 : Bdry I T) = 0 := by
  obtain ⟨e, rfl⟩ := h.hom; simpa using h.val_algebraMap 0
theorem val_one (h : Conv I T c e t) : val e t (1 : Bdry I T) = 1 := by
  obtain ⟨e, rfl⟩ := h.hom; simpa using h.val_algebraMap 1

theorem val_add (h : Conv I T c e t) (hx : Over c m x) (hy : Over c m' y) : val e t (x + y) = val e t x + val e t y := by
  obtain ⟨a, ha⟩ := hx.mono le_rfl (le_max_left m m')
  obtain ⟨b, hb⟩ := hy.mono le_rfl (le_max_right m m')
  obtain ⟨e, rfl⟩ := h.hom
  exact (h.hasSum (ha.add hb)).unique (by simpa using (h.hasSum ha).add (h.hasSum hb))

theorem val_sub (h : Conv I T c e t) (hx : Over c m x) (hy : Over c m' y) : val e t (x - y) = val e t x - val e t y := by
  rw [eq_sub_iff_add_eq, ← h.val_add ((hx.mono le_rfl (le_max_left m m')).sub (hy.mono le_rfl (le_max_right m m'))) hy,
    sub_add_cancel]

theorem val_sum (h : Conv I T c e t) (s : Finset α) {x : α → Bdry I T} (hx : ∀ i ∈ s, Over c m (x i)) :
    val e t (∑ i ∈ s, x i) = ∑ i ∈ s, val e t (x i) := by
  induction s using Finset.cons_induction with
  | empty => exact h.val_zero
  | cons a s ha ih => rw [forall_mem_cons] at hx; rw [sum_cons, sum_cons, h.val_add hx.1 (.sum s hx.2), ih hx.2]

theorem val_mul (h : Conv I T c e t) (hx : Over c m x) (hy : Over c m' y) : val e t (x * y) = val e t x * val e t y := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  rw [← (h.hasSum ha).tsum_eq, ← (h.hasSum hb).tsum_eq, ← (h.hasSum (ha.mul hb)).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (h.summable_norm ha) (h.summable_norm hb)]
  obtain ⟨e, rfl⟩ := h.hom
  refine tsum_congr fun n => ?_
  rw [map_sum, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
  rw [Nat.add_sub_cancel_left, smul_mul_smul_comm, map_mul]; congr 1; ring

theorem val_inv_pow_mul (h : Conv I T c e t) (hx : Over c m x) (j : ℕ) :
    val e t (inv I T ^ j * x) = (t ^ j)⁻¹ • val e t x := by
  obtain ⟨e, rfl⟩ := h.hom
  have := h.val_term 1 j
  rw [map_one, one_mul] at this
  simp [h.val_mul (over_inv_pow j) hx, this]

theorem exists_bound (h : Conv I T c e t) : ∃ M : ℝ, ∀ m (x : Bdry I T), Over c m x → ‖val e t x‖ ≤ M * (‖t‖ ^ m)⁻¹ := by
  obtain ⟨M, q, -, -, H⟩ := h.norm_tsum
  exact ⟨M, fun m x ⟨b, hb⟩ => by simpa [(h.hasSum hb).tsum_eq] using H m 0 x b hb (by simp)⟩

theorem norm_le [NormMulClass A] [NormOneClass A] [IsUltrametricDist A] (h : Conv I T c e t) (hx : Over c m x) :
    ‖val e t x‖ ≤ (‖t‖ ^ m)⁻¹ := by
  obtain ⟨b, hb⟩ := hx
  rw [← (h.hasSum hb).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
  rw [norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (pow_pos h.pos _), pow_add, mul_inv_cancel_right₀ (pow_pos h.pos _).ne']
  exact h.norm_e_le (hb.mem k)

theorem tendsto (h : Conv I T c e t) {l : Filter α} {x : α → Bdry I T} (hy : Over c m y) (k : Tends c x l y) :
    Tendsto (fun i => val e t (x i)) l (𝓝 (val e t y)) := by
  obtain ⟨M, hM⟩ := h.exists_bound
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one h.pos.le h.norm_lt).mul_const M).eventually_lt_const
    ((zero_mul M).trans_lt hε)).exists
  filter_upwards [k j, k 0] with i hi h0
  rw [pow_zero, one_mul] at h0
  have hx : Over c m (x i) := by simpa using (h0.mono le_rfl m.zero_le).add hy
  have := hM _ _ hi
  rw [h.val_inv_pow_mul h0, h.val_sub hx hy, norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (pow_pos h.pos _)] at this
  exact lt_of_le_of_lt (by simpa [dist_eq_norm] using this) hj

theorem tendsto_of_mem (h : Conv I T c e t) {x : ℕ → Bdry I T} (hx : ∀ K, Over c m (x K))
    (k : ∀ K, y - x K ∈ ideal I T ^ K) : Tendsto (fun K => val e t (x K)) atTop (𝓝 (val e t y)) := by
  have hy : Over c m y := .of_approx fun K => ⟨_, hx K, k K⟩
  obtain ⟨M, q, h0, h1, H⟩ := h.norm_tsum
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun K => M * (‖t‖ ^ m)⁻¹ * q ^ K) (fun _ => norm_nonneg _)
    (fun K => ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (M * (‖t‖ ^ m)⁻¹)))
  obtain ⟨b, hb⟩ := hy.sub (hx K)
  rw [norm_sub_rev, ← h.val_sub hy (hx K), ← (h.hasSum hb).tsum_eq]
  exact H _ _ _ _ hb (k K)

theorem val_map [Regular I' T'] {e' : R' → A} {t' : C} (h : Conv I T c e t) (h' : Conv I' T' c' e' t')
    {F : Bdry I T →+* Bdry I' T'} {f : R →+* R'} (hF : Extends F f) (he : ∀ a, e' (f a) = e a)
    (hc : ∀ x, Over c m x → Over c' m' (F x)) (hx : Over c m x) : val e' t' (F x) = val e t x := by
  obtain ⟨b, hb⟩ := hx
  have h1 k := hc _ (over_term (hb.mem k) le_rfl)
  refine tendsto_nhds_unique ((h'.tendsto_of_mem (fun K => .sum (range K) fun k _ => h1 k) fun K => ?_).congr fun K => ?_)
    (h.hasSum hb).tendsto_sum_nat
  · simpa only [map_sub, map_sum] using hF.mem_pow (hb.sub_mem K)
  rw [h'.val_sum _ fun k _ => h1 k]
  refine sum_congr rfl fun k _ => (eq_inv_smul_iff₀ (pow_ne_zero _ h.ne_zero)).2 ?_
  have := h'.val_mul (over_algebraMap (m := 0) (f (T ^ (c * k + m)))) (h1 k)
  obtain ⟨e, rfl⟩ := h.hom
  rw [h'.val_algebraMap, he, ← hF.eq, ← map_mul, mul_left_comm, map_pow, pow_mul_inv_pow, mul_one, hF.eq,
    h'.val_algebraMap, he, map_pow, h.e_T, ← map_pow, ← Algebra.smul_def] at this
  exact this.symm

end Bdry.Conv
end ArtinSoluble.L
