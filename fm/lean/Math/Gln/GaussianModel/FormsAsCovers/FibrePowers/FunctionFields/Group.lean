import Gln.GaussianModel.LanglandsGroup.Profiles.Main

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Rules LanglandsGroupTheory.Profiles MeasureTheory Filter Topology Set
open Zeros (haar URep)
open scoped Matrix.Norms.Frobenius

variable {Z : GaussianFoundations.Flow} {σ τ : URep Z} {z u : Z}

variable (Z) in
def FiniteDim : Prop := ∃ σ : URep Z, IsTotallyDisconnected {g | Z.pos g = 0 ∧ σ.hom g = 1}

theorem FiniteDim.of_lie (lie : Z.Lie) : FiniteDim Z :=
  (exists_faithful lie).imp fun _ h _ sub _ a m b n => (h a (sub m).1 (sub m).2).trans (h b (sub n).1 (sub n).2).symm

namespace Cover

def far (σ : URep Z) (z : Z) : ℝ := ‖σ.hom z - 1‖

@[fun_prop] theorem continuous_far : Continuous (far σ) := (σ.continuous.sub continuous_const).norm
theorem far_nonneg (σ : URep Z) (z) : 0 ≤ far σ z := norm_nonneg _
@[simp] theorem far_eq_zero : far σ z = 0 ↔ σ.hom z = 1 := norm_sub_eq_zero_iff
@[simp] theorem far_one : far σ 1 = 0 := by simp
@[simp] theorem far_real (t) : far σ (Z.real t) = 0 := by simp [σ.real]
@[simp] theorem far_real_mul (t) : far σ (Z.real t * z) = far σ z := by simp [far, σ.real]

theorem far_inv_mul (σ : URep Z) (z u) : far σ (u⁻¹ * z) = ‖σ.hom z - σ.hom u‖ := by rw [far, ← σ.norm_hom_mul u, mul_sub, ← map_mul]; simp
@[simp] theorem far_inv : far σ z⁻¹ = far σ z := by simpa [far, norm_sub_rev] using far_inv_mul σ 1 z

theorem far_mul_le (σ : URep Z) (z u) : far σ (z * u) ≤ far σ z + far σ u := by
  rw [← inv_inv z, far_inv_mul, far_inv, add_comm, far, far, norm_sub_rev (σ.hom z⁻¹)]; exact norm_sub_le_norm_sub_add_norm_sub ..

theorem far_comm (σ : URep Z) (z u) : far σ (z * u) = far σ (u * z) := by
  rw [far, far, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm_sub_one, sq_norm_sub_one, map_mul, map_mul, Matrix.trace_mul_comm]

theorem exists_far_le (σ : URep Z) : ∃ B ≥ 1, ∀ z, far σ z ≤ B :=
  ⟨‖(1 : Matrix σ.ι σ.ι ℂ)‖ * 2 + 1, by simp, fun z => by linarith [show far σ z ≤ _ from norm_sub_le _ _, mul_one (σ.hom z) ▸ σ.norm_hom_mul z 1]⟩

theorem le_far_sq (h : far σ z ≤ 1 / 2) : 3 / 2 * far σ z ≤ far σ (z * z) := by
  have := norm_sub_le (σ.hom (z * z) - 1) ((σ.hom z - 1) * (σ.hom z - 1))
  rw [show σ.hom (z * z) - 1 - (σ.hom z - 1) * (σ.hom z - 1) = (2 : ℝ) • (σ.hom z - 1) by rw [map_mul, two_smul]; noncomm_ring, norm_smul, Real.norm_two] at this
  grw [norm_mul_le] at this
  change 2 * far σ z ≤ far σ _ + far σ z * far σ z at this
  nlinarith [far_nonneg σ z]

theorem far_induction {ε : ℝ} {p : Z → Prop} (small : ε ≤ 1 / 2) (out : ∀ z, ε ≤ far σ z → p z) (step : ∀ z, far σ z < ε → p (z * z) → p z) (ne : σ.hom z ≠ 1) : p z := by
  have pos := (far_nonneg σ z).lt_of_ne' (far_eq_zero.not.2 ne)
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (ε / far σ z) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ pos] at h
  clear ne pos
  induction n generalizing z with
  | zero => exact out z (by simpa using h.le)
  | succ n ih => exact (le_or_gt ε _).elim (out z) fun l => step z l (ih (by grw [← le_far_sq (l.le.trans small), ← mul_assoc, ← pow_succ]; exact h))

theorem exists_discrete (h : IsTotallyDisconnected {g | Z.pos g = 0 ∧ σ.hom g = 1}) (τ : URep Z) :
    ∃ ε > 0, ∀ g, Z.pos g = 0 → σ.hom g = 1 → far τ g ≤ ε → τ.hom g = 1 := by
  let T : Subgroup Z := Z.ker ⊓ σ.hom.ker
  have e : {g | Z.pos g = 0 ∧ σ.hom g = 1} = T := by ext; simp [T]
  have : TotallyDisconnectedSpace T := totallyDisconnectedSpace_subtype_iff.2 (e ▸ h)
  have : CompactSpace T := isCompact_iff_compactSpace.1 (e ▸ Z.isCompact_ker.inter_right (isClosed_eq σ.continuous continuous_const))
  obtain ⟨U, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {g : T | far τ g < 1 / 2}) (isOpen_lt (by fun_prop) (by fun_prop)) (by simp)
  have one (g : T) (m : g ∈ U) : τ.hom g = 1 := by
    by_contra ne
    exact far_induction (p := fun z => ∀ g ∈ U, g.1 ≠ z) le_rfl (fun z l g m e => (e ▸ sub m : far τ z < _).not_ge l) (fun z _ h g m e => h _ (mul_mem m m) (by simp [e])) ne g m rfl
  have o := τ.hom.comp T.subtype |>.ker.isOpen_mono (H₁ := U.toSubgroup) one U.isOpen
  obtain ⟨ε, pos, le⟩ := o.isClosed_compl.isCompact.exists_forall_le' (f := fun g : T => far τ g) (a := 0) (by fun_prop)
    fun g m => (far_nonneg τ g).lt_of_ne' (far_eq_zero.not.2 m)
  exact ⟨ε / 2, half_pos pos, fun g a b l => by_contra fun ne => by linarith [le ⟨g, e.le ⟨a, b⟩⟩ ne]⟩

theorem exists_holder (h : IsTotallyDisconnected {g | Z.pos g = 0 ∧ σ.hom g = 1}) (τ : URep Z) : ∃ ε > 0, ∃ C ≥ 0, ∀ z, far τ z ≤ ε → far τ z ^ 2 ≤ C * far σ z := by
  obtain ⟨δ, pos, gap⟩ := exists_discrete h τ
  obtain ⟨ε, e0, l⟩ := exists_between (lt_min pos one_pos)
  rw [lt_min_iff] at l
  obtain ⟨c, c0, low⟩ := (Z.isCompact_ker.inter_right ((isClosed_Icc (a := ε / 2) (b := ε)).preimage (continuous_far (σ := τ)))).exists_forall_le' (f := far σ) (a := 0)
    (by fun_prop) fun g ⟨p, a, b⟩ => (far_nonneg σ g).lt_of_ne' fun e => by linarith [far_eq_zero.2 (gap g p (far_eq_zero.1 e) (b.trans l.1.le))]
  refine ⟨ε, e0, ε ^ 2 / c, by positivity, fun z => ?_⟩
  by_cases e : τ.hom z = 1
  · have := far_nonneg σ z
    intro; rw [far_eq_zero.2 e, zero_pow two_ne_zero]; positivity
  refine far_induction (ε := ε / 2) (p := fun z => far τ z ≤ ε → far τ z ^ 2 ≤ ε ^ 2 / c * far σ z) (by linarith) (fun z a b => ?_) (fun z a ih _ => ?_) e <;> have := far_nonneg τ z
  · have le : c ≤ far σ z := by simpa [Z.phase_apply] using low (Z.phase z) ⟨Z.pos_phase z, by simp [Z.phase_apply, a, b]⟩
    grw [← le, b, div_mul_cancel₀ _ c0.ne']
  · specialize ih (by linarith [far_mul_le τ z z])
    grw [← le_far_sq (by linarith), far_mul_le σ] at ih
    linarith [sq_nonneg (far τ z)]

theorem exists_ball (σ : URep Z) : ∃ e : ℕ, ∀ r ∈ Ioc (0 : ℝ) 1, (r / 4) ^ e ≤ (haar Z).real {g | far σ g < r} := by
  obtain ⟨B, B1 : 1 ≤ B, le⟩ := exists_far_le σ
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt B (show (1 : ℝ) < 4 by simp)
  have norm (g : Z) : ‖B⁻¹ • (σ.hom g - 1)‖ = far σ g / B := by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, far]
  refine ⟨(n + 1) * Module.finrank ℝ (Matrix σ.ι σ.ι ℂ), fun r ⟨r0, r1⟩ => ?_⟩
  have := le_measure_ball (Z := Z) (u := fun g => B⁻¹ • (σ.hom g - 1)) (by exact ((σ.continuous.comp continuous_subtype_val).sub (continuous_const (y := 1))).const_smul B⁻¹)
    (fun g => norm g ▸ (div_le_one (by positivity)).2 (le g)) (fun g h => by
      rw [dist_smul₀, norm_smul, dist_sub_right, dist_eq_norm]; exact congrArg _ (far_inv_mul σ g h)) (r := r / B) ⟨by positivity, div_le_one_of_le₀ (r1.trans B1) (by positivity)⟩
  simp only [norm, div_lt_div_iff_of_pos_right (one_pos.trans_le B1)] at this
  refine le_trans ?_ this
  rw [pow_mul]; gcongr
  calc _ ≤ (1 / 4) ^ n * (r / 4) := by rw [pow_succ]; gcongr
    _ ≤ _ := by grw [div_pow, one_pow, ← big.le]; exact le_of_eq (by ring)

theorem exists_part (σ : URep Z) {V : Set Z} (v : V ∈ 𝓝 1) : ∃ n : ℕ, ∀ r, (haar Z).real {g | far σ g < r / 2} ≤ n * (haar Z).real {g | far σ g < r ∧ g.1 ∈ V} := by
  obtain ⟨ε, e0, sub⟩ := Metric.mem_nhds_iff.1 v
  obtain ⟨s, all⟩ := CompactSpace.elim_nhds_subcover (fun x : Z.ker => Metric.ball x (ε / 2)) fun x => Metric.ball_mem_nhds x (half_pos e0)
  refine ⟨s.card, fun r => ?_⟩
  rw [← inter_univ {g : Z.ker | far σ g < r / 2}, ← top_eq_univ, ← all, inter_iUnion₂, ← nsmul_eq_mul]
  refine (measureReal_biUnion_finset_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_)
  obtain e | ⟨y, a : far σ y < _, b⟩ := eq_empty_or_nonempty ({g : Z.ker | far σ g < r / 2} ∩ Metric.ball x (ε / 2))
  · simp [e]
  rw [measureReal_def, ← measure_preimage_mul _ y, ← measureReal_def]
  refine measureReal_mono fun g ⟨(c : far σ (y * g) < _), d⟩ => ⟨?_, sub ?_⟩
  · have := far_mul_le σ (y : Z)⁻¹ (y * g)
    rw [inv_mul_cancel_left, far_inv] at this; linarith
  · rw [Metric.mem_ball, ← dist_mul_left (y : Z), mul_one]
    exact (dist_triangle_right (y * g) y x).trans_lt (by linarith [Metric.mem_ball.1 b, Metric.mem_ball.1 d])

theorem exists_sets (h : FiniteDim Z) (τ : ℕ → URep Z) : ∃ (e : ℕ) (S : ℕ → Set Z), (∀ k, IsOpen (S k) ∧ ∀ t z, Z.real t * z ∈ S k ↔ z ∈ S k) ∧
    (∀ k : ℕ, 0 < k → ((k : ℝ)⁻¹ / 4) ^ e ≤ (haar Z).real {g | g.1 ∈ S k}) ∧ ∀ j, ∃ C ≥ 1, ∀ k : ℕ, 0 < k → ∀ z ∈ S k, far (τ j) z ≤ C * (k : ℝ)⁻¹ := by
  classical
  obtain ⟨σ, h⟩ := h
  choose ε e0 C C0 holder using fun j => exists_holder h (τ j)
  obtain ⟨e, ball⟩ := exists_ball σ
  let V (m : ℕ) : Set Z := ⋂ j ∈ Finset.range m, {z | far (τ j) z < ε j}
  have o (m) : IsOpen (V m) := isOpen_biInter_finset fun _ _ => isOpen_lt continuous_far continuous_const
  let P (k m : ℕ) : Prop := ((k : ℝ)⁻¹ / 4) ^ (2 * e + 1) ≤ (haar Z).real {g | far σ g < (k : ℝ)⁻¹ ^ 2 / 2 ∧ g.1 ∈ V m}
  have half {k : ℕ} (k0 : 0 < k) : ((k : ℝ)⁻¹ / 4) ^ (2 * e) ≤ (haar Z).real {g | far σ g < (k : ℝ)⁻¹ ^ 2 / 2 / 2} :=
    le_of_eq_of_le (by rw [pow_mul]; congr 1; ring) (ball _ ⟨by positivity, by grw [Nat.cast_inv_le_one k]; norm_num⟩)
  have zero {k} (k0 : 0 < k) : P k 0 := by
    refine (pow_le_pow_of_le_one (by positivity) (by linarith [Nat.cast_inv_le_one (α := ℝ) k]) (2 * e).le_succ).trans ((half k0).trans (measureReal_mono fun g l => ?_))
    exact ⟨lt_of_lt_of_le l (half_le_self (by positivity)), by simp [V]⟩
  refine ⟨2 * e + 1, fun k => {z | far σ z < (k : ℝ)⁻¹ ^ 2 / 2} ∩ V (Nat.findGreatest (P k) k),
    fun k => ⟨(isOpen_lt continuous_far continuous_const).inter (o _), by simp [V]⟩, fun k k0 => Nat.findGreatest_spec (P := P k) k.zero_le (zero k0), fun j => ?_⟩
  obtain ⟨n, part⟩ := exists_part σ ((o (j + 1)).mem_nhds (by simpa [V] using fun i _ => e0 i))
  obtain ⟨B, B1 : 1 ≤ B, le⟩ := exists_far_le (τ j)
  obtain ⟨D, D1, big, sq⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (B * (n + j + 1 : ℕ))).and ((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop (C j)))).exists
  refine ⟨D, D1, fun k k0 z ⟨(near : far σ z < _), mem⟩ => ?_⟩
  obtain l | l := le_total k (n + j + 1)
  · grw [le_mul_inv_iff₀ (by positivity), le z, ← big, l]
  have : P k (j + 1) := by
    unfold P
    grw [pow_succ, half k0, part, show n ≤ k by omega, mul_right_comm]
    exact mul_le_of_le_one_left measureReal_nonneg (by field_simp; simp)
  have := holder j z (le_of_lt (mem_iInter₂.1 mem j (Finset.mem_range.2 (Nat.le_findGreatest (by omega) this))))
  grw [sq, near.le, half_le_self (by positivity), ← mul_pow] at this
  exacts [le_of_sq_le_sq this (by positivity), far_nonneg ..]

theorem exists_separating (Z : GaussianFoundations.Flow) : ∃ τ : ℕ → URep Z, (∀ z, (τ 0).hom z = 1) ∧ ∀ g, Z.pos g = 0 → (∀ j, (τ j).hom g = 1) → g = 1 := by
  have (j : ℕ) : ∃ τ : URep Z, ∀ g, Z.pos g = 0 → τ.hom g = 1 → dist g 1 < 1 / (j + 1) := by
    obtain ⟨n, ρ, c, un, ker⟩ := Galois.exists_rep (Metric.ball_mem_nhds (1 : Z.ker) (j.one_div_pos_of_nat))
    refine ⟨⟨Fin n, ρ.comp (Zeros.toKer Z), c.comp (by fun_prop), fun z => by simp [un], fun t => by simp⟩, fun g p (h : Zeros.toKer Z g ∈ ρ.ker) => ?_⟩
    rw [Zeros.toKer_coe Z ⟨g, p⟩] at h
    exact ker _ h
  choose τ h using this
  refine ⟨Nat.rec ⟨Unit, 1, continuous_const, by simp, by simp⟩ fun j _ => τ j, fun _ => rfl, fun g p all => eq_of_forall_dist_le fun ε e => ?_⟩
  obtain ⟨j, l⟩ := exists_nat_one_div_lt e
  exact ((h j g p (all (j + 1))).trans l).le

end Cover
end FormsAsCovers.Powers
