import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.Defs
noncomputable section
namespace ArtinSoluble.L.Multivectors.Div
open Filter Topology IsUltrametricDist

section
variable {k E A : Type} [NontriviallyNormedField k] [NormedAddCommGroup E] [NormedSpace k E]

theorem exists_sum [NormedAddCommGroup A] [NormedSpace k A] [IsUltrametricDist A] [CompleteSpace A] (u : ℕ → E →L[k] A) (M : ℝ)
    (b : ∀ n x, ‖u n x‖ ≤ M * ‖x‖) (z : ∀ x, Tendsto (u · x) atTop (𝓝 0)) : ∃ L : E →L[k] A, ∀ x, HasSum (u · x) (L x) ∧ ‖L x‖ ≤ M * ‖x‖ := by
  have s := fun x => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop ▸ z x)
  have l := fun x => norm_tsum_le_of_forall_le (b · x)
  exact ⟨LinearMap.mkContinuous ⟨⟨fun x => ∑' n, u n x, fun x y => by simp [(s x).tsum_add (s y)]⟩,
    fun c x => by simp [(s x).tsum_const_smul]⟩ M l, fun x => ⟨(s x).hasSum, l x⟩⟩

theorem telescope {u v : ℕ → E} {s} (h : HasSum u s) (z : Tendsto v atTop (𝓝 0)) (e : ∀ n, u n = v n - v (n + 1)) : s = v 0 :=
  tendsto_nhds_unique h.tendsto_sum_nat (by simpa only [e, Finset.sum_range_sub', sub_zero] using z.const_sub (v 0))

theorem pow_le {U : E →L[k] E} (h : ∀ f, ‖U f‖ ≤ ‖f‖) (n : ℕ) (f) : ‖(U ^ n) f‖ ≤ ‖f‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ']; exact (h _).trans ih

variable {C I : Type} [NormedField C] [Algebra k C] [NormedCommRing A] [NormedAlgebra k A] [NormedAlgebra C A] [IsScalarTower k C A] {V : I → Set E}

variable (A) in
def tr (U : E →L[k] E) : Module.End A (E →L[k] A) := ⟨⟨(·.comp U), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem tr_apply (U : E →L[k] E) (μ f) : tr A U μ f = μ (U f) := rfl

variable (k A V) in
def good : Submonoid (Module.End A (E →L[k] A)) where
  carrier := {D | Continuous D ∧ ∀ i (μ : E →L[k] A), (∀ f ∈ V i, μ f = 0) → ∀ f ∈ V i, D μ f = 0}
  one_mem' := ⟨continuous_id, fun _ _ => id⟩
  mul_mem' a b := ⟨a.1.comp b.1, fun i μ h => a.2 i _ (b.2 i μ h)⟩

theorem tr_good {U : E →L[k] E} (h : ∀ i (μ : E →L[k] A), (∀ f ∈ V i, μ f = 0) → ∀ f ∈ V i, μ (U f) = 0) : tr A U ∈ good k A V :=
  ⟨continuous_id.clm_comp continuous_const, h⟩

theorem scalar_good (a : A) : algebraMap A _ a ∈ good k A V := ⟨continuous_const_smul a, fun i μ h f m => by simp [h f m]⟩

variable [IsUltrametricDist A] [CompleteSpace A]

theorem geom {U : E →L[k] E} (g : tr A U ∈ good k A V) (h : ∀ f, ‖U f‖ ≤ ‖f‖) {c : C} (hc : ‖c‖ ≤ 1)
    (z : ∀ f, Tendsto (fun n => ‖c‖ ^ n * ‖(U ^ n) f‖) atTop (𝓝 0)) : ∃ D ∈ good k A V, D * (1 - algebraMap C A c • tr A U) = 1 := by
  have b : ∀ (μ : E →L[k] A) (n : ℕ) f, ‖c ^ n • μ ((U ^ n) f)‖ ≤ ‖μ‖ * (‖c‖ ^ n * ‖(U ^ n) f‖) := fun μ n f => by
    rw [norm_smul, norm_pow, mul_left_comm]; gcongr; exact μ.le_opNorm _
  have t := fun (μ : E →L[k] A) f => squeeze_zero_norm (b μ · f) (by simpa only [mul_zero] using (z f).const_mul ‖μ‖)
  have : ∀ μ : E →L[k] A, ∃ L : E →L[k] A, ∀ f, HasSum (fun n => c ^ n • μ ((U ^ n) f)) (L f) ∧ ‖L f‖ ≤ ‖μ‖ * ‖f‖ := fun μ =>
    exists_sum (fun n => c ^ n • μ.comp (U ^ n)) _ (fun n f => (b μ n f).trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)).trans (pow_le h n f)) (norm_nonneg μ))) (t μ)
  choose L s l using this
  let D : Module.End A (E →L[k] A) := ⟨⟨L, fun a b => ContinuousLinearMap.ext fun f => (s _ f).unique (by simpa using (s a f).add (s b f))⟩,
    fun a μ => ContinuousLinearMap.ext fun f => (s _ f).unique (by simpa using (s μ f).mul_left a)⟩
  refine ⟨D, ⟨AddMonoidHomClass.continuous_of_bound D 1 fun μ => ((L μ).opNorm_le_bound (norm_nonneg μ) (l μ)).trans (one_mul _).ge,
    fun i μ a f m => (s μ f).unique ?_⟩, ?_⟩
  · have : ∀ n : ℕ, ∀ f ∈ V i, μ ((U ^ n) f) = 0 := Nat.rec a fun n => g.2 i (μ.comp (U ^ n))
    simpa only [this _ f m, smul_zero] using hasSum_zero
  · ext μ f
    refine (telescope (s _ f) (t μ f) fun n => ?_).trans (by simp)
    rw [pow_succ c, pow_succ' U, mul_smul, ← smul_sub, ← algebraMap_smul A c]; rfl

open Polynomial in
theorem exists_left_inv [IsAlgClosed C] {Δ S : E →L[k] E} (gΔ : tr A Δ ∈ good k A V) (gS : tr A S ∈ good k A V) (hΔ : ∀ f, ‖Δ f‖ ≤ ‖f‖)
    (hS : ∀ f, ‖S f‖ ≤ ‖f‖) (z : ∀ f, Tendsto (fun n => ‖(Δ ^ n) f‖) atTop (𝓝 0)) (e : ∀ f, Δ (S f) = f) {Q : C[X]} (ne : Q ≠ 0) {P : A[X]}
    (d : P ∣ Q.map (algebraMap C A)) : ∃ D ∈ good k A V, D * aeval (tr A Δ + 1) P = 1 := by
  have up : ∀ {x y u}, (∃ D ∈ good k A V, D * y = 1) → u ∈ good k A V → u * x = y → ∃ D ∈ good k A V, D * x = 1 :=
    fun ⟨D, a, b⟩ m e => ⟨_, mul_mem a m, by rw [mul_assoc, e, b]⟩
  have add : ∀ {a b}, a ∈ good k A V → b ∈ good k A V → a + b ∈ good k A V := fun a b =>
    ⟨a.1.add b.1, fun i μ h f m => by simp [a.2 i μ h f m, b.2 i μ h f m]⟩
  have all : ∀ R : A[X], aeval (tr A Δ + 1) R ∈ good k A V := fun R => R.induction_on' (fun _ _ a b => by rw [map_add]; exact add a b)
    fun n a => by rw [aeval_monomial]; exact mul_mem (scalar_good a) (pow_mem (add gΔ (one_mem _)) n)
  let M : Submonoid (Module.End A (E →L[k] A)) := ⟨⟨{x | ∃ D ∈ good k A V, D * x = 1},
    fun ⟨D, a, e⟩ b => up b a (by rw [← mul_assoc, e, one_mul])⟩, 1, one_mem _, rfl⟩
  obtain ⟨R, hR⟩ := d
  suffices Q ∈ M.comap ((aeval (tr A Δ + 1)).toRingHom.comp (mapRingHom (algebraMap C A))) from
    up this (all R) (by rw [← map_mul, mul_comm R, ← hR]; rfl)
  rw [(IsAlgClosed.splits Q).eq_prod_roots]
  refine mul_mem (up M.one_mem (scalar_good (algebraMap C A Q.leadingCoeff⁻¹)) (by simp [← map_mul, ne]))
    (multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun c _ => ?_))
  obtain ⟨c, rfl⟩ := add_right_surjective 1 c
  rcases lt_or_ge ‖c‖ 1 with l | l
  · refine up (geom gS hS l.le fun f => squeeze_zero (fun _ => by positivity) (fun n => mul_le_mul_of_nonneg_left (pow_le hS n f) (by positivity))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) l).mul_const ‖f‖)) gS ?_
    ext μ f; simp [e, Algebra.smul_def]
  · have i : ‖c⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ l
    have n : c ≠ 0 := norm_pos_iff.1 (one_pos.trans_le l)
    refine up (geom gΔ hΔ i fun f => squeeze_zero (fun _ => by positivity)
      (fun n => mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) i)) (z f)) (scalar_good (-algebraMap C A c⁻¹)) ?_
    ext μ f; simp [smul_sub, n]

end

variable (p : ℕ) [hp : Fact p.Prime] {G : Type} [TopologicalSpace G] [CompactSpace G] [CommGroup G] [IsTopologicalGroup G] (φ : G)

def diff : C(G, ℂ_[p]) →L[ℂ_[p]] C(G, ℂ_[p]) := ContinuousMap.compCLM ℂ_[p] ℂ_[p] (.mulLeft φ) - 1

theorem diff_apply (f g) : diff p φ f g = f (φ * g) - f g := rfl

theorem diff_le (f) : ‖diff p φ f‖ ≤ ‖f‖ := (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun g => by
  rw [diff_apply, sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (by simp [f.norm_coe_le_norm])

variable {p φ} (hφ : Tendsto (fun n => φ ^ p ^ n) atTop (𝓝 1))
include hφ

theorem tendsto_diff (f) : Tendsto (fun n => ‖(diff p φ ^ n) f‖) atTop (𝓝 0) := by
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  have p0 : 0 < ‖(p : ℂ_[p])‖ := by simp [hp.out.ne_zero]
  have step : ∀ f r, 0 < r → ‖f‖ ≤ r → ∃ m : ℕ, ‖(diff p φ ^ m) f‖ ≤ ‖(p : ℂ_[p])‖ * r := fun f r r0 l => by
    obtain ⟨n, h⟩ := (Metric.tendsto_nhds.1 (((f.comp ⟨_, continuous_mul⟩).curry.continuous.tendsto 1).comp hφ) _ (mul_pos p0 r0)).exists
    have sh : ∀ (m : ℕ) g, ((diff p φ + 1) ^ m) f g = f (φ ^ m * g) := fun m => by
      rw [diff, sub_add_cancel]
      induction m with
      | zero => simp
      | succ m ih => intro g; rw [pow_succ', pow_succ, mul_assoc, ← ih]; rfl
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (p ^ n))
    refine ⟨p ^ n, (ContinuousMap.norm_le _ (by positivity)).2 fun g => ?_⟩
    have e : (diff p φ ^ p ^ n) f g = f (φ ^ p ^ n * g) - f g + -∑ j ∈ .range m, (p ^ n).choose (j + 1) * (diff p φ ^ (j + 1)) f g := by
      rw [← sh, (Commute.one_right _).add_pow, Finset.sum_range_succ, hm, Finset.sum_range_succ']
      simp only [one_pow, mul_one, ← nsmul_eq_mul', ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      simp; ring
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le (by simpa [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist g).trans h.le) ?_)
    rw [norm_neg]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j a => norm_mul_le_of_le ?_
      ((ContinuousMap.norm_coe_le_norm _ g).trans ((pow_le (diff_le p φ) _ f).trans l))
    obtain ⟨c, e⟩ := hp.out.dvd_choose_pow (n := n) (k := j + 1) (by omega) (by rw [Finset.mem_range] at a; omega)
    rw [e, Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right p0.le (norm_natCast_le_one _ c)
  have it : ∀ k : ℕ, ∃ m : ℕ, ‖(diff p φ ^ m) f‖ ≤ ‖(p : ℂ_[p])‖ ^ k * (‖f‖ + 1) := Nat.rec ⟨0, by simp⟩ fun k ⟨m, h⟩ =>
    (step _ _ (by positivity) h).elim fun n l => ⟨n + m, by rwa [pow_add, pow_succ', mul_assoc]⟩
  refine Metric.tendsto_atTop.2 fun ε ε0 => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (x := ε / (‖f‖ + 1)) (by positivity) p1
  refine (it k).imp fun m h n l => ?_
  rw [← Nat.sub_add_cancel l, pow_add, dist_zero_right, norm_norm]
  exact ((pow_le (diff_le p φ) _ _).trans h).trans_lt ((lt_div_iff₀ (by positivity)).1 hk)

theorem exists_section (b : ℕ → C(G, ℂ_[p])) (l : ∀ n g, ‖b n g‖ ≤ 1) (b0 : ∀ g, b 0 g = -1) (bs : ∀ n g, b (n + 1) g = b n (φ * g) + b (n + 1) (φ * g)) :
    ∃ S : C(G, ℂ_[p]) →L[ℂ_[p]] C(G, ℂ_[p]), ∀ f, HasSum (fun n => b (n + 1) * (diff p φ ^ n) f) (S f) ∧ ‖S f‖ ≤ ‖f‖ ∧ diff p φ (S f) = f := by
  have m : ∀ n f, ‖b n * f‖ ≤ ‖f‖ := fun n f => (norm_mul_le_of_le (((b n).norm_le zero_le_one).2 (l n)) le_rfl).trans (one_mul _).le
  refine (exists_sum (fun n => (ContinuousLinearMap.mul ℂ_[p] _ (b (n + 1))).comp (diff p φ ^ n)) 1
    (fun n f => (m _ _).trans ((pow_le (diff_le p φ) n f).trans (one_mul _).ge)) fun f => squeeze_zero_norm (fun n => m _ _) (tendsto_diff hφ f)).imp
    fun S h f => ⟨(h f).1, (h f).2.trans (one_mul _).le, ContinuousMap.ext fun g => ?_⟩
  have s : ∀ g, HasSum (fun n => b (n + 1) g * (diff p φ ^ n) f g) (S f g) := ContinuousMap.hasSum_apply (h f).1
  refine (telescope ((s (φ * g)).sub (s g)) (v := fun n => -b n (φ * g) * (diff p φ ^ n) f g) (squeeze_zero_norm (fun n =>
    (norm_mul_le_of_le ((norm_neg _).trans_le (l _ _)) (ContinuousMap.norm_coe_le_norm _ g)).trans (one_mul _).le) (tendsto_diff hφ f))
    fun n => ?_).trans (by simp [b0])
  rw [pow_succ', ContinuousLinearMap.mul_apply, diff_apply, bs n g]; ring

omit hφ in
theorem exists_binom {a : ℤ_[p]} (ne : a ≠ 0) : ∃ b : ℕ → C(ℤ_[p], ℂ_[p]), (∀ n x, ‖b n x‖ ≤ 1) ∧ (∀ x, b 0 x = -1) ∧
    ∀ n x, b (n + 1) x = b n (a + x) + b (n + 1) (a + x) := by
  obtain ⟨y, c, e⟩ : ∃ y : ℤ_[p] → ℤ_[p], Continuous y ∧ ∀ x, y x = y (a + x) + 1 := by
    obtain ⟨r, r1, r2⟩ : ∃ r : ℚ_[p] → ℚ_[p], (∀ z, r z ∈ Metric.closedBall z 1) ∧ ∀ z, ∀ w ∈ Metric.closedBall z 1, r w = r z :=
      ⟨fun z => Classical.epsilon (· ∈ Metric.closedBall z 1), fun z => Classical.epsilon_spec (p := (· ∈ Metric.closedBall z 1)) ⟨z, by simp⟩,
        fun z w h => by simp only [closedBall_eq_of_mem h]⟩
    have c : Continuous r := ((IsLocallyConstant.iff_eventually_eq r).2 fun z =>
      eventually_of_mem (Metric.closedBall_mem_nhds z one_pos) (r2 z)).continuous
    refine ⟨fun x => ⟨r (x / a) - x / a, mem_closedBall_iff_norm.1 (r1 _)⟩,
      ((c.sub continuous_id).comp (continuous_subtype_val.div_const (a : ℚ_[p]))).subtype_mk _, fun x => PadicInt.ext ?_⟩
    change r (x / a) - x / a = r ((a + x) / a) - (a + x) / a + 1
    rw [add_div, div_self (PadicInt.coe_ne_zero.2 ne), r2 (x / a) (1 + x / a) (by simp)]; ring
  refine ⟨fun n => ⟨fun x => -algebraMap ℚ_[p] ℂ_[p] (Ring.choose (y x) n : ℤ_[p]),
    ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp ((PadicInt.continuous_choose n).comp c).subtype_val).neg⟩, fun n x => ?_, by simp, fun n x => ?_⟩
  · exact ((norm_neg _).trans (norm_algebraMap' _ _)).trans_le (PadicInt.norm_le_one _)
  · simp only [ContinuousMap.coe_mk, e x, Ring.choose_succ_succ, PadicInt.coe_add, map_add, neg_add]

end ArtinSoluble.L.Multivectors.Div
