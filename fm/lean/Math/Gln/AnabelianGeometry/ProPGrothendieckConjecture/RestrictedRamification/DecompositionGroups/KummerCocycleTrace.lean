import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.UnitTrace

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
open Finset Filter
variable {p : ℕ} [Fact p.Prime]
theorem eq_zero_of_norm_div_pow_le_one {x : ℚ_[p]} (h : ∀ n, ‖x / p ^ n‖ ≤ 1) : x = 0 := norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))) fun n => by
  have := h n
  rwa [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) n)] at this)
theorem exists_ne_zero_norm_mul_le_one_of_continuous {X : Type} [TopologicalSpace X] [CompactSpace X] {c : X → ℚ_[p]} (h : Continuous c) : ∃ r : ℚ_[p], r ≠ 0 ∧ ∀ x, ‖r * c x‖ ≤ 1 := by
  obtain ⟨b, e⟩ := (isCompact_range h).isBounded.exists_norm_le
  obtain ⟨r, w⟩ := NormedField.exists_lt_norm ℚ_[p] (max b 0)
  have r0 := (le_max_right _ _).trans_lt w
  exact ⟨r⁻¹, inv_ne_zero (norm_pos_iff.1 r0), fun x => by rw [norm_mul, norm_inv, inv_mul_le_one₀ r0]; exact (e _ ⟨x, rfl⟩).trans ((le_max_left _ _).trans w.le)⟩
variable {K M : Type} [Field K] [Field M] [Algebra K M] {χ : (M ≃ₐ[K] M) →* ℤ_[p]ˣ} (e : Multiplicative ℚ_[p] →* Mˣ) {V : Subgroup (M ≃ₐ[K] M)}
def IsKummerCocycleOfRoot (n : ℕ) (a : M) (c : V → ℚ_[p]) : Prop := ∃ b, b ^ p ^ n = a ∧ ∀ u : V, u.1 b = e (ofAdd (c u / p ^ n)) * b
variable {e} {n : ℕ}
theorem IsKummerCocycleOfRoot.mul {a a'} {c c' : V → ℚ_[p]} (h : IsKummerCocycleOfRoot e n a c) (h' : IsKummerCocycleOfRoot e n a' c') : IsKummerCocycleOfRoot e n (a * a') (c + c') := by
  obtain ⟨b, rfl, x⟩ := h
  obtain ⟨b', rfl, y⟩ := h'
  exact ⟨b * b', mul_pow _ _ _, fun u => by simp only [map_mul, x, y, Pi.add_apply, add_div, ofAdd_add, Units.val_mul]; ring⟩
theorem IsKummerCocycleOfRoot.zp {a} {c : V → ℚ_[p]} (h : IsKummerCocycleOfRoot e n a c) (k : ℤ) : IsKummerCocycleOfRoot e n (a ^ k) ((k : ℚ_[p]) • c) := by
  obtain ⟨b, rfl, x⟩ := h
  exact ⟨b ^ k, by rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm], fun u => by
    rw [map_zpow₀, x, mul_zpow, Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← zsmul_eq_mul, ofAdd_zsmul, map_zpow, Units.val_zpow_eq_zpow_val]⟩
theorem IsKummerCocycleOfRoot.pr {ι : Type} [Fintype ι] {a : ι → M} {c : ι → V → ℚ_[p]} (h : ∀ i, IsKummerCocycleOfRoot e n (a i) (c i)) (k : ι → ℤ) : IsKummerCocycleOfRoot e n (∏ i, a i ^ k i) (∑ i, (k i : ℚ_[p]) • c i) := by
  classical
  refine Finset.induction_on univ ⟨1, by simp, by simp⟩ fun i s x y => ?_
  rw [prod_insert x, sum_insert x]
  exact ((h i).zp _).mul y
variable (e1 : ∀ x, e (ofAdd x) = 1 ↔ ‖x‖ ≤ 1) (e2 : ∀ z : M, ∀ n, z ^ p ^ n = 1 → ∃ x, z = e (ofAdd x)) (e3 : ∀ (g : M ≃ₐ[K] M) x, g (e (ofAdd x)) = e (ofAdd ((χ g : ℤ_[p]) * x)))
include e1
theorem apply_ofAdd_eq_iff_norm_sub_le_one {x y : ℚ_[p]} : (e (ofAdd x) : M) = e (ofAdd y) ↔ ‖x - y‖ ≤ 1 := by rw [← e1, ofAdd_sub, map_div, div_eq_one, Units.val_inj]
include e2 e3
theorem IsKummerCocycleOfRoot.un {a} (a0 : a ≠ 0) {c c' : V → ℚ_[p]} (h : IsKummerCocycleOfRoot e n a c) (h' : IsKummerCocycleOfRoot e n a c') (u v : V) : ‖((((χ v : ℤ_[p]) : ℚ_[p]) - 1) * (c - c') u - (c - c') v * ((χ u : ℤ_[p]) - 1)) / p ^ n‖ ≤ 1 := by
  obtain ⟨b, x, y⟩ := h.mul (h'.zp (-1))
  obtain ⟨t, rfl⟩ := e2 b n (by simpa [a0] using x)
  have : ∀ u v : V, ‖(((χ v : ℤ_[p]) : ℚ_[p]) - 1) * ((χ u : ℤ_[p]) * t - ((c - c') u / p ^ n + t))‖ ≤ 1 := fun u v => by
    rw [norm_mul]
    exact mul_le_one₀ ((χ v : ℤ_[p]) - 1).2 (norm_nonneg _) ((apply_ofAdd_eq_iff_norm_sub_le_one e1).1 (by simpa [e3, sub_eq_add_neg] using y u))
  refine le_of_eq_of_le (congrArg _ ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (this v u) ((norm_neg _).trans_le (this u v))))
  ring
theorem exists_isKummerCocycleOfRoot [Algebra.IsAlgebraic K M] {b : ℕ → M} (b0 : b 0 ≠ 0) (h : ∀ n, b (n + 1) ^ p = b n) (f : ∀ u : V, u.1 (b 0) = b 0) : ∃ c : ContinuousTwistedCocycles₂ χ V, ∀ n, IsKummerCocycleOfRoot e n (b 0) c.1 := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have r : ∀ n, b n ^ p ^ n = b 0 := fun n => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ', pow_mul, h, i]
  have z : ∀ n, b n ≠ 0 := fun n w => b0 (by rw [← r n, w, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)])
  choose c hc using fun u : V => show ∃ x, ∀ n, u.1 (b n) = e (ofAdd (x / p ^ n)) * b n by
    choose t ht using fun n => e2 (u.1 (b n) / b n) n (by rw [div_pow, ← map_pow, r, f, div_self b0])
    have q : ∀ n, {x | u.1 (b n) = e (ofAdd (x / p ^ n)) * b n} = {x | ‖t n - x / p ^ n‖ ≤ 1} := fun n => Set.ext fun x => by rw [Set.mem_ofPred_eq, ← div_eq_iff (z n), ht, apply_ofAdd_eq_iff_norm_sub_le_one e1]; rfl
    refine (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {x | u.1 (b n) = e (ofAdd (x / p ^ n)) * b n}) (fun n x w => ?_) (fun n => ⟨t n * p ^ n, by simp [q, p0]⟩) ?_ fun n => ?_).imp fun x => Set.mem_iInter.1
    · rw [Set.mem_ofPred_eq, ← h, map_pow, show u.1 _ = _ from w, mul_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, pow_succ', ← mul_div_assoc, mul_div_mul_left _ _ p0]
    · rw [q]
      simpa [Metric.closedBall, dist_eq_norm, norm_sub_rev] using isCompact_closedBall (t 0) 1
    · exact q n ▸ isClosed_le (by fun_prop) continuous_const
  refine ⟨⟨c, Submodule.subset_span ⟨continuous_iff_continuousAt.2 fun u => Metric.tendsto_nhds.2 fun ε o => ?_, fun u v => sub_eq_zero.1 (eq_zero_of_norm_div_pow_le_one fun n => ?_)⟩⟩, fun n => ⟨b n, r n, fun u => hc u n⟩⟩
  · obtain ⟨n, w⟩ := exists_pow_lt_of_lt_one o (Padic.norm_p_lt_one (p := p))
    refine ((continuous_subtype_val.tendsto u).eventually (eventually_algEquiv_apply_eq₃ u.1 (b n))).mono fun v x => lt_of_le_of_lt ?_ w
    rw [hc, hc, mul_left_inj' (z n), apply_ofAdd_eq_iff_norm_sub_le_one e1, ← sub_div, norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 p0) n)] at x
    rwa [dist_eq_norm]
  rw [sub_div, ← apply_ofAdd_eq_iff_norm_sub_le_one e1, ← mul_left_inj' (z n), ← hc, Subgroup.coe_mul, AlgEquiv.mul_apply, hc, map_mul, e3, hc, add_div, ofAdd_add, map_mul e, Units.val_mul, mul_div_assoc]
  ring
theorem character_mul_trace_conj_eq_sub_one (cχ : Continuous χ) [V.Normal] [CompactSpace V] {v : V} (v1 : χ v ≠ 1) {ι : Type} [Fintype ι] {a : ι → M} (a0 : ∀ i, a i ≠ 0) (af : ∀ i (u : V), u.1 (a i) = a i) {κ : ι → ContinuousTwistedCocycles₂ χ V} (hκ : ∀ i n, IsKummerCocycleOfRoot e n (a i) (κ i).1) {N : ℕ} (N0 : N ≠ 0)
    (li : ∀ n (k : ι → ℕ) y, (∀ u : V, u.1 y = y) → y ^ p ^ n = ∏ i, a i ^ k i → ∀ i, p ^ n ∣ N * k i)
    (sp : ∀ c : V → ℚ_[p], Continuous c → (∀ u v, c (u * v) = c u + (χ u : ℤ_[p]) * c v) → (∀ u, ‖c u‖ ≤ 1) → ∀ n, ∃ k : ι → ℤ, IsKummerCocycleOfRoot e n (∏ i, a i ^ k i) ((N * N : ℚ_[p]) • c))
    (g : M ≃ₐ[K] M) {C : ι → ι → ℤ} (hC : ∀ i, g (a i) ^ N = ∏ j, a j ^ C i j) (tr : ∑ i, C i i = -N) (A : Module.End ℚ_[p] (ContinuousTwistedCocycles₂ χ V)) (hA : ∀ c (v v' : V), v.1 = g * v' * g⁻¹ → (A c).1 v = c.1 v') :
    (χ g : ℤ_[p]) * LinearMap.trace _ _ A = (χ g : ℤ_[p]) - 1 := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have n0 : (N : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 N0
  have x0 : ((χ v : ℤ_[p]) : ℚ_[p]) - 1 ≠ 0 := fun w => v1 (Units.ext (Subtype.ext (sub_eq_zero.1 w)))
  have z : ∀ k : ι → ℤ, ∏ i, a i ^ k i ≠ 0 := fun k => prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (a0 i)
  let δ : ContinuousTwistedCocycles₂ χ V := ⟨fun u => (χ u : ℤ_[p]) - 1, Submodule.subset_span ⟨by fun_prop, fun u v => by simp; ring⟩⟩
  replace hA : ∀ c u, (A c).1 u = c.1 (MulAut.conjNormal g⁻¹ u) := fun c u => hA c _ _ (by simp [mul_assoc])
  have := mul_trace_eq_add_sum_diag_of_basis δ κ (((χ g : ℤ_[p]) : ℚ_[p]) • A) (χ g : ℤ_[p]) N (fun i j => C i j) (fun s t h => ?_) (fun _ c _ => ?_) (Subtype.ext (funext fun u => by simp [hA, δ])) fun i => ?_
  · rw [← Int.cast_sum, tr, map_smul] at this
    exact mul_left_cancel₀ n0 (this.trans (by push_cast; ring))
  · replace h : ∀ u : V, s * ((χ u : ℤ_[p]) - 1) + ∑ i, t i * (κ i).1 u = 0 := fun u => by simpa [δ] using congrArg (·.1 u) h
    let _ : TopologicalSpace (Option ι) := ⊥
    obtain ⟨r, r0, b⟩ := exists_ne_zero_norm_mul_le_one_of_continuous (c := fun o : Option ι => o.elim s t) continuous_bot
    suffices t = 0 from ⟨by simpa [this, x0] using h v, this⟩
    refine funext fun i => (mul_eq_zero.1 (eq_zero_of_norm_div_pow_le_one (x := (N : ℚ_[p]) * r * t i) fun n => ?_)).resolve_left (mul_ne_zero n0 r0)
    choose w hw using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec n ⟨_, b (some i)⟩)
    generalize hk : (fun i => PadicInt.appr ⟨_, b (some i)⟩ n) = k
    replace hw : ∀ i, r * t i = k i + p ^ n * w i := fun i => (congrArg Subtype.val (sub_eq_iff_eq_add'.1 (hw i))).trans ((PadicInt.coe_add _ _).trans (by rw [← hk, PadicInt.coe_mul, PadicInt.coe_pow]; rfl))
    obtain ⟨y, y1, y2⟩ := IsKummerCocycleOfRoot.pr (fun i => hκ i n) fun i => k i
    have k1 : ∀ i u, ‖w i * (κ i).1 u‖ ≤ 1 := fun i u => by
      obtain ⟨b, x, x'⟩ := hκ i 0
      rw [norm_mul]
      exact mul_le_one₀ (w i).2 (norm_nonneg _) ((e1 _).1 (by simpa [show b = a i by simpa using x, af, a0] using x' u))
    obtain ⟨j, d⟩ := li n k (e (ofAdd (r * s / p ^ n)) * y) (fun u => by
      rw [map_mul, e3, y2, ← mul_assoc, ← Units.val_mul, ← map_mul e, ← ofAdd_add, (apply_ofAdd_eq_iff_norm_sub_le_one e1).2 (le_of_eq_of_le ((congrArg _ ?_).trans (norm_neg _)) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := univ) zero_le_one fun i _ => k1 i u))]
      have := congrArg (r * ·) (h u)
      simp only [mul_add, mul_sum, ← mul_assoc, hw, add_mul, sum_add_distrib, mul_zero] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast, mul_assoc, ← mul_sum] at this ⊢
      field_simp
      linear_combination this) (by
      rw [mul_pow, y1, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ (pow_ne_zero _ p0), (e1 (r * s)).2 (b none)]; simp) i
    refine le_of_eq_of_le (congrArg _ ?_) (j + N * w i).2
    have := congrArg (Nat.cast (R := ℚ_[p])) d
    push_cast at this ⊢
    field_simp
    linear_combination N * hw i + this
  · generalize hW : Submodule.span ℚ_[p] (Set.range fun o : Option ι => o.elim δ κ) = W
    have m : ∀ o : Option ι, (o.elim δ κ).1 ∈ W.map (ContinuousTwistedCocycles₂ χ V).subtype := fun o => ⟨_, hW ▸ Submodule.subset_span ⟨o, rfl⟩, rfl⟩
    have : FiniteDimensional ℚ_[p] W := hW ▸ FiniteDimensional.span_of_finite _ (Set.finite_range _)
    refine (Submodule.comap_map_eq_of_injective (ContinuousTwistedCocycles₂ χ V).subtype_injective W).le ((Submodule.span_le (p := W.map (ContinuousTwistedCocycles₂ χ V).subtype)).2 ?_ c.2)
    rintro c ⟨x, y⟩
    obtain ⟨r, r0, b⟩ := exists_ne_zero_norm_mul_le_one_of_continuous x
    choose k hk using sp (r • c) (x.const_smul r) (fun u v => by simp [y]; ring) b
    refine (Submodule.smul_mem_iff _ (mul_ne_zero x0 (mul_ne_zero (mul_ne_zero n0 n0) r0))).1 ((Submodule.closed_of_finiteDimensional _).mem_of_tendsto (b := atTop) (tendsto_pi_nhds.2 fun u => ?_) (.of_forall fun n =>
      add_mem (Submodule.smul_mem _ (((χ v : ℤ_[p]) : ℚ_[p]) - 1) (sum_mem fun i (_ : i ∈ univ) => Submodule.smul_mem _ (k n i : ℚ_[p]) (m (some i)))) (Submodule.smul_mem _ (((N * N : ℚ_[p]) • r • c - ∑ i, (k n i : ℚ_[p]) • (κ i).1) v) (m none))))
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))))
    have := IsKummerCocycleOfRoot.un e1 e2 e3 (z _) (hk n) (IsKummerCocycleOfRoot.pr (fun i => hκ i n) (k n)) u v
    rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 p0) n), ← norm_neg] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Option.elim, δ]
    ring
  have t : ∀ n, IsKummerCocycleOfRoot e n (∏ j, a j ^ C i j) (((N : ℤ) : ℚ_[p]) • (((χ g : ℤ_[p]) : ℚ_[p]) • A (κ i)).1) := fun n => by
    obtain ⟨b, x, y⟩ := hκ i n
    rw [← hC, ← zpow_natCast]
    refine IsKummerCocycleOfRoot.zp ⟨g b, by rw [← map_pow, x], fun u => ?_⟩ _
    have := congrArg g (y (MulAut.conjNormal g⁻¹ u))
    rw [map_mul, e3, ← hA, ← mul_div_assoc] at this
    simpa using this
  refine ⟨(((N : ℤ) : ℚ_[p]) • (((χ g : ℤ_[p]) : ℚ_[p]) • A (κ i)).1 - ∑ j, (C i j : ℚ_[p]) • (κ j).1) v / ((χ v : ℤ_[p]) - 1), Subtype.ext (funext fun u => ?_)⟩
  have := eq_zero_of_norm_div_pow_le_one fun n => IsKummerCocycleOfRoot.un e1 e2 e3 (z _) (t n) (IsKummerCocycleOfRoot.pr (fun i => hκ i n) (C i)) u v
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, δ, Submodule.coe_smul, Submodule.coe_add, Submodule.coe_sum, LinearMap.smul_apply, Int.cast_natCast] at this ⊢
  field_simp
  linear_combination this
end ProPGrothendieck.RestrictedRamification.B
