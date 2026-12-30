import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open Filter Matrix IsUltrametricDist
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem iteratedDifference_comp_mulAut {Q A : Type} [Group Q] [Sub A] (k : MulAut Q) (f : Q → A) (l : List Q) : IteratedDifference₂ l (f ∘ k) = IteratedDifference₂ (l.map k) f ∘ k := by
  induction l with
  | nil => rfl
  | cons x l i => funext y; simp [IteratedDifference₂, i]
theorem iteratedDifference_comp_of_map_sub {Q A B : Type} [Mul Q] [Sub A] [Sub B] (g : A → B) (h : ∀ a b, g (a - b) = g a - g b) (f : Q → A) (l : List Q) : IteratedDifference₂ l (g ∘ f) = g ∘ IteratedDifference₂ l f := by
  induction l with
  | nil => rfl
  | cons x l i => funext y; simp [IteratedDifference₂, i, h]
theorem continuous_kappa_apply₅ (e : X.E) : Continuous (X.κ e) := X.con.2.2.comp (Continuous.prodMk_right e)
theorem action_mem_layerSubgroup {c m q} (h : q ∈ PolynomialFunctionStabilizer X c m) (e : X.E) : X.κ e q ∈ PolynomialFunctionStabilizer X c m := fun f a b y => by
  have := h (f ∘ X.κ e) (a.comp_continuous (continuous_kappa_apply₅ e)) (fun l u => by rw [iteratedDifference_comp_mulAut, b _ (by simpa using u)]; rfl) ((X.κ e).symm y)
  simpa using this
theorem degreeBelow_comp_action {c} {f : X.F} (h : IsKilledByAugmentationPower ⊤ c f) (e : X.E) : IsKilledByAugmentationPower ⊤ c (f ∘ X.κ e) :=
  ⟨h.1.comp (continuous_kappa_apply₅ e), fun l u _ => by rw [iteratedDifference_comp_mulAut, h.2 _ (by simpa using u) (by simp)]; rfl⟩
theorem action_pow_pow_sub_norm_bound (an : LogarithmConvergenceBounds) {O : Subgroup X.Q} (o : IsOpen (O : Set X.Q)) {c f} (h : IsKilledByAugmentationPower O c f) (e : X.E) : Continuous (ActionLogarithm e f) ∧
    (∀ η > 0, ∀ᶠ k in atTop, ∀ q, ‖((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q) - ActionLogarithm e f q‖ ≤ η) ∧
    ∃ B ≥ 0, ∀ᶠ k in atTop, ∀ q, ‖f (X.κ (e ^ p ^ k) q) - f q‖ ≤ B * (p : ℝ)⁻¹ ^ k := by
  obtain ⟨M, δ, a, b⟩ := mem_evS_of_polynomialOnSubgroup an o h
  obtain ⟨_, _, C, d⟩ := (an p X).1 δ a
  obtain ⟨d1, d2⟩ := d e M f b
  have t : ∀ η > 0, ∀ᶠ k in atTop, ∀ q, ‖((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q) - ActionLogarithm e f q‖ ≤ η := fun η n =>
    (Metric.tendstoUniformly_iff.1 d2 η n).mono fun k s q => by rw [← dist_eq_norm, dist_comm]; exact (s q).le
  refine ⟨d1.1, t, 1 + C * M, add_nonneg zero_le_one (ev_nn d1), (t 1 one_pos).mono fun k s q => ?_⟩
  have n : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p
  have u := (norm_le_norm_sub_add _ _).trans (add_le_add (s q) (show ‖ActionLogarithm e f q‖ ≤ C * M by simpa [IteratedDifference₂] using d1.2 [] q))
  have : (0 : ℝ) < (p : ℝ)⁻¹ ^ k := pow_pos (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) _
  rwa [norm_mul, norm_inv, norm_pow, n, inv_mul_le_iff₀' this] at u
theorem eventually_mul_inv_pow_lt (B : ℝ) {η : ℝ} (h : 0 < η) : ∀ᶠ k : ℕ in atTop, B * (p : ℝ)⁻¹ ^ k < η := by
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ this)).const_mul B
  exact this.eventually_lt_const (by simpa using h)
theorem exists_inv_mul_action_pow_pow_mem (an : LogarithmConvergenceBounds) (N : OpenNormalSubgroup X.Q) (e : X.E) : ∃ k, ∀ x, x⁻¹ * X.κ (e ^ p ^ k) x ∈ N := by
  classical
  have : Finite (X.Q ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have : DiscreteTopology (X.Q ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have : ∀ z : X.Q ⧸ N.toSubgroup, ∀ᶠ k in atTop, ∀ x : X.Q, x = z → X.κ (e ^ p ^ k) x = z := fun z => by
    have a : IsKilledByAugmentationPower N.toSubgroup 1 fun x : X.Q => if x = z then (1 : ℂ_[p]) else 0 := by
      refine ⟨(continuous_of_discreteTopology (f := fun w => if w = z then (1 : ℂ_[p]) else 0)).comp QuotientGroup.continuous_mk, ?_⟩
      rintro (_ | ⟨x, _ | _⟩) u v <;> simp at u
      funext y
      simp [IteratedDifference₂, (QuotientGroup.eq_one_iff x).2 (v x (by simp))]
    obtain ⟨B, -, b⟩ := (action_pow_pow_sub_norm_bound an N.isOpen a e).2.2
    filter_upwards [b, eventually_mul_inv_pow_lt (p := p) B one_pos] with k s t x u
    by_contra v
    have := (s x).trans_lt t
    rw [if_neg v, if_pos u] at this
    simp at this
  obtain ⟨k, hk⟩ := (eventually_all.2 this).exists
  exact ⟨k, fun x => QuotientGroup.eq.1 (hk _ x rfl).symm⟩
theorem toZModPow_eq_iff_norm_sub_le₂ (m : ℕ) (a b : ℤ_[p]) : PadicInt.toZModPow m a = PadicInt.toZModPow m b ↔ ‖a - b‖ ≤ (p : ℝ)⁻¹ ^ m := by
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]; simp
theorem norm_translate_sub_le_of_iteratedDifference_eq_zero {c} (φ : X.Q → ℚ_[p]) (h : Continuous φ) (k : ∀ l, l.length = c → IteratedDifference₂ l φ = 0) : ∃ M, ∀ m, ∀ n ∈ PolynomialFunctionStabilizer X c m, ∀ y, ‖φ (y * n) - φ y‖ ≤ M * (p : ℝ)⁻¹ ^ m := by
  obtain ⟨M, -, hM⟩ := (isCompact_range h).isBounded.exists_pos_norm_le
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℚ_[p] M
  have a0 : 0 < ‖a‖ := ((norm_nonneg _).trans (hM _ ⟨1, rfl⟩)).trans_lt ha
  let g : X.Q → ℤ_[p] := fun y => ⟨a⁻¹ * φ y, by rw [norm_mul, norm_inv, inv_mul_le_one₀ a0]; exact (hM _ ⟨y, rfl⟩).trans ha.le⟩
  have gc : Continuous g := (h.const_mul _).subtype_mk _
  have gd : ∀ l, l.length = c → IteratedDifference₂ l g = 0 := fun l u => funext fun y => Subtype.ext (by
    have a1 := congrFun (iteratedDifference_comp_of_map_sub (A := ℤ_[p]) (fun z => (z : ℚ_[p])) PadicInt.coe_sub g l) y
    have a2 := congrFun (iteratedDifference_comp_of_map_sub (a⁻¹ * ·) (mul_sub _) φ l) y
    rw [k l u] at a2
    exact (a1.symm.trans a2).trans (mul_zero _))
  refine ⟨‖a‖, fun m n u y => ?_⟩
  have : (0 : ℝ) < (p : ℝ)⁻¹ ^ m := pow_pos (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) _
  have lc : IsLocallyConstant (PadicInt.toZModPow (p := p) m) := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    mem_of_superset (Metric.closedBall_mem_nhds x this) fun z s => (toZModPow_eq_iff_norm_sub_le₂ m z x).2 (by simpa [dist_eq_norm] using s)
  have := (toZModPow_eq_iff_norm_sub_le₂ m _ _).1 (u (PadicInt.toZModPow m ∘ g) (lc.comp_continuous gc) (fun l v => by rw [iteratedDifference_comp_of_map_sub _ (map_sub _), gd l v]; funext; simp) y)
  rw [PadicInt.norm_def, PadicInt.coe_sub, ← mul_sub, norm_mul, norm_inv] at this
  exact (inv_mul_le_iff₀ a0).1 this
theorem norm_translate_sub_le_of_degreeBelow (an : LogarithmConvergenceBounds) {c} {f : X.F} (h : IsKilledByAugmentationPower ⊤ c f) : ∃ M, ∀ m, ∀ n ∈ PolynomialFunctionStabilizer X c m, ∀ y, ‖f (y * n) - f y‖ ≤ M * (p : ℝ)⁻¹ ^ m := by
  obtain ⟨d, ρ, φ, t, -, a, b⟩ := ((an p X).2 ⊤ c (by simp)).2.2
  obtain ⟨x, rfl⟩ := a f h
  choose M hM using fun i => norm_translate_sub_le_of_iteratedDifference_eq_zero (c := c) (φ i) (t.2 i).1 fun l u => funext fun y => (algebraMap ℚ_[p] ℂ_[p]).injective (by
    have a1 := congrFun (iteratedDifference_comp_of_map_sub (algebraMap ℚ_[p] ℂ_[p]) (map_sub _) (φ i) l) y
    have a2 := (b (by simp) (Pi.single i 1)).2 l u (by simp)
    rw [show cb φ (Pi.single i 1) = algebraMap ℚ_[p] ℂ_[p] ∘ φ i from funext fun q => by simp [cb, Pi.single_apply, Algebra.algebraMap_eq_smul_one]] at a2
    simpa [a2] using a1.symm)
  refine ⟨∑ i, M i * ‖x i‖, fun m n u y => ?_⟩
  simp only [cb, ← Finset.sum_sub_distrib, ← sub_smul, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul, mul_right_comm]
  gcongr
  exact hM i m n u y
end ProPGrothendieck.SurfaceGroupOuterActions.C
