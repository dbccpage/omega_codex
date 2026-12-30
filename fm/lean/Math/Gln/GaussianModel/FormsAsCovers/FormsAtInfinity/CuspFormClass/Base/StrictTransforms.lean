import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.LatticeTubes

namespace FormsAsCovers.Infinity.True.Base

open Grand Grand.Limit NumberField FormsAsCovers.Graph Pole Real Filter
open scoped ContDiff

variable {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {Q : Type} [Divisors Q] {c : Q → Chain n} {ψ χ : ℝ → ℝ} {V W : Q → ℝ} {M₁ : ℝ}

structure IsStrict (c : Q → Chain n) (ψ : ℝ → ℝ) (N d : ℕ) (M₁ : ℝ) (W : Q → ℝ) : Prop where
  concave : IsConvex (-W)
  base : W.FactorsThrough c
  order : ∃ M ≥ 0, ∀ q, IsOrder (c q) ψ M (4 * W q + (M * (c q).mirror.z + (M + M₁) * (c q).z + (c q).zp N + (c q).zp d))

theorem mirror_le {c : Chain n} (h : IsQuaternion c) (near : |spot c| ≤ 1 / 5) : c.mirror.z ≤ 2 * c.z := by
  have z := h.2.choose_spec.z_pos
  refine (div_le_iff₀ z).1 ?_
  calc _ ≤ exp (spot c) := (le_mul_of_one_le_right (div_nonneg c.mirror.z_nonneg z.le) (le_add_of_nonneg_right (sq_nonneg _))).trans (le_exp_log _)
    _ ≤ _ := by grw [le_of_abs_le near, exp_bound_div_one_sub_of_interval] <;> norm_num

namespace IsStrict

variable (h : IsStrict c ψ N d M₁ W)
include h

theorem isDivisor : IsDivisor W := h.concave.isDivisor.neg.congr (by simp)

theorem hasSum {q} (z : IsFinite (c q)) : HasSum (fun σ => graph (c q) σ * ψ σ) (4 * W q + ((c q).zp N + (c q).zp d)) := by
  simpa [z.1, z.2] using (h.order.choose_spec.2 q).1 z

theorem pole : ∃ M ≥ 0, ∀ q, IsQuaternion (c q) → 4 * W q + M₁ * (c q).z ≤ depth (c q) * ψ (spot (c q)) ∧
    depth (c q) * ψ (spot (c q)) ≤ 4 * W q + M₁ * (c q).z + M * ((c q).z + (c q).mirror.z) := by
  obtain ⟨M, p, o⟩ := h.order
  refine ⟨2 * M, by positivity, fun q a => ?_⟩
  have := abs_le.1 ((o q).2 a)
  simp only [Chain.zp_eq_zero_of_z_pos _ a.2.choose_spec.z_pos] at this
  constructor <;> linarith [this.1, this.2]

theorem isUnder [RankOne n] [IsGauss (Fld n)] (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1) {q} (fixed : (c q).IsFixed) :
    IsUnder (c q) (4 * W q + (M₁ * (c q).z + (c q).zp N + (c q).zp d)) := by
  obtain ⟨M, -, o⟩ := h.order
  refine (o q).isUnder fixed (fun σ => ?_) (by linarith)
  split_ifs with l; exacts [one σ, (not_not.1 (mt (near σ) l)).le]

end IsStrict

variable [RankOne n] [IsGauss (Fld n)] (two : n = 2) (k : IsChains c)
include two k

theorem exists_order (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ) :
    ∃ B : Q → ℝ, IsConvex (-B) ∧ B.FactorsThrough c ∧ ∃ M ≥ 0, ∀ q, IsOrder (c q) ψ M (B q) := by
  obtain ⟨M, pM, band⟩ := ((eventually_ge_atTop 0).and (Pole.exists_convex_equation_isOrder two k smooth.neg compact.neg)).exists
  obtain ⟨H, convex, -, base, order⟩ := band 0
  exact ⟨-H, by simpa, fun _ _ e => congrArg Neg.neg (base e), M, pM, fun q => by simpa using (order q).mul (-1)⟩

variable (N d) in
theorem exists_strict (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ) (p : 0 ≤ M₁) {R} (pR : 0 ≤ R) : ∃ W, IsStrict c ψ N d M₁ W ∧
    ∀ q, IsQuaternion (c q) → 4 * W q + M₁ * (c q).z + R * ((c q).z + (c q).mirror.z) ≤ depth (c q) * ψ (spot (c q)) := by
  obtain ⟨B, convex, base, M, pM, order⟩ := exists_order two k smooth compact
  have U : Tests.Flat.IsUnits c := ⟨k.2, k.3⟩
  have cz : IsConvex fun q => (c q).mirror.z := (((IsConvex.of_unit (neg_mem (U.unit _))).max .zero).const_mul (inv_pos.2 (log_pos one_lt_two)).le).congr
    fun p => by rw [Chain.z, Chain.anomaly, Chain.mirror_G, div_eq_inv_mul]; rfl
  refine ⟨fun q => (B q - (M + R) * (c q).mirror.z - (M + R + M₁) * (c q).z - (c q).zp N - (c q).zp d) / 4,
    ⟨(((((convex.add (cz.const_mul (add_nonneg pM pR))).add ((Near.Copy.convex_z U).const_mul (add_nonneg (add_nonneg pM pR) p))).add (U.isConvex_zp₂ N)).add
      (U.isConvex_zp₂ d)).const_mul (show (0 : ℝ) ≤ 4⁻¹ by simp)).congr fun p => by dsimp; ring, fun _ _ e => by simp only [base e, e], M + R, by positivity,
      fun q => by convert (order q).mono (le_add_of_nonneg_right pR) using 1; ring⟩, fun q a => ?_⟩
  linarith [le_of_abs_le ((order q).2 a), (c q).fibreWeight_nonneg N, (c q).fibreWeight_nonneg d]

theorem IsStrict.exists_inside (h : IsStrict c ψ N d M₁ W) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ) (p : 0 ≤ M₁) (le : χ ≤ ψ) :
    ∃ V, IsStrict c χ N d (M₁ + 4) V ∧ ∀ q, V q + (c q).z ≤ W q := by
  obtain ⟨R, pR, pole⟩ := h.pole
  obtain ⟨V, s, low⟩ := exists_strict N d two k smooth compact (M₁ := M₁ + 4) (by positivity) pR
  refine ⟨fun q => min (V q) (W q - (c q).z), ⟨(s.concave.max (h.concave.add (Near.Copy.convex_z ⟨k.2, k.3⟩))).congr fun q => by dsimp; grind,
    fun _ _ e => by simp only [s.base e, h.base e, e], s.order.imp fun M => .imp_right fun o q => ⟨fun z => ?_, fun a => ?_⟩⟩, fun q => by grind⟩
  · rw [min_eq_left (by linarith [z.1, hasSum_le (fun σ => mul_le_mul_of_nonneg_left (le σ) (graph_nonneg ..)) (s.hasSum z) (h.hasSum z)])]
    exact (o q).1 z
  rw [min_eq_left (by linarith [low q a, (pole q a).2, mul_le_mul_of_nonneg_left (le (spot (c q))) (depth_nonneg (c q))])]
  exact (o q).2 a

theorem exists_wide : ∃ τ, IsDivisor τ ∧ τ.FactorsThrough c ∧ ∀ q, IsQuaternion (c q) → |spot (c q)| ≤ 1 / 5 → depth (c q) ≤ τ q := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1 / 5, 1, by norm_num, by norm_num⟩
  obtain ⟨B, convex, base, M, pM, order⟩ := exists_order two k ψ.contDiff ψ.hasCompactSupport
  refine ⟨_, ((Near.Copy.convex_z ⟨k.2, k.3⟩).isDivisor.const_mul (3 * M)).sub convex.isDivisor, fun _ _ e => by simp [base e, e], fun q a near => ?_⟩
  have := (abs_le.1 ((order q).2 a)).1
  rw [ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 near)] at this
  dsimp; nlinarith [mirror_le a near]

end FormsAsCovers.Infinity.True.Base
