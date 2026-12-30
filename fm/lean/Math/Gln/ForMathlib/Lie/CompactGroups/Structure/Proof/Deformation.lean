import Gln.ForMathlib.Lie.CompactGroups.Structure.Proof.Defs
import Mathlib

open Filter Topology
open scoped RealInnerProductSpace

namespace Science.CompactGroups

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ L] in
private theorem sum_adj {M : Type*} [AddCommGroup M] [Module ℝ M] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ L)
    (B : L →ₗ[ℝ] L →ₗ[ℝ] M) {S T : L → L} (h : ∀ x y, ⟪S x, y⟫ = ⟪x, T y⟫) :
    ∑ i, B (S (b i)) (b i) = ∑ i, B (b i) (T (b i)) := by
  have e1 (i) : B (S (b i)) (b i) = ∑ j, ⟪b j, S (b i)⟫ • B (b j) (b i) := by
    conv_lhs => rw [← b.sum_repr' (S (b i))]
    simp
  have e2 (i) : B (b i) (T (b i)) = ∑ j, ⟪b j, T (b i)⟫ • B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr' (T (b i))]
    simp
  simp only [e1, e2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [real_inner_comm, h]

variable {br : L →L[ℝ] L →L[ℝ] L} {P : L →L[ℝ] L}

theorem IsCenterlessProjection.eq_zero (hb : IsInvariantBracket br) (h : IsCenterlessProjection br P) {D : L →L[ℝ] L}
    (sym : ∀ x y, ⟪D x, y⟫ = ⟪x, D y⟫) (off : ∀ x, D x = P (D x) + D (P x))
    (der : ∀ x y, D (br (P x) (P y)) = br (D (P x)) (P y) + br (P x) (D (P y)))
    (crit : ∀ n, ∑ i, ⟪D (stdOrthonormalBasis ℝ L i), br n (P (stdOrthonormalBasis ℝ L i)) -
      P (br n (stdOrthonormalBasis ℝ L i))⟫ = 0) : D = 0 := by
  set b := stdOrthonormalBasis ℝ L
  have c1 : ∑ i, br (P (b i)) (D (b i)) = 0 := by
    generalize hn : ∑ i, br (P (b i)) (D (b i)) = n
    have a := crit n
    have e := sum_adj b ((innerₗ L).compl₂ ((br n : L →ₗ[ℝ] L) ∘ₗ (P : L →ₗ[ℝ] L))) sym
    simp only [LinearMap.compl₂_apply, innerₗ_apply_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at e
    have e' : ∑ i, ⟪D (b i), P (br n (b i))⟫ = -∑ i, ⟪D (b i), br n (P (b i))⟫ := by
      rw [e, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← h.symm, real_inner_comm, hb.skew]
    simp only [inner_sub_right, Finset.sum_sub_distrib, e'] at a
    have a' : ∑ i, ⟪D (b i), br n (P (b i))⟫ = 0 := by linarith
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← a']
    conv_lhs => enter [3]; rw [← hn]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm (br n _), hb.anti n, inner_neg_left, hb.skew, neg_neg]
  let B : L →ₗ[ℝ] L →ₗ[ℝ] L := (br.toLinearMap₁₂).compl₁₂ (P : L →ₗ[ℝ] L) (D : L →ₗ[ℝ] L)
  have hB (u v) : B u v = br (P u) (D v) := rfl
  have c2 : ∑ i, br (P (b i)) (D (P (b i))) = 0 := by
    have := sum_adj b B h.symm
    simp only [hB, h.idem] at this
    rw [← this, c1]
  have c3 (y x : L) : br (P x) (D (P y)) = 0 := by
    have s := sum_adj b (B.compl₂ (P : L →ₗ[ℝ] L)) (S := fun x => br (P y) (P x)) (T := fun x => -br (P y) (P x))
      fun u v => by rw [← h.closed, h.symm, hb.skew, inner_neg_right, h.symm, h.closed]
    simp only [LinearMap.compl₂_apply, hB, ContinuousLinearMap.coe_coe, h.closed, map_neg, Finset.sum_neg_distrib] at s
    have t := congrArg (br (P y)) c2
    simp only [map_sum, map_zero, hb.jacobi (P y), Finset.sum_add_distrib, s] at t
    have u : ∑ i, br (P (b i)) (br (D (P y)) (P (b i))) = 0 := by
      simp only [der, map_add, Finset.sum_add_distrib] at t
      rwa [neg_add_rev, add_right_comm, neg_add_cancel, zero_add, neg_eq_zero] at t
    have v : ∑ i, ‖br (P (b i)) (D (P y))‖ ^ 2 = 0 := by
      have := congrArg (fun z => ⟪z, D (P y)⟫) u
      simp only [sum_inner, inner_zero_left] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hb.skew, hb.anti (D (P y)), inner_neg_left, neg_neg, real_inner_self_eq_norm_sq]
    have w (i) : br (P (b i)) (D (P y)) = 0 := by
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 v i (Finset.mem_univ i)
    rw [← b.sum_repr x]
    simp [w]
  have c4 (w : L) : P (D w) = 0 := h.center _ (h.idem _) fun y => by
    have k (z : L) : ⟪br (P (D w)) (P y), P z⟫ = 0 := by
      rw [hb.anti, inner_neg_left, hb.skew, neg_neg, h.symm, h.closed, sym, der, c3, hb.anti, c3]
      simp
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    conv_lhs => enter [3]; rw [← h.closed]
    exact k _
  ext1 x
  have c5 : D (P x) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), sym, h.symm, c4, inner_zero_right]
  rw [off, c4, c5, add_zero]
  rfl

omit [FiniteDimensional ℝ L] in
private theorem IsCenterlessProjection.norm_le (h : IsCenterlessProjection br P) : ‖P‖ ≤ 1 :=
    P.opNorm_le_bound zero_le_one fun x => by
  have a : ‖P x‖ ^ 2 ≤ ‖x‖ * ‖P x‖ := by
    rw [← real_inner_self_eq_norm_sq, h.symm, h.idem]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg (P x)).eq_or_lt with e | e
  · rw [← e]; positivity
  · nlinarith

theorem isCompact_isCenterlessProjection {C : ℝ} (bd : ∀ P, IsCenterlessProjection br P →
    ∀ x, ∀ ε > 0, (∀ y, ‖br (P x) (P y)‖ ≤ ε * ‖P y‖) → ‖P x‖ ≤ C * ε) :
    IsCompact {P | IsCenterlessProjection br P} := by
  refine Metric.isCompact_of_isClosed_isBounded (isSeqClosed_iff_isClosed.1 fun u P hu lim => ?_)
    (Metric.isBounded_closedBall.subset fun P (h : IsCenterlessProjection br P) => mem_closedBall_zero_iff.2 h.norm_le)
  have ap {f : ℕ → L} {x : L} (hf : Tendsto f atTop (𝓝 x)) : Tendsto (fun m => u m (f m)) atTop (𝓝 (P x)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (P, x)).comp (lim.prodMk_nhds hf)
  have ab {f g : ℕ → L} {x y : L} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
      Tendsto (fun m => br (f m) (g m)) atTop (𝓝 (br x y)) :=
    (br.continuous₂.tendsto (x, y)).comp (hf.prodMk_nhds hg)
  have a0 (x) := ap (tendsto_const_nhds (x := x))
  refine ⟨fun x y => tendsto_nhds_unique ((a0 x).inner tendsto_const_nhds)
      ((tendsto_const_nhds.inner (a0 y)).congr fun m => ((hu m).symm x y).symm),
    fun x => tendsto_nhds_unique (ap (a0 x)) ((a0 x).congr fun m => ((hu m).idem x).symm),
    fun x y => tendsto_nhds_unique (ap (ab (a0 x) (a0 y))) ((ab (a0 x) (a0 y)).congr fun m => ((hu m).closed x y).symm),
    fun z hz h => ?_⟩
  have t : Tendsto (fun m => 2 * ‖br‖ * ‖u m - P‖ * ‖z‖) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 lim).const_mul (2 * ‖br‖)).mul_const ‖z‖
  have key (ε : ℝ) (hε : 0 < ε) : ‖z‖ ≤ C * ε := by
    refine le_of_tendsto (by simpa only [hz] using (a0 z).norm)
      ((t.eventually (gt_mem_nhds hε)).mono fun m hm => bd _ (hu m) z ε hε fun y => ?_)
    generalize hw : u m y = w
    have e : br (u m z) w = br ((u m - P) z) w + br z ((u m - P) w) := by
      simp [hz, h, ← hw, (hu m).idem]
    rw [e]
    have b1 := (br.le_opNorm₂ ((u m - P) z) w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((u m - P).le_opNorm z) br.opNorm_nonneg) (norm_nonneg w))
    have b2 := (br.le_opNorm₂ z ((u m - P) w)).trans
      (mul_le_mul_of_nonneg_left ((u m - P).le_opNorm w) (by positivity))
    nlinarith [norm_add_le (br ((u m - P) z) w) (br z ((u m - P) w)), norm_nonneg w]
  refine norm_le_zero_iff.1 (ge_of_tendsto (f := fun ε : ℝ => C * ε) (x := 𝓝[>] 0) ?_
    (eventually_nhdsWithin_of_forall key))
  simpa using ((continuous_const_mul C).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

end Science.CompactGroups
