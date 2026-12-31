import Gln.ForMathlib.Lie.CompactGroups.Structure.Proof.Deformation

open Filter Topology
open scoped RealInnerProductSpace

namespace Science.CompactGroups

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]

variable {br : L →L[ℝ] L →L[ℝ] L} {a : Γ →* (L →L[ℝ] L)} {P : L →L[ℝ] L}

omit [FiniteDimensional ℝ L] [IsTopologicalGroup Γ] [CompactSpace Γ] in
private theorem IsCenterlessProjection.conj (h : IsCenterlessProjection br P) (ha : IsAdjointAction br a) (g : Γ) :
    IsCenterlessProjection br (a g * P * a g⁻¹) := by
  have c (g : Γ) (x) : a g⁻¹ (a g x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  have c' (x) : a g (a g⁻¹ x) = x := by simpa using c g⁻¹ x
  refine ⟨fun x y => ?_, fun x => ?_, fun x y => ?_, fun z hz hy => ?_⟩ <;>
    simp only [mul_apply_eq_comp] at *
  · rw [ha.adjoint, h.symm, ha.adjoint, inv_inv]
  · rw [c, h.idem]
  · rw [← ha.map, c, h.closed]
  · rw [← c' z, h.center (a g⁻¹ z) (by conv_rhs => rw [← hz, c]) fun y => ?_, map_zero]
    have := congrArg (a g⁻¹) (hy (a g y))
    rwa [ha.map, c, c, map_zero] at this

theorem IsCenterlessProjection.eventually_exists_conj_eq (h : IsCenterlessProjection br P)
    (hb : IsInvariantBracket br) (ha : IsAdjointAction br a) :
    ∀ᶠ Q in 𝓝 P, IsCenterlessProjection br Q → ∃ g, a g * Q * a g⁻¹ = P := by
  by_contra hne
  simp only [not_eventually, Classical.not_imp, not_exists] at hne
  obtain ⟨Q, lim, hQ⟩ := exists_seq_forall_of_frequently hne
  set b := stdOrthonormalBasis ℝ L
  let F (T : L →L[ℝ] L) : ℝ := ∑ i, ⟪(T - P) (b i), (T - P) (b i)⟫
  have cF : Continuous F := by fun_prop
  have cc (T) : Continuous fun g => F (a g * T * a g⁻¹) :=
    cF.comp ((ha.continuous.mul continuous_const).mul (ha.continuous.comp continuous_inv))
  choose γ _ hγ using fun m => isCompact_univ.exists_isMinOn Set.univ_nonempty (cc (Q m)).continuousOn
  let R (m) := a (γ m) * Q m * a (γ m)⁻¹
  have hR (m) : IsCenterlessProjection br (R m) := (hQ m).1.conj ha _
  have sy (m x y) : ⟪(R m - P) x, y⟫ = ⟪x, (R m - P) y⟫ := by
    simp [inner_sub_left, inner_sub_right, (hR m).symm, h.symm]
  have limR : Tendsto R atTop (𝓝 P) := by
    have f0 : Tendsto (fun m => √(F (Q m))) atTop (𝓝 0) := by
      simpa [F] using ((cF.tendsto P).comp lim).sqrt
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) f0)
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have le : F (R m) ≤ F (Q m) := by simpa using hγ m (Set.mem_univ 1)
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul' _ (sq_nonneg _)]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (mul_le_mul_of_nonneg_right le (sq_nonneg _)))
    rw [← b.sum_sq_inner_right, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sy, real_inner_self_eq_norm_sq, ← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
  have crit (m n) : ∑ i, ⟪(R m - P) (b i), br n (R m (b i)) - R m (br n (b i))⟫ = 0 := by
    obtain ⟨u, u0, d1, d2⟩ := ha.curve n
    have d : HasDerivAt (fun t => a (u t) * R m * a (u t)⁻¹ - P) (br n * R m - R m * br n) 0 := by
      refine (((d1.mul_const (R m)).fun_mul d2).sub_const P).congr_deriv ?_
      simp [u0, sub_eq_add_neg]
    have e (i) := (d.clm_apply (hasDerivAt_const (0 : ℝ) (b i)))
    have s := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (e i).inner ℝ (e i)
    have mn : IsLocalMin (fun t => F (a (u t) * R m * a (u t)⁻¹)) 0 := Eventually.of_forall fun t => by
      have := hγ m (Set.mem_univ (u t * γ m))
      simpa [u0, R, mul_assoc] using this
    have z := mn.hasDerivAt_eq_zero s
    simp only [u0, map_one, inv_one, one_mul, mul_one, map_zero, add_zero, real_inner_comm ((R m - P) _),
      ← two_mul, ← Finset.mul_sum] at z
    simpa using z
  have ne (m) : ‖R m - P‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 ((hQ m).2 _))
  obtain ⟨D, hD, φ, hφ, limD⟩ := (isCompact_sphere (0 : L →L[ℝ] L) 1).tendsto_subseq
    (x := fun m => ‖R m - P‖⁻¹ • (R m - P)) fun m => by simp [norm_smul, ne m]
  set S : ℕ → L →L[ℝ] L := fun m => R (φ m)
  set E : ℕ → L →L[ℝ] L := fun m => ‖S m - P‖⁻¹ • (S m - P)
  have limE : Tendsto E atTop (𝓝 D) := limD
  have limS : Tendsto S atTop (𝓝 P) := limR.comp hφ.tendsto_atTop
  have hS (m) : IsCenterlessProjection br (S m) := hR _
  have ap {u : ℕ → L →L[ℝ] L} {T} (hu : Tendsto u atTop (𝓝 T)) {f : ℕ → L} {x : L} (hf : Tendsto f atTop (𝓝 x)) :
      Tendsto (fun m => u m (f m)) atTop (𝓝 (T x)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (T, x)).comp (hu.prodMk_nhds hf)
  have ab {f g : ℕ → L} {x y : L} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
      Tendsto (fun m => br (f m) (g m)) atTop (𝓝 (br x y)) :=
    (br.continuous₂.tendsto (x, y)).comp (hf.prodMk_nhds hg)
  have e0 (x) := ap limE (tendsto_const_nhds (x := x))
  have s0 (x) := ap limS (tendsto_const_nhds (x := x))
  have Ea (m x) : E m x = ‖S m - P‖⁻¹ • (S m x - P x) := rfl
  have off (x) : D x = P (D x) + D (P x) := by
    refine tendsto_nhds_unique (e0 x) (((ap limS (e0 x)).add (e0 (P x))).congr fun m => ?_)
    simp only [Ea, map_smul, map_sub, (hS m).idem, h.idem, ← smul_add, sub_add_sub_cancel]
  have pdp (x) : P (D (P x)) = 0 := by
    have := off (P x)
    rwa [h.idem, right_eq_add] at this
  have D0 : D = 0 := h.eq_zero hb
    (fun x y => tendsto_nhds_unique ((e0 x).inner tendsto_const_nhds) ((tendsto_const_nhds.inner (e0 y)).congr
      fun m => by simp only [E, smul_apply, real_inner_smul_left, real_inner_smul_right, S, sy]))
    off
    (fun x y => by
      have t1 := (ab (e0 (P x)) (s0 (P y))).add (ab (tendsto_const_nhds (x := P x)) (e0 (P y)))
      have t2 := (t1.sub (ap limS t1)).sub (e0 (br (P x) (P y)))
      have z := tendsto_nhds_unique (tendsto_const_nhds (x := (0 : L))) (t2.congr fun m => by
        have k := (hS m).closed (P x) (P y)
        simp only [Ea, h.idem, h.closed, map_smul, map_sub, map_add, smul_apply,
          sub_apply, k]
        module)
      have p1 (u v : L) : P (br (D (P u)) (P v)) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ), h.symm, h.idem, hb.anti, inner_neg_left, hb.skew, neg_neg, ← h.closed, ← h.symm,
          pdp, inner_zero_left]
      rw [h.idem, map_add, p1, hb.anti (P x), map_neg, p1, neg_zero, add_zero, sub_zero, eq_comm, sub_eq_zero] at z
      rw [← z, hb.anti (P x)])
    fun n => by
      refine tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => (e0 (b i)).inner
        ((ab tendsto_const_nhds (s0 (b i))).sub (s0 (br n (b i))))) (tendsto_const_nhds.congr fun m => ?_)
      simp only [E, smul_apply, real_inner_smul_left, ← Finset.mul_sum, S, crit _ n, mul_zero]
  simp [D0] at hD

theorem exists_finset_conj_eq (hb : IsInvariantBracket br) (ha : IsAdjointAction br a) {C : ℝ}
    (bd : ∀ P, IsCenterlessProjection br P → ∀ x, ∀ ε > 0, (∀ y, ‖br (P x) (P y)‖ ≤ ε * ‖P y‖) → ‖P x‖ ≤ C * ε) :
    ∃ s : Finset {P // IsCenterlessProjection br P}, ∀ Q, IsCenterlessProjection br Q →
      ∃ P ∈ s, ∃ g, a g * Q * a g⁻¹ = P := by
  obtain ⟨s, hs⟩ := (isCompact_isCenterlessProjection bd).elim_nhds_subcover'
    (fun P _ => {Q | IsCenterlessProjection br Q → ∃ g, a g * Q * a g⁻¹ = P})
    fun P hP => IsCenterlessProjection.eventually_exists_conj_eq hP hb ha
  refine ⟨s, fun Q hQ => ?_⟩
  obtain ⟨P, hP, e⟩ := Set.mem_iUnion₂.1 (hs hQ)
  exact ⟨P, hP, e hQ⟩

end Science.CompactGroups
