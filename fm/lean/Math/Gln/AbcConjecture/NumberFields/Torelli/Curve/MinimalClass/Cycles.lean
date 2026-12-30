import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open scoped InnerProductSpace ComplexOrder
open Module (finrank)

namespace MinimalClassCycles

section Positive
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private lemma apply_eq_zero_of_re_inner {T : W →L[ℂ] W} (hT : T.IsPositive) {x : W}
    (hx : (⟪x, T x⟫_ℂ).re = 0) : T x = 0 := by
  have hb : 0 ≤ (⟪T x, T (T x)⟫_ℂ).re := hT.re_inner_nonneg_right _
  have h1 : ⟪x, T (T x)⟫_ℂ = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hT.inner_left_eq_inner_right, inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪T x, T x⟫_ℂ = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have key : ∀ t : ℝ, 0 ≤ 2 * t * ‖T x‖ ^ 2 + t ^ 2 * (⟪T x, T (T x)⟫_ℂ).re := by
    intro t
    have h := hT.re_inner_nonneg_right (x + (t : ℂ) • T x)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, h1, h2, RCLike.re_to_complex, hx] at h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h
    nlinarith [h]
  set a := ‖T x‖ ^ 2 with ha
  set b := (⟪T x, T (T x)⟫_ℂ).re
  have hb1 : 0 < (b + 1) ^ 2 := by positivity
  have e : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
    field_simp; ring
  have h3 := mul_nonneg (key (-a / (b + 1))) hb1.le
  rw [e, div_mul_cancel₀ _ hb1.ne'] at h3
  have h4 : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
  have h5 : a = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 (sq_nonneg a))
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h5)

end Positive

variable [UptoZeroSum]

private lemma sumOne (h : HasTheta) : SumOne := by
  intro W _ _ _ Λ n c m hP hdeg hsee v w
  have := hP.1
  choose A hApos hAgram hAtr hAker using fun k => (c k).exists_class
  have hAΛ : ∀ k, ∀ l ∈ Λ, A k l ∈ Λ := fun k => (Curve.integral h W Λ (c k) hP).1 (A k) (hAgram k)
  set α : W →L[ℂ] W := ∑ k, (m k : ℂ) • A k with hα
  have hαapp : ∀ x, α x = ∑ k, (m k : ℂ) • A k x := fun x => by simp [hα]
  have hpos : α.IsPositive := ContinuousLinearMap.isPositive_sum _ fun k _ =>
    (hApos k).smul_of_nonneg (Nat.cast_nonneg' _)
  have hinj : Function.Injective α := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨k, hmk, hfk⟩ := hsee x hx0
    have h0 : ∑ j, (m j : ℝ) * (⟪x, A j x⟫_ℂ).re = 0 := by
      have := congrArg (fun y => (⟪x, y⟫_ℂ).re) (hαapp x)
      simpa [hx, inner_sum, inner_smul_right, Complex.re_sum] using this.symm
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) ((hApos j).re_inner_nonneg_right x)).mp h0 k (Finset.mem_univ _)
    have hz := apply_eq_zero_of_re_inner (hApos k)
      ((mul_eq_zero.mp hk).resolve_left (by exact_mod_cast hmk))
    exact hfk ((hAker k x).mp hz)
  have hl : ∀ l ∈ Λ, α l ∈ Λ := by
    intro l hl
    rw [hαapp]
    exact AddSubgroup.sum_mem _ fun k _ => by
      rw [Nat.cast_smul_eq_nsmul]; exact AddSubgroup.nsmul_mem _ (hAΛ k l hl) _
  have htr : (LinearMap.trace ℂ W α.toLinearMap).re ≤ finrank ℂ W := by
    have : LinearMap.trace ℂ W α.toLinearMap = ∑ k, (m k : ℂ) * (c k).deg := by
      simp [hα, hAtr, map_sum]
    rw [this]; exact hdeg
  have h1 := eq_one_of_trace_le (Principal.span hP) hpos hinj hl htr
  calc ∑ k, (m k : ℂ) * (c k).gram v w = ⟪v, α w⟫_ℂ := by
        simp [hαapp, hAgram]
    _ = ⟪v, w⟫_ℂ := by rw [h1]; rfl

private lemma split (h : HasTheta) : Split := by
  intro W _ _ _ Λ n c m hP hm hvel hsum
  have := hP.1
  choose A hApos hAgram _ hAker using fun k => (c k).exists_class
  have hAΛ : ∀ k, ∀ l ∈ Λ, A k l ∈ Λ := fun k => (Curve.integral h W Λ (c k) hP).1 (A k) (hAgram k)
  have hone : ∑ k, (m k : ℂ) • A k = 1 := by
    ext x
    refine ext_inner_left ℂ fun v => ?_
    have := hsum v x
    simp only [hAgram] at this
    simpa [inner_sum, inner_smul_right] using this
  have hrest : ∀ k, (1 - (m k : ℂ) • A k).IsPositive := by
    intro k
    rw [← hone, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_left]
    exact ContinuousLinearMap.isPositive_sum _ fun j _ =>
      (hApos j).smul_of_nonneg (Nat.cast_nonneg' _)
  have hle : ∀ k, (1 - A k).IsPositive := by
    intro k
    have e : 1 - A k = (1 - (m k : ℂ) • A k) + ((m k - 1 : ℕ) : ℂ) • A k := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (hm k)), sub_smul, Nat.cast_one, one_smul]; abel
    rw [e]
    exact (hrest k).add ((hApos k).smul_of_nonneg (Nat.cast_nonneg' _))
  choose K hK using fun k =>
    projection_of_le_one (Principal.span hP) (hApos k) (hle k) (hAΛ k)
  have hu : ∀ k, ∃ x, A k x ≠ 0 := by
    intro k
    obtain ⟨P, hP⟩ := hvel k
    refine ⟨(c k).vel P, fun h0 => hP ?_⟩
    have := congrFun ((hAker k _).mp h0) P
    exact inner_self_eq_zero.mp this
  have hmone : ∀ k, m k = 1 := by
    intro k
    obtain ⟨x, hx⟩ := hu k
    obtain ⟨K', hK'⟩ := projection_of_le_one (Principal.span hP)
      ((hApos k).smul_of_nonneg (Nat.cast_nonneg' _)) (hrest k) fun l hl => by
        rw [smul_apply, Nat.cast_smul_eq_nsmul]
        exact AddSubgroup.nsmul_mem _ (hAΛ k l hl) _
    have hidem : A k (A k x) = A k x := by
      rw [hK k]; exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    have hidem' : ((m k : ℂ) • A k) (((m k : ℂ) • A k) x) = ((m k : ℂ) • A k) x := by
      rw [hK']; exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    simp only [smul_apply, map_smul, hidem, smul_smul] at hidem'
    have h0 : ((m k : ℂ) * m k - m k) • A k x = 0 := by rw [sub_smul, hidem', sub_self]
    have hc := (smul_eq_zero.mp h0).resolve_right hx
    have hne : (m k : ℂ) ≠ 0 := by exact_mod_cast hm k
    have h1 : (m k : ℂ) = 1 := by
      have : (m k : ℂ) * (m k - 1) = 0 := by rw [mul_sub, mul_one]; exact hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
    exact_mod_cast h1
  refine ⟨hmone, K, fun k hb => ?_, fun w => ?_, fun k l hl => ?_, fun k v w => ?_⟩
  · obtain ⟨x, hx⟩ := hu k
    apply hx
    rw [hK k, hb, Submodule.starProjection_bot]
    rfl
  · have := congrArg (fun f : W →L[ℂ] W => f w) hone
    simpa [hmone, ← hK] using this
  · rw [← hK k]; exact hAΛ k l hl
  · rw [hAgram, hK k]

private lemma cycleOrth : CycleOrth := by
  intro W _ _ _ Λ Z
  obtain ⟨horth, hrank⟩ := orth_of_sum Z.K Z.sum
  refine ⟨horth, hrank, fun hprod hnt => ?_⟩
  have hpos : 0 < Z.n := by
    by_contra h0
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    have : IsEmpty (Fin Z.n) := by rw [show Z.n = 0 by omega]; infer_instance
    have hs := Z.sum x
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
    exact hx hs.symm
  have hn : Z.n = 1 := by
    by_contra h1
    apply hprod
    refine ⟨Z.K ⟨0, hpos⟩, Z.ne _, fun htop => ?_, Z.splits _⟩
    have h01 := horth ⟨1, by omega⟩ ⟨0, hpos⟩ (by simp [Fin.ext_iff])
    rw [htop] at h01
    exact Z.ne _ (Submodule.isOrtho_top_right.mp h01)
  have huniv : (Finset.univ : Finset (Fin Z.n)) = {⟨0, hpos⟩} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun i _ => Fin.ext (by omega)⟩
  refine ⟨⟨Z.c ⟨0, hpos⟩, fun v w => ?_⟩, hn⟩
  have hs := Z.sum w
  rw [huniv, Finset.sum_singleton] at hs
  rw [Z.min _ v w, hs]

end MinimalClassCycles

theorem curveSplittingLemmas_holds : CurveSplittingLemmasOf := by
  intro
  exact ⟨MinimalClassCycles.sumOne, MinimalClassCycles.split, MinimalClassCycles.cycleOrth⟩

end AbcNumberFields.Torelli
