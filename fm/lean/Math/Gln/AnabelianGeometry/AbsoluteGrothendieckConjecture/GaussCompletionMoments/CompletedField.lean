import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MomentsStatements

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}

theorem gaussAbs_nonarchimedean_and_div_eq :
    IsNonarchimedean (rationalGaussAbs K d : MvRationalFunctionField K d → ℝ) ∧
      ∀ p q : MvPolynomial (Fin (d + 1)) K, q ≠ 0 →
        rationalGaussAbs K d (algebraMap _ (MvRationalFunctionField K d) p / algebraMap _ (MvRationalFunctionField K d) q) =
          mvPolyGaussNorm K p / mvPolyGaussNorm K q :=
  Classical.choose_spec (rationalGaussAbs_exists K d)

theorem mvPolyGaussNorm_monomial {n : ℕ} (s : Fin n →₀ ℕ) (c : K) :
    mvPolyGaussNorm K (monomial s c : MvPolynomial (Fin n) K) = ‖c‖ := by
  classical
  unfold mvPolyGaussNorm
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp

theorem mvPolyGaussNorm_C {n : ℕ} (c : K) : mvPolyGaussNorm K (C c : MvPolynomial (Fin n) K) = ‖c‖ := by
  rw [C_apply]
  exact mvPolyGaussNorm_monomial 0 c

theorem mvPolyGaussNorm_one {n : ℕ} : mvPolyGaussNorm K (1 : MvPolynomial (Fin n) K) = 1 := by
  rw [← C_1, mvPolyGaussNorm_C, norm_one]

theorem mvPolyGaussNorm_X {n : ℕ} (j : Fin n) : mvPolyGaussNorm K (X j : MvPolynomial (Fin n) K) = 1 := by
  rw [X, mvPolyGaussNorm_monomial, norm_one]

theorem exists_mvPolyGaussNorm_eq_norm_coeff {n : ℕ} {P : MvPolynomial (Fin n) K} (hP : P ≠ 0) :
    ∃ m, P.coeff m ≠ 0 ∧ mvPolyGaussNorm K P = ‖P.coeff m‖ := by
  have hne : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hP)
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup P.support hne fun m => ‖P.coeff m‖₊
  refine ⟨m, mem_support_iff.1 hm, ?_⟩
  unfold mvPolyGaussNorm
  rw [hsup, coe_nnnorm]

theorem norm_toGaussCompletion_eq_rationalGaussAbs (f : MvRationalFunctionField K d) : ‖toGaussCompletion K d f‖ = rationalGaussAbs K d f := by
  show ‖((WithAbs.equiv (rationalGaussAbs K d)).symm f : GaussCompletion K d)‖ = _
  rw [UniformSpace.Completion.norm_coe]
  rfl

theorem norm_ι_div (p q : MvPolynomial (Fin (d + 1)) K) (hq : q ≠ 0) :
    ‖toGaussCompletion K d (algebraMap _ _ p / algebraMap _ _ q)‖ = mvPolyGaussNorm K p / mvPolyGaussNorm K q := by
  rw [norm_toGaussCompletion_eq_rationalGaussAbs, gaussAbs_nonarchimedean_and_div_eq.2 p q hq]

theorem algebraMap_eq_C_div_one (c : K) :
    algebraMap K (MvRationalFunctionField K d) c =
      algebraMap _ (MvRationalFunctionField K d) (C c : MvPolynomial (Fin (d + 1)) K) /
        algebraMap _ (MvRationalFunctionField K d) (1 : MvPolynomial (Fin (d + 1)) K) := by
  rw [map_one, div_one, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K),
    MvPolynomial.algebraMap_eq]

theorem norm_const_gaussCompletion (c : K) : ‖gaussCompletionConst K d c‖ = ‖c‖ := by
  show ‖toGaussCompletion K d (algebraMap K (MvRationalFunctionField K d) c)‖ = ‖c‖
  rw [algebraMap_eq_C_div_one, norm_ι_div _ _ one_ne_zero, mvPolyGaussNorm_C, mvPolyGaussNorm_one, div_one]

theorem norm_gaussCompletionVar (j : Fin (d + 1)) : ‖gaussCompletionVar K d j‖ = 1 := by
  have h : gaussCompletionVar K d j = toGaussCompletion K d
      (algebraMap _ (MvRationalFunctionField K d) (X j : MvPolynomial (Fin (d + 1)) K) /
        algebraMap _ (MvRationalFunctionField K d) (1 : MvPolynomial (Fin (d + 1)) K)) := by
    rw [map_one, div_one]
    rfl
  rw [h, norm_ι_div _ _ one_ne_zero, mvPolyGaussNorm_X, mvPolyGaussNorm_one, div_one]

theorem denseRange_ι : DenseRange (toGaussCompletion K d) := by
  show DenseRange
    ((fun z => (z : GaussCompletion K d)) ∘ fun f => (WithAbs.equiv (rationalGaussAbs K d)).symm f)
  exact UniformSpace.Completion.denseRange_coe.comp
    (WithAbs.equiv (rationalGaussAbs K d)).symm.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

theorem isUltrametricDist_withAbs_rationalGaussAbs : IsUltrametricDist (WithAbs (rationalGaussAbs K d)) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  exact gaussAbs_nonarchimedean_and_div_eq.1 _ _

theorem isUltrametricDist_gaussCompletion : IsUltrametricDist (GaussCompletion K d) := by
  have : IsUltrametricDist (WithAbs (rationalGaussAbs K d)) := isUltrametricDist_withAbs_rationalGaussAbs
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_le (continuous_fst.add continuous_snd).norm
      (continuous_fst.norm.max continuous_snd.norm)
  | ih a b =>
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact IsUltrametricDist.norm_add_le_max a b

instance instIsUltrametricDistGaussCompletion : IsUltrametricDist (GaussCompletion K d) := isUltrametricDist_gaussCompletion

theorem isClosed_range_κ [CompleteSpace K] : IsClosed (Set.range (gaussCompletionConst K d)) := by
  have hi : Isometry (gaussCompletionConst K d) :=
    AddMonoidHomClass.isometry_of_norm (gaussCompletionConst K d) fun c => norm_const_gaussCompletion c
  exact hi.isClosedEmbedding.isClosed_range

theorem exists_const_norm_eq_of_ne_zero (x : GaussCompletion K d) (hx : x ≠ 0) : ∃ c : K, c ≠ 0 ∧ ‖x‖ = ‖c‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨f, hf⟩ := (denseRange_ι (K := K) (d := d)).exists_dist_lt x hpos
  rw [dist_eq_norm, sub_eq_add_neg] at hf
  have hxf : ‖x‖ = ‖toGaussCompletion K d f‖ := by
    rw [← norm_neg (toGaussCompletion K d f)]
    exact IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_of_lt_of_le hf (le_max_left _ _))
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (d + 1)) K) f
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  rw [norm_ι_div p q hq0] at hxf
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [show mvPolyGaussNorm K (0 : MvPolynomial (Fin (d + 1)) K) = 0 by simp [mvPolyGaussNorm], zero_div] at hxf
    exact hpos.ne' hxf
  obtain ⟨a, ha, hpa⟩ := exists_mvPolyGaussNorm_eq_norm_coeff hp0
  obtain ⟨b, hb, hqb⟩ := exists_mvPolyGaussNorm_eq_norm_coeff hq0
  refine ⟨p.coeff a / q.coeff b, div_ne_zero ha hb, ?_⟩
  rw [hxf, hpa, hqb, norm_div]

theorem isDiscretelyValuedNorm_HH0 (hK : isDiscretelyValuedNorm K) :
    ∃ r : ℝ, r < 1 ∧ ∀ x : GaussCompletion K d, ‖x‖ < 1 → ‖x‖ ≤ r := by
  obtain ⟨ϖ, h0, h1, hv⟩ := hK
  refine ⟨‖ϖ‖, h1, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]
    exact h0.le
  obtain ⟨c, hc, hxc⟩ := exists_const_norm_eq_of_ne_zero x hx0
  obtain ⟨n, hn⟩ := hv c hc
  rw [hxc, hn] at hx ⊢
  have hn1 : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ h0 h1).1 hx
  calc ‖ϖ‖ ^ n ≤ ‖ϖ‖ ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ h0 h1.le (by omega)
    _ = ‖ϖ‖ := zpow_one _

end
