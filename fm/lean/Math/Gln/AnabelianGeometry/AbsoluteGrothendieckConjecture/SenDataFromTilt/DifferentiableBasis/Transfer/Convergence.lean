import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.Continuity

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem twistedCocycleElem_tendsto {I : Type} [Nonempty I] {H : Subgroup (baseGaloisGroup p)}
    {Un : baseGaloisGroup p → I → I → ℂ_[p]} (hU : isIntegralContinuousCocycle p H Un) {bt bpp : nullColMatrix ℂ_[p] I}
    (hb : bpp * bt = 1) (hbpp : ‖bpp‖ ≤ 1) (hbt : ‖bt‖ ≤ 1) {K : Subgroup (baseGaloisGroup p)} (hK : K ≤ H)
    (hcl : ∀ ε > 0, ∀ᶠ τ in 𝓝[(K : Set (baseGaloisGroup p))] 1, ‖entrywiseGaloisRingHom τ bt - bt‖ < ε) :
    Tendsto (fun τ => ‖twistedCocycleElem H Un hU bt bpp τ - 1‖) (𝓝[(K : Set (baseGaloisGroup p))] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hU2 : Tendsto (fun τ => matrixSupNorm (Un τ - infiniteIdentityMatrix)) (𝓝[(K : Set (baseGaloisGroup p))] 1) (𝓝 0) :=
    hU.2.2.mono_left (nhdsWithin_mono _ hK)
  filter_upwards [hU2.eventually (gt_mem_nhds hε), hcl ε hε, self_mem_nhdsWithin] with τ h1 h2 hτK
  have hτ : τ ∈ H := hK hτK
  rw [dist_zero_right, norm_norm]
  have e : twistedCocycleElem H Un hU bt bpp τ - 1 =
      bpp * ((cocycleRingElem H Un hU τ - 1) * entrywiseGaloisRingHom τ bt + (entrywiseGaloisRingHom τ bt - bt)) := by
    unfold twistedCocycleElem
    rw [sub_mul, one_mul, sub_add_sub_cancel, mul_sub, hb]
  rw [e]
  have hfn : ‖entrywiseGaloisRingHom τ bt‖ ≤ 1 := by rw [entrywiseGaloisRingHom_norm]; exact hbt
  have hUn : ‖cocycleRingElem H Un hU τ - 1‖ < ε := by
    rw [nullColMatrix_norm_eq, nullColMatrix_val_sub, cocycleRingElem_val hU hτ]; exact h1
  calc ‖bpp * ((cocycleRingElem H Un hU τ - 1) * entrywiseGaloisRingHom τ bt + (entrywiseGaloisRingHom τ bt - bt))‖
      ≤ ‖bpp‖ * ‖(cocycleRingElem H Un hU τ - 1) * entrywiseGaloisRingHom τ bt + (entrywiseGaloisRingHom τ bt - bt)‖ := norm_mul_le _ _
    _ ≤ 1 * ‖(cocycleRingElem H Un hU τ - 1) * entrywiseGaloisRingHom τ bt + (entrywiseGaloisRingHom τ bt - bt)‖ :=
        mul_le_mul_of_nonneg_right hbpp (norm_nonneg _)
    _ < ε := by
        rw [one_mul]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ h2)
        exact lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hfn)) hUn

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem norm_sharpRoot_sub_le_rpow (TD : CyclotomicTiltData p Cb) (N r : ℕ) {x y : Cb} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ (N + r)))) :
    ‖sharpRoot p TD N x - sharpRoot p TD N y‖ ≤ (p : ℝ) ^ (-((r : ℝ) + 1)) := by
  have hp0 := cast_prime_pos_real p
  unfold sharpRoot
  refine norm_sharp_sub_le_of_close TD r _ _ ?_ ?_ ?_
  · rw [norm_iterateFrobeniusEquiv_symm]; exact Real.rpow_le_one (norm_nonneg _) hx (by positivity)
  · rw [norm_iterateFrobeniusEquiv_symm]; exact Real.rpow_le_one (norm_nonneg _) hy (by positivity)
  · rw [← map_sub, norm_iterateFrobeniusEquiv_symm]
    calc ‖x - y‖ ^ (((p : ℝ) ^ N)⁻¹) ≤ ((p : ℝ) ^ (-((p : ℝ) ^ (N + r)))) ^ (((p : ℝ) ^ N)⁻¹) :=
          Real.rpow_le_rpow (norm_nonneg _) h (by positivity)
      _ = (p : ℝ) ^ (-((p : ℝ) ^ r)) := by
          rw [← Real.rpow_mul hp0.le, pow_add]
          congr 1
          field_simp

theorem smulB_close (TD : CyclotomicTiltData p Cb) {I : Type} [Nonempty I] {Ub B : I → I → Cb}
    (hUbM : isNullColMatrix Ub) (hB : isNullColMatrix B) (hB1 : ∀ i j, ‖B i j‖ ≤ 1) (σ : baseGaloisGroup p)
    (hfix : tsumMatrixMul Ub (fun i j => σ • B i j) = B) (i j : I) :
    ‖σ • B i j - B i j‖ ≤ matrixSupNorm (Ub - infiniteIdentityMatrix) := by
  have hσB : isNullColMatrix (fun i j => σ • B i j) := isNullColMatrix_galois_smul_tilt TD hB σ
  let x : nullColMatrix Cb I := ⟨fun i j => σ • B i j, hσB⟩
  let u : nullColMatrix Cb I := ⟨Ub, hUbM⟩
  let b : nullColMatrix Cb I := ⟨B, hB⟩
  have hux : u * x = b := Subtype.ext hfix
  have hx1 : ‖x‖ ≤ 1 := nullColMatrix_norm_le_of_forall_le x 1 zero_le_one (fun i j => by
    show ‖σ • B i j‖ ≤ 1
    rw [TD.isom]; exact hB1 i j)
  have e : x - b = (1 - u) * x := by rw [sub_mul, one_mul, hux]
  have hn : ‖x - b‖ ≤ ‖u - 1‖ := by
    rw [e]
    calc ‖(1 - u) * x‖ ≤ ‖1 - u‖ * ‖x‖ := norm_mul_le _ _
      _ = ‖u - 1‖ * ‖x‖ := by rw [norm_sub_rev]
      _ ≤ ‖u - 1‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
      _ = ‖u - 1‖ := mul_one _
  have h1 := nullColMatrix_norm_entry_le (x - b) i j
  rw [nullColMatrix_val_sub] at h1
  have h2 : ‖u - 1‖ = matrixSupNorm (Ub - infiniteIdentityMatrix) := by rw [nullColMatrix_norm_eq, nullColMatrix_val_sub]; rfl
  exact h1.trans (hn.trans h2.le)

theorem eventually_norm_galois_sharpRoot_matrix_sub_lt (TD : CyclotomicTiltData p Cb) (N : ℕ) {I : Type} [Nonempty I]
    {H K : Subgroup (baseGaloisGroup p)} {Ub : baseGaloisGroup p → I → I → Cb} (hUb : isIntegralContinuousCocycle p H Ub)
    (hK : K ≤ H) {B : I → I → Cb} (hB : isNullColMatrix B) (hB1 : ∀ i j, ‖B i j‖ ≤ 1)
    (hfix : ∀ σ ∈ K, tsumMatrixMul (Ub σ) (fun i j => σ • B i j) = B)
    (bt : nullColMatrix ℂ_[p] I) (hbt : bt.1 = fun i j => sharpRoot p TD N (B i j)) :
    ∀ ε > 0, ∀ᶠ τ in 𝓝[(K : Set (baseGaloisGroup p))] 1, ‖entrywiseGaloisRingHom τ bt - bt‖ < ε := by
  intro ε hε
  have hp0 := cast_prime_pos_real p
  have hp1 := p_one_lt p
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (p : ℝ) ^ (-((r : ℝ) + 1)) < ε := by
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
    refine ⟨r, lt_of_le_of_lt ?_ hr⟩
    rw [Real.rpow_neg hp0.le, show ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1.le (Nat.le_succ r))
  have hδ : (0 : ℝ) < (p : ℝ) ^ (-((p : ℝ) ^ (N + r))) := by positivity
  have hU2 : Tendsto (fun τ => matrixSupNorm (Ub τ - infiniteIdentityMatrix)) (𝓝[(K : Set (baseGaloisGroup p))] 1) (𝓝 0) :=
    hUb.2.2.mono_left (nhdsWithin_mono _ hK)
  filter_upwards [hU2.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin] with τ h1 hτK
  have hτ : τ ∈ H := hK hτK
  refine lt_of_le_of_lt (nullColMatrix_norm_le_of_forall_le _ _ (by positivity) (fun i j => ?_)) hr
  rw [nullColMatrix_val_sub, entrywiseGaloisRingHom_val, hbt]
  show ‖τ • sharpRoot p TD N (B i j) - sharpRoot p TD N (B i j)‖ ≤ _
  rw [← sharpRoot_smul]
  have hτB1 : ‖τ • B i j‖ ≤ 1 := by rw [TD.isom]; exact hB1 i j
  exact norm_sharpRoot_sub_le_rpow TD N r hτB1 (hB1 i j)
    ((smulB_close TD (hUb.1 τ hτ).1 hB hB1 τ (hfix τ hτK) i j).trans h1.le)

end Tilt

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
