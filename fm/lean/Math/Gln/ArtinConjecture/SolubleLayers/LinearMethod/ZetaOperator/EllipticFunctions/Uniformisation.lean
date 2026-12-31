import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Weierstrass
open Filter Topology ModularForm UpperHalfPlane PeriodPair
open scoped MatrixGroups Real
namespace ArtinSoluble.L.Op.EllipticFunctions.LatticeUniformisation

theorem tendsto_E {k : ℕ} (h : 3 ≤ k) (e : Even k) : Tendsto (ModularForm.E h) atImInfty (𝓝 1) := by
  have m : (1 : ℝ) ∈ (𝒮ℒ).strictPeriods := by simp
  have t := ((ModularFormClass.analyticAt_cuspFunction_zero (ModularForm.E h) one_pos m).continuousAt.tendsto.comp
    (qParam_tendsto_atImInfty one_pos)).congr fun z => SlashInvariantFormClass.eq_cuspFunction _ z m one_ne_zero
  rw [← EisensteinSeries.E_qExpansion_coeff_zero h e]
  simpa [qExpansion_coeff] using t

theorem exists_zero {k : ℤ} (hk : 0 < k) (f : ModularForm 𝒮ℒ k) {c : ℂ} (t : Tendsto f atImInfty (𝓝 c)) (h : c ≠ 0) : ∃ z, f z = 0 := by
  by_contra! n
  have s (γ : SL(2, ℤ)) : (⇑f)⁻¹ ∣[-k] γ = (⇑f)⁻¹ := by
    conv_rhs => rw [← show ⇑f ∣[k] γ = f from f.slash_action_eq' _ ⟨γ, rfl⟩]
    ext z; simp only [Pi.inv_apply, SL_slash_apply, mul_inv, zpow_neg]
  let g : ModularForm 𝒮ℒ (-k) :=
    { toFun := (⇑f)⁻¹
      slash_action_eq' := by rintro _ ⟨γ, rfl⟩; exact s γ
      holo' := UpperHalfPlane.mdifferentiable_iff.2 ((UpperHalfPlane.mdifferentiable_iff.1 f.holo').inv fun _ _ => n _)
      bdd_at_cusps' := fun hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [s]; exact (t.inv₀ h).isBigO_one ℝ }
  exact n .I (inv_eq_zero.1 (congrFun (ModularFormClass.levelOne_neg_weight_eq_zero (neg_neg_of_pos hk) g) .I))

theorem exists_point {a b : ℂ} (h : a ^ 3 - b ^ 2 ≠ 0) : ∃ (z : ℍ) (c : ℂ), c ≠ 0 ∧ a = c ^ 4 * E₄ z ∧ b = c ^ 6 * E₆ z := by
  have s : Tendsto E₄ atImInfty (𝓝 1) := tendsto_E (k := 4) _ (by decide)
  have t : Tendsto E₆ atImInfty (𝓝 1) := tendsto_E (k := 6) _ (by decide)
  have d (z) : E₄ z ^ 3 - E₆ z ^ 2 ≠ 0 := fun e => discriminant_ne_zero z (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, e, zero_div])
  generalize ModularForm.E₄ = E₄, ModularForm.E₆ = E₆ at *
  obtain ⟨f, hf⟩ : ∃ f : ModularForm 𝒮ℒ 12, ∀ z, a ^ 3 * (E₆ z * E₆ z) - b ^ 2 * (E₄ z * E₄ z * E₄ z) = f z := by
    obtain ⟨f, hf⟩ : ∃ f : ModularForm 𝒮ℒ 12, ⇑f = ⇑E₆ * ⇑E₆ := ⟨E₆.mul E₆, rfl⟩
    obtain ⟨g, hg⟩ : ∃ f : ModularForm 𝒮ℒ 12, ⇑f = ⇑E₄ * ⇑E₄ * ⇑E₄ := ⟨(E₄.mul E₄).mul E₄, rfl⟩
    exact ⟨a ^ 3 • f - b ^ 2 • g, by simp [hf, hg]⟩
  obtain ⟨z, e⟩ := exists_zero (by decide) f ((((t.mul t).const_mul (a ^ 3)).sub (((s.mul s).mul s).const_mul (b ^ 2))).congr hf) (by simpa using h)
  rw [← hf] at e
  have d := d z
  have root (x y : ℂ) (n : ℕ) (n0 : 0 < n) (h : y ≠ 0) : ∃ c, c ^ n * y = x := by simpa only [eq_div_iff h] using IsAlgClosed.exists_pow_nat_eq (x / y) n0
  obtain ⟨c, hc⟩ := root (a ^ 3 - b ^ 2) _ 12 (by decide) d
  have r (n : ℕ) (x y : ℂ) (h : x ^ (n + 1) = y ^ (n + 1)) : ∃ u, u ^ (n + 1) = 1 ∧ x = u * y := by
    obtain rfl | n := eq_or_ne y 0
    · exact ⟨1, by simpa using h⟩
    · exact ⟨x / y, by simp [div_pow, h, n]⟩
  obtain ⟨u, u1, ea⟩ := r 2 a (c ^ 4 * E₄ z) (mul_right_cancel₀ d (by linear_combination -e - E₄ z ^ 3 * hc))
  obtain ⟨v, v1, eb⟩ := r 1 b (c ^ 6 * E₆ z) (mul_right_cancel₀ d (by linear_combination -e - E₆ z ^ 2 * hc))
  obtain ⟨v, rfl⟩ := IsAlgClosed.exists_pow_nat_eq v two_pos
  have c0 : c ≠ 0 := by rintro rfl; exact h (by linear_combination -hc)
  refine ⟨z, c * u * v, mul_ne_zero (mul_ne_zero c0 (by rintro rfl; simp at u1)) (by rintro rfl; simp at v1), ?_, ?_⟩
  · linear_combination ea - u * c ^ 4 * E₄ z * (v ^ 4 * u1 + v1)
  · linear_combination eb - v ^ 2 * c ^ 6 * E₆ z * (v ^ 4 * (u ^ 3 + 1) * u1 + v1)

theorem exists_pair {a b : ℂ} (h : a ^ 3 ≠ 27 * b ^ 2) : ∃ L : PeriodPair, L.g₂ = a ∧ L.g₃ = b := by
  obtain ⟨z, c, c0, ea, eb⟩ := exists_point (a := 3 / 4 * a) (b := 27 / 8 * b) fun e => h (by linear_combination 64 / 27 * e)
  obtain ⟨c, rfl⟩ := mul_left_surjective₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) c
  have c0 := right_ne_zero_of_mul c0
  let L : PeriodPair := ⟨z / c, 1 / c, LinearIndependent.pair_iff.2 fun s t e => by
    rw [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_iff c0] at e
    obtain rfl : s = 0 := by simpa [z.im_ne_zero] using congrArg Complex.im e
    simpa using e⟩
  have G (k : ℕ) (hk : 3 ≤ k) : L.G k = c ^ k * (riemannZeta k * (2 * ModularForm.E hk z)) := by
    rw [show 2 * ModularForm.E hk z = eisensteinSeries (N := 1) 0 k z by change 2 * (1 / 2 * eisensteinSeries (N := 1) 0 k z) = _; ring,
      ← tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk, ← tsum_mul_left, PeriodPair.G,
      ← ((finTwoArrowEquiv ℤ).trans L.latticeEquivProd.symm.toEquiv).tsum_eq]
    refine tsum_congr fun v => ?_
    change ((L.latticeEquivProd.symm (v 0, v 1)).1 ^ k)⁻¹ = _
    rw [latticeEquiv_symm_apply]
    simp only [L, mul_div, ← add_div, mul_one, div_pow, inv_div, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]; rfl
  have z6 := riemannZeta_two_mul_nat (k := 3) (by decide)
  rw [show bernoulli (2 * 3) = 1 / 42 by decide +kernel] at z6
  norm_num [Nat.factorial] at z6
  refine ⟨L, ?_, ?_⟩
  · rw [g₂, G 4 (by decide), Nat.cast_ofNat (R := ℂ), riemannZeta_four]
    change _ * (_ * (_ * (_ * E₄ z))) = _; linear_combination -4 / 3 * ea
  · rw [g₃, G 6 (by decide), Nat.cast_ofNat (R := ℂ), z6]
    change _ * (_ * (_ * (_ * E₆ z))) = _; linear_combination -8 / 27 * eb

theorem disc_ne (L : PeriodPair) : L.g₂ ^ 3 ≠ 27 * L.g₃ ^ 2 := by
  obtain ⟨a, b, c, -, -, -, u, v, w, h⟩ := WeierstrassTaylor.exists_halves L
  generalize ℘[L] a = a, ℘[L] b = b, ℘[L] c = c at *
  have k (x) : 4 * x ^ 3 - L.g₂ * x - L.g₃ = 4 * (x - a) * (x - b) * (x - c) := by
    obtain ⟨z, m, rfl⟩ := WeierstrassTaylor.wp_surj L x
    rw [← h z m, L.derivWeierstrassP_sq z m]
  rw [show L.g₃ = 4 * a * b * c by linear_combination -k 0, show L.g₂ = -4 * (a * b + a * c + b * c) by linear_combination (k (-1) - k 1) / 2]
  obtain rfl : c = -a - b := by linear_combination (k 1 + k (-1) - 2 * k 0) / 8
  rw [← sub_ne_zero] at u v w
  exact fun e => pow_ne_zero 2 (mul_ne_zero (mul_ne_zero u v) w) (by linear_combination e / 16)

end ArtinSoluble.L.Op.EllipticFunctions.LatticeUniformisation
