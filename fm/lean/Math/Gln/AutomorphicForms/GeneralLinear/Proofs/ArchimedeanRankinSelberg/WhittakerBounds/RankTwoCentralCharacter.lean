import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WhittakerBounds.RankTwoNearZero

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankTwoWhittakerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃ GeneralLinearForms.Proofs₂.TorusTranslation

theorem shift_pair_zero (x : ℤ × ℂ) : auxiliaryItem₄ (pr x) (0 : Fin 2 → ℂ) = pr x := by simp [auxiliaryItem₄, pr, List.ofFn_succ]

theorem mul_one_add_pow_le_mul_rpow_of_large (T w c B a : ℝ) (N r p : ℕ) (hT : 1 ≤ T) (hc : 0 ≤ c) (hB : 0 ≤ B) (hp : -a ≤ p) (h : w * (1 + T) ^ (N + r + p) ≤ c * B * T ^ r) :
    w * (1 + T) ^ N ≤ c * B * T ^ a := by
  have hT0 : 0 < T := by linarith
  have hq : 0 < (1 + T) ^ (r + p) := by positivity
  refine le_of_mul_le_mul_right ?_ hq
  have e : w * (1 + T) ^ N * (1 + T) ^ (r + p) = w * (1 + T) ^ (N + r + p) := by rw [add_assoc, pow_add]; ring
  rw [e]
  refine h.trans ?_
  rw [mul_assoc (c * B)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : T ^ (-(p : ℝ)) ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have h2 : T ^ r * T ^ p ≤ (1 + T) ^ (r + p) := by rw [← pow_add]; exact pow_le_pow_left₀ hT0.le (by linarith) _
  calc T ^ r = T ^ (-(p : ℝ)) * (T ^ r * T ^ p) := by rw [Real.rpow_neg hT0.le, Real.rpow_natCast]; field_simp
    _ ≤ T ^ a * (1 + T) ^ (r + p) := mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg hT0.le _)

theorem large (hwf : ArchimedeanWhittaker.St_wf) (k3 : JacquetFunctionals.SmoothNormPolynomialGrowth) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (x : ℤ × ℂ) (a : ℝ) (N : ℕ) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := 2) (pr x), ∀ B, PBk K f B → ∀ (o : GL (Fin 2) ℝ) (τ : ℝˣ), IsUnitaryGL o → 1 ≤ ‖τ.val‖ →
      ‖Wf μ 1 (pr x) f (dg ![τ, 1] * o)‖ * (1 + ‖τ.val‖) ^ N ≤ C * B * ‖τ.val‖ ^ a := by
  obtain ⟨r, M, K, A, h⟩ := (hwf ℝ μ 2 1 hμ one_ne_zero (pr x)).2 0
  obtain ⟨p, hp⟩ := exists_nat_ge (-a)
  refine ⟨K (N + r + p), |A (N + r + p)|, abs_nonneg _, fun f hf B hB o τ ho hτ => ?_⟩
  choose B' hB' using fun N => GeneralLinearForms.Proofs₂.InducedSectionFunctionalIntegral.exB k3 (pr x) (K N) f hf
  have h1 := h 0 (by simp) f (by rw [shift_pair_zero]; exact hf) (fun j => if j = N + r + p then B else B' j)
    (fun j => by by_cases e : j = N + r + p
                 · subst e; simpa using hB
                 · simpa [e] using hB' j) 1 1 le_rfl bn1 (N + r + p) 1 ![τ, 1] o unipotent_one₃ ho
  have hg : hgt ![τ, 1] = ‖τ.val‖ := by
    unfold hgt
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, norm_one, inv_one, max_self, mul_one]
    exact max_eq_left ((inv_le_one_of_one_le₀ hτ).trans hτ)
  have hr : (rt ![τ, 1] 0).val = τ.val := by simp [rt]
  rw [shift_pair_zero, Fin.prod_univ_two, hg] at h1
  simp only [if_true, one_pow, mul_one, one_mul, Fin.val_zero, Fin.val_one, zero_add, one_lt_two, lt_irrefl, if_false, Nat.reduceAdd, hr] at h1
  refine mul_one_add_pow_le_mul_rpow_of_large _ _ _ B a N r p hτ (abs_nonneg _) (B0 hB) hp (h1.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (B0 hB)) (by positivity)

theorem zc (c : ℝˣ) (x : GL (Fin 2) ℝ) : x * dg (fun _ => c) = dg (fun _ => c) * x := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul]
  show (x.val * (diagonal fun _ => c.val : Matrix (Fin 2) (Fin 2) ℝ)) i j = ((diagonal fun _ => c.val : Matrix (Fin 2) (Fin 2) ℝ) * x.val) i j
  rw [mul_diagonal, diagonal_mul, mul_comm]

theorem central (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hwf : ArchimedeanWhittaker.St_wf) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (x : ℤ × ℂ) (f : GL (Fin 2) ℝ → ℂ) (hf : f ∈ NormalisedPrincipalSeries (pr x))
    (y : GL (Fin 2) ℝ) (t : Fin 2 → ℝˣ) (o : GL (Fin 2) ℝ) (hy : Uni y) :
    ‖Wf μ 1 (pr x) f (y * dg t * o)‖ = ‖(t 1).val‖ ^ (2 * x.2.re) * ‖Wf μ 1 (pr x) f (dg ![t 0 * (t 1)⁻¹, 1] * o)‖ := by
  have hT : 0 < ‖(t 1).val‖ := norm_pos_iff.mpr (t 1).ne_zero
  have e1 : dg t = dg (fun _ => t 1) * dg ![t 0 * (t 1)⁻¹, 1] := by
    rw [torusDiag_mul_apply]; congr 1; funext i; fin_cases i <;> simp
  rw [mul_assoc, ((hwf ℝ μ 2 1 hμ one_ne_zero (pr x)).1 f hf).2.1 y _ hy, norm_mul, addChar_norm_eq_one₂, one_mul, e1, mul_assoc]
  unfold Wf
  have e2 : (fun z => f (z * (dg (fun _ => t 1) * (dg ![t 0 * (t 1)⁻¹, 1] * o)))) =
      (∏ i : Fin 2, ch ((pr x).getD i 0) (t 1) * mp (t 1).val ((((2 : ℕ) : ℂ) - 1) / 2 - i.val)) • fun z => f (z * (dg ![t 0 * (t 1)⁻¹, 1] * o)) := by
    funext z
    rw [← mul_assoc, zc, mul_assoc, ← one_mul (dg _), hf.2 1 _ _ unipotent_one₃]; rfl
  rw [e2, map_smul, norm_smul]
  congr 1
  rw [Fin.prod_univ_two, norm_mul, norm_mul, norm_mul, (((hch ℝ).2.2.2.1 _).2.2 (t 1) 1).2.2.2.2.1, (((hch ℝ).2.2.2.1 _).2.2 (t 1) 1).2.2.2.2.1,
    norm_modulusPow_of_pos _ (modulus_pos_of_nonzero (t 1).ne_zero), norm_modulusPow_of_pos _ (modulus_pos_of_nonzero (t 1).ne_zero), mdR, ← Real.rpow_add hT, ← Real.rpow_add hT, ← Real.rpow_add hT]
  congr 1
  simp [pr]; ring

end GeneralLinearForms.Proofs₂.RankTwoWhittakerBound
