import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.UniformIntegrability

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetWhittaker
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.LocalZetaEquation GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas

theorem gs : IsEntireGaussianDecay (fun s => cexp (s ^ 2)) := by
  refine ⟨(differentiable_id.pow 2).cexp, fun a b => ⟨Real.exp ((|a| + |b|) ^ 2), fun s h1 h2 => ?_⟩⟩
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h3 : |s.re| ≤ |a| + |b| := (abs_le_max_abs_abs h1 h2).trans (max_le (by linarith [abs_nonneg b]) (by linarith [abs_nonneg a]))
  have h4 : s.re ^ 2 ≤ (|a| + |b|) ^ 2 := by rw [← sq_abs s.re]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h5 : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  rw [h5]; nlinarith [sq_nonneg s.im]

theorem dprod (L : List CharacterEntry) : Differentiable ℂ (fun s : ℂ => ((L : Multiset CharacterEntry).map fun x => cexp ((s + x.2) ^ 2)).prod) ∧
    ∀ s : ℂ, ((L : Multiset CharacterEntry).map fun x => cexp ((s + x.2) ^ 2)).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons]
    exact ⟨(((differentiable_id.add_const a.2).pow 2).cexp).mul ih.1, fun s => mul_ne_zero (Complex.exp_ne_zero _) (ih.2 s)⟩

variable {𝕜 : Type} [RCLike 𝕜]

theorem leftFactor_eq_prod_mul_prod (L : List CharacterEntry) (s : ℂ) : GaussianGammaProductLeft 𝕜 ((L : Multiset CharacterEntry).map (· + ((0 : ℤ), (0 : ℂ)))) s =
    ((L : Multiset CharacterEntry).map fun x => cexp ((s + x.2) ^ 2)).prod * ((L : Multiset CharacterEntry).map fun x => iL 𝕜 (x.1, s + x.2)).prod := by
  have : (L : Multiset CharacterEntry).map (· + ((0 : ℤ), (0 : ℂ))) = L := by
    conv_rhs => rw [← Multiset.map_id (L : Multiset CharacterEntry)]
    exact Multiset.map_congr rfl fun x _ => add_zero x
  rw [this]; unfold GaussianGammaProductLeft; rw [Multiset.prod_map_mul]

theorem rightFactor_eq_prod_mul_prod (L : List CharacterEntry) (s : ℂ) : GaussianGammaProductRight 𝕜 ((L : Multiset CharacterEntry).map (· + ((0 : ℤ), (0 : ℂ)))) s =
    ((L : Multiset CharacterEntry).map fun x => cexp ((s + x.2) ^ 2)).prod * ((L : Multiset CharacterEntry).map fun x => iR 𝕜 (x.1, s + x.2)).prod := by
  have : (L : Multiset CharacterEntry).map (· + ((0 : ℤ), (0 : ℂ))) = L := by
    conv_rhs => rw [← Multiset.map_id (L : Multiset CharacterEntry)]
    exact Multiset.map_congr rfl fun x _ => add_zero x
  rw [this]; unfold GaussianGammaProductRight; rw [Multiset.prod_map_mul]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanWhittakerIntegrals.St_gi → ArchimedeanWhittakerIntegrals.EntireOfWeakEquation → ExistsRadialKernelOfMellin → WhittakerZetaEntireContinuation := by
  intro _ hkl _ hM hkin 𝕜 _ _ _ μ n H _ j L w hSD hGG
  have := hSD.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have := GeneralLinearForms.Proofs₂.UnitsHaarMeasure.borel₂ (𝕜 := 𝕜)
  have := haar (n := n) μ
  obtain ⟨σ₁, hσ⟩ := unif μ j w hGG.1
  obtain ⟨k₀, hk0, -, hMel⟩ := hkin 𝕜 μ _ hSD.1 gs
  obtain ⟨c, hc, hkl'⟩ := hkl 𝕜 μ hSD.1
  obtain ⟨hKL, hKR, hMl, -⟩ := hkl' 0 k₀ hk0 L
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨|σ₁| + 1, fun Ψ g => ?_⟩
  obtain ⟨Ψ', hΨ', -⟩ := GeneralLinearForms.Proofs₂.MatrixFourierTransform₃.main GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜 μ hSD n Ψ
  set PL : GL (Fin n) 𝕜 → ℂ := fun x => Ψ x.val * w (g * j x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) with hPL
  set PR : GL (Fin n) 𝕜 → ℂ := fun x => Ψ' x.val * w (g * j x⁻¹) * (md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ) with hPR
  obtain ⟨E, hE, hL, hR⟩ := hM 𝕜 μ hSD.1 (Mx n 𝕜) (Mx n 𝕜) (muM μ n n) (muM μ n n) lD (fun Y => (lD Y)⁻¹) (HaarDensityExtension PL) (HaarDensityExtension PR) _ _ (|σ₁| + 1) measurable_lD measurable_lD.inv hKL hKR
    (fun t ht => (hσ Ψ g _ t (by linarith [le_abs_self σ₁])).1)
    (fun t ht => by
      refine ((hσ Ψ' g (((n : ℝ) + 1) / 2) (-t) (by linarith [le_abs_self σ₁])).2).congr (Eventually.of_forall fun X => ?_)
      simp only
      rw [modulus_inv_val, Real.inv_rpow (md_pos (lD X).ne_zero).le, Real.rpow_neg (md_pos (lD X).ne_zero).le])
    (fun a => by
      have key := hGG.2 0 k₀ hk0 a Ψ g
      rw [← IG_eq_integral_UU μ PL (fun t => leftListKernel μ 0 k₀ L (a * t)), ← IG_eq_integral_UU μ PR (fun t => rightListKernel μ 0 k₀ L (a * t⁻¹))]
      convert key using 2
      · funext x; simp only [hPL]; ring
      · funext x; simp only [hPR]; have e : Ψ' x.val = MatrixFourierTransform₂ μ Ψ x.val := hΨ' _
        rw [e, div_eq_mul_inv a (dt x)]; ring) 0
  have hD : ∀ s : ℂ, c ^ L.length * ((L : Multiset CharacterEntry).map fun x => cexp ((s + x.2) ^ 2)).prod * cexp (s ^ 2) ≠ 0 := fun s =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) ((dprod L).2 s)) (Complex.exp_ne_zero _)
  refine ⟨fun s => E s / (c ^ L.length * ((L : Multiset CharacterEntry).map fun x => cexp ((s + x.2) ^ 2)).prod * cexp (s ^ 2)),
    hE.1.div (((differentiable_const _).mul (dprod L).1).mul (differentiable_id.pow 2).cexp) hD, fun s hs => ?_, fun s hs => ?_⟩
  · rw [eq_div_iff (hD s), ← hL s hs, (hMl s).1, leftFactor_eq_prod_mul_prod, hMel, ← IG_eq_integral_UU]
    have : GodementJacquetIntegralLeft μ j w Ψ (0, s) g = GeneralLinearIntegral μ fun y => PL y * ch (0, s) (dt y) := by
      unfold GodementJacquetIntegralLeft; congr 1; funext y; simp only [hPL]; ring
    rw [this]; ring
  · rw [eq_div_iff (hD s), ← hR s hs, (hMl s).2, rightFactor_eq_prod_mul_prod, hMel, ← IG_eq_integral_UU μ PR (fun t => ch (0, s) t⁻¹)]
    have : GodementJacquetIntegralRight μ j w (MatrixFourierTransform₂ μ Ψ) (0, s) g = GeneralLinearIntegral μ fun y => PR y * ch (0, s) (dt y)⁻¹ := by
      unfold GodementJacquetIntegralRight; congr 1; funext y; simp only [hPR]; have e : Ψ' y.val = MatrixFourierTransform₂ μ Ψ y.val := hΨ' _
      rw [ch0_inv, e]; ring
    rw [this]; ring

end GeneralLinearForms.Proofs₂.GodementJacquetWhittaker
