import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.LastRowVectorFields

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothLeftDerivatives
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.QuasiCharacterDerivative GeneralLinearForms.Proofs₂.LastRowVectorFields GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem stepC (x : CharacterEntry) (s : ℂ) (u : 𝕜) : CharacterLogDerivative 𝕜 x s u - I * CharacterLogDerivative 𝕜 x s (RCLike.I * u) = (dd 𝕜 : ℂ) * (rA 𝕜 x + s) * cc u := by
  obtain ⟨-, -, -, hdd⟩ := GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜
  unfold CharacterLogDerivative rA cc
  rw [RCLike.I_mul_re, RCLike.mul_im, RCLike.I_re, zero_mul, zero_add]
  rcases hdd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2 u, h2 RCLike.I]
    push_cast; ring
  · have him : RCLike.im (RCLike.I : 𝕜) = 1 := by
      rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
      · obtain ⟨y, hy⟩ := h2.2 Complex.I
        have := congrArg Complex.im hy
        unfold cc at this
        simp [RCLike.im_eq_zero h] at this
      · exact h
    rw [h1, him]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring

theorem main : St_k1 → LieDerivativeRules → ChainRuleAlongCurve → St_left := by
  intro _ _ _ 𝕜 _ n L f hf a g
  obtain ⟨Φ, H⟩ := rep_one hf.1
  let Lg : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 →ₗ[ℝ] ℂ :=
    { toFun := fun M => fderiv ℝ Φ (vl g) (uv (g.val * M))
      map_add' := fun M M' => by
        have : uv (g.val * (M + M')) = uv (g.val * M) + uv (g.val * M') := by
          show (g.val * (M + M') : Matrix _ _ 𝕜) = g.val * M + g.val * M'
          rw [mul_add]
        rw [this, map_add]
      map_smul' := fun r M => by
        have : uv (g.val * (r • M)) = r • uv (g.val * M) := by
          show (g.val * (r • M) : Matrix _ _ 𝕜) = r • (g.val * M)
          rw [Matrix.mul_smul]
        rw [this, map_smul]; rfl }
  have hLg : ∀ M, li M f g = Lg M := fun M => H.lieDeriv_eq_fderiv_of_rep M g
  set v : Fin (n + 1) → 𝕜 := fun l => g.val (Fin.last n) l with hv
  have hlin : ∀ (l : Fin (n + 1)) (w : 𝕜), Lg (single a l w) = (RCLike.re w : ℝ) * Lg (single a l 1) + (RCLike.im w : ℝ) * Lg (single a l RCLike.I) := by
    intro l w
    have e : (single a l w : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = RCLike.re w • single a l 1 + RCLike.im w • single a l RCLike.I := by
      rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add]
      congr 1
      rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one]
      exact (RCLike.re_add_im _).symm
    rw [e, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hsum : ∀ w : 𝕜, Lg (ScaledLastRowMatrix g a w) = ∑ l, Lg (single a l (w * v l)) := by
    intro w
    rw [← map_sum]
    congr 1
    ext i j
    rw [Matrix.sum_apply]
    unfold ScaledLastRowMatrix
    rw [of_apply, Finset.sum_eq_single j]
    · by_cases hi : i = a
      · subst hi; simp [hv]
      · simp [hi, Ne.symm hi]
    · intro k _ hk; simp [hk]
    · simp
  have hP : ∀ l, cc (v l) * (Lg (single a l 1) - I * Lg (single a l RCLike.I)) = Lg (single a l (1 * v l)) - I * Lg (single a l (RCLike.I * v l)) := by
    intro l
    rw [one_mul, hlin l (v l), hlin l (RCLike.I * v l), RCLike.I_mul_re, RCLike.mul_im, RCLike.I_re, zero_mul, zero_add]
    unfold cc
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
    · have h0 : Lg (single a l (RCLike.I : 𝕜)) = 0 := by rw [h]; simp
      rw [h0, RCLike.im_eq_zero h (v l)]
      push_cast; ring
    · rw [h]
      push_cast
      ring_nf
      rw [Complex.I_sq]; ring
  have hd0 : (Module.finrank ℝ 𝕜 : ℂ) ≠ 0 := by
    have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
    exact_mod_cast this.ne'
  have e1 : ∀ l, vv l g * dH a l f g = (Lg (single a l (1 * v l)) - I * Lg (single a l (RCLike.I * v l))) / (Module.finrank ℝ 𝕜 : ℂ) := by
    intro l
    rw [← hP l, ← hLg, ← hLg, mul_div_assoc]
    rfl
  simp only [e1]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hsum, ← hsum, ← hLg, ← hLg, liX L f hf, liX L f hf, one_mul]
  have hC := stepC (𝕜 := 𝕜) (L.getD n 0) ((((n + 1 : ℕ) : ℂ) - 1) / 2 - (n : ℂ)) (g.val (Fin.last n) a)
  have e2 : ∀ D1 D2 F : ℂ, D1 * F - I * (D2 * F) = (D1 - I * D2) * F := fun D1 D2 F => by ring
  rw [e2, hC]
  unfold kap vv
  have hdd : (dd 𝕜 : ℂ) = (Module.finrank ℝ 𝕜 : ℂ) := rfl
  rw [hdd]
  field_simp
  push_cast
  ring

end GeneralLinearForms.Proofs₂.SmoothLeftDerivatives
