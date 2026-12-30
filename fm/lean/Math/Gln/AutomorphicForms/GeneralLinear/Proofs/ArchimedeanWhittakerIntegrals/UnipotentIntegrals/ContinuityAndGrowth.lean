import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.MatrixNormLowerBound

open Filter Complex Matrix MeasureTheory Set Function
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem pmL (π : Equiv.Perm (Fin n)) (B : Matrix (Fin n) (Fin n) 𝕜) :
    (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix π (Equiv.refl _) * B = B.submatrix π id := by
  have := Matrix.submatrix_mul_equiv (1 : Matrix (Fin n) (Fin n) 𝕜) B π (Equiv.refl _) id
  simpa using this

theorem pmR (π : Equiv.Perm (Fin n)) (B : Matrix (Fin n) (Fin n) 𝕜) :
    B * (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix (Equiv.refl _) π = B.submatrix id π := by
  have := Matrix.submatrix_mul_equiv B (1 : Matrix (Fin n) (Fin n) 𝕜) id (Equiv.refl _) π
  simpa using this

theorem bn_sg_mul (R : ℝ) (g : GL (Fin n) 𝕜) (h : HasEntriesBoundedBy R g) : HasEntriesBoundedBy R (sg n * g) := by
  intro a b
  have v : (sg n * g).val = g.val.submatrix (finRotate n) id := pmL (finRotate n) g.val
  have i : (sg n * g).inv = g.inv.submatrix id (finRotate n) := pmR (finRotate n) g.inv
  rw [v, i]
  exact ⟨(h _ _).1, (h _ _).2⟩

theorem rel (j : ℕ) (hn : j + 2 ≤ n) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) (hp : p.1 ≠ 0) :
    (sg n * gm (Au j p) : GL (Fin n) 𝕜) = gm (RotatedFirstRowMatrix j p) * sg n := by
  have hv := (isUnit_Av_and_prod_diag_eq j hn p hp).1
  have es : (of (RotatedFirstRowMatrix j p) : Matrix (Fin n) (Fin n) 𝕜) = (of (Au j p)).submatrix (finRotate n) (finRotate n) := rfl
  have hu : IsUnit (of (Au j p : Mx n 𝕜)) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hv ⊢
    rwa [es, Matrix.det_submatrix_equiv_self] at hv
  apply Units.ext
  show (sg n : GL (Fin n) 𝕜).val * (gm (Au j p)).val = (gm (RotatedFirstRowMatrix j p)).val * (sg n : GL (Fin n) 𝕜).val
  rw [gm_val' _ hu, gm_val' _ hv, es]
  show (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix (finRotate n) (Equiv.refl _) * _ =
    _ * (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix (finRotate n) (Equiv.refl _)
  rw [pmL, Matrix.submatrix_mul_equiv, mul_one]; rfl

theorem main : ModulusCharacterKernelRules → St_dec → St_c3 := by
  intro hch hdec 𝕜 _ _ _ μ hμ n c W k hWT hk j hn a
  have := hμ
  have hKD : ∀ a : 𝕜ˣ, IsRapidDecayAtZeroAndInfinity fun t => k (a * t) := ((hch 𝕜).2.2.2.2.2.2.2 k hk).2.2.1
  obtain ⟨C1, M1, hC1, i1, c1, b1⟩ := gen μ W hWT.1 (hdec 𝕜 n c W hWT) (fun p => gm (FirstColumnMatrix₄ j p))
    (gm_cont _ (Ac_cont j) _ fun p hp => (Ac_all j hn p hp).1) (Ac_lq j hn)
    (fun p hp => by simpa only [gm_val _ (Ac_all j hn p hp).1] using (Ac_all j hn p hp).2) (Ac_norm j hn)
    (ka (fun t => k (a * t)) (-((n : ℝ) - 1) / 2 - 1)) (ka0 _ _) (continuousOn_twisted_kernel_ne_zero _ (hKD a).1 _) (kab _ (hKD a) _) 1
    (fun R g h => by rwa [one_mul])
  obtain ⟨C2, M2, hC2, i2, c2, b2⟩ := gen μ W hWT.1 (hdec 𝕜 n c W hWT) (fun p => gm (RotatedFirstRowMatrix j p))
    (gm_cont _ (continuous_rotatedFirstRowMatrix j) _ fun p hp => (isUnit_Av_and_prod_diag_eq j hn p hp).1) (lq_gm_Av j hn)
    (fun p hp => by simpa only [gm_val _ (isUnit_Av_and_prod_diag_eq j hn p hp).1] using (isUnit_Av_and_prod_diag_eq j hn p hp).2) (norm_le_norm_gm_Av j hn)
    (ka (fun t => k (eps 𝕜 n * a * t)) (-((n : ℝ) - 1) / 2 + j - 1)) (ka0 _ _) (continuousOn_twisted_kernel_ne_zero _ (hKD _).1 _) (kab _ (hKD _) _) (sg n) bn_sg_mul
  have e1 : ∀ g, WeightedTranslateIntegrand W (fun p => gm (FirstColumnMatrix₄ j p)) (ka (fun t => k (a * t)) (-((n : ℝ) - 1) / 2 - 1)) 1 g = L3 W k a g j := by
    intro g; funext p
    unfold WeightedTranslateIntegrand L3 ka
    rw [one_mul, cj_eq_gm_firstColumnMatrix, mul_assoc]
  have e2 : ∀ g, WeightedTranslateIntegrand W (fun p => gm (RotatedFirstRowMatrix j p)) (ka (fun t => k (eps 𝕜 n * a * t)) (-((n : ℝ) - 1) / 2 + j - 1)) (sg n) g = R3 W k a g j := by
    intro g; funext p
    unfold WeightedTranslateIntegrand R3 ka
    by_cases hp : p.1 = 0
    · simp [hp, uk]
    · rw [uj_eq_gm_firstRowMatrix, rel j hn p hp, mul_assoc, mul_assoc]
  simp only [e1] at i1 c1 b1
  simp only [e2] at i2 c2 b2
  refine ⟨fun g => ⟨i1 g, i2 g⟩, c1, c2, max C1 C2, max M1 M2, fun g R hR hg => ⟨?_, ?_⟩⟩
  · exact (b1 g R hR hg).trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hR (le_max_left _ _)) (by positivity)
      (hC1.trans (le_max_left _ _)))
  · exact (b2 g R hR hg).trans (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hR (le_max_right _ _)) (by positivity)
      (hC2.trans (le_max_right _ _)))

end GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth
