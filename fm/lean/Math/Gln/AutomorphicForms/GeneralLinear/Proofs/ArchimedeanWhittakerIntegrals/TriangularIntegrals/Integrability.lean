import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.CyclicConjugation

open Filter Complex Matrix MeasureTheory Set Function
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth

theorem main : ModulusCharacterKernelRules → St_dec → St_v3 := by
  intro hch hdec 𝕜 _ _ _ μ hμ n r h c W k hW hk a g
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨-, -, -, -, -, -, -, hK⟩ := hch 𝕜
  set e : ℝ := -((n : ℝ) - 1) / 2 - 1 with he
  have hd' := hdec 𝕜 n c W hW
  constructor
  · set k' : Fin r → 𝕜ˣ → ℂ := fun i t => k i (a i * t) with hk'
    have kd : ∀ i, IsRapidDecayAtZeroAndInfinity (k' i) := fun i => (hK (k i) (hk i)).2.2.1 (a i)
    have key := genI (Measure.pi fun _ : Tri r => μ) W hW.1 hd' (LowerTriangularBlockExtension : (Tri r → 𝕜) → Mx n 𝕜) continuous_leftMatrix (kp k' e) (NonzeroDiagonalSet r) isOpen_nonzeroDiagonal (fun b hb => isUnit_AL b hb)
      (continuousOn_diagonalKernel k' (fun i => (kd i).1) e) (diagonalKernel_eq_zero_of_not_mem k' e) (fun b hb => lq_gm_AL h b hb) (norm_le_norm_AL h.le)
      (fun M => by obtain ⟨K, hK'⟩ := exists_diagonalKernel_mul_pow_le k' kd e M; exact ⟨K, fun b hb => by rw [hd_AL_eq_prod h.le]; exact hK' b hb⟩) g
    refine key.congr (Eventually.of_forall fun b => ?_)
    by_cases hb : b ∈ NonzeroDiagonalSet r
    · show W (gm (LowerTriangularBlockExtension b) * g) * kp k' e b = L4 h.le W k a g b
      rw [← up_lw_eq_gm_AL h.le b hb]; rfl
    · show W (gm (LowerTriangularBlockExtension b) * g) * kp k' e b = W (up h.le (lw b) * g) * kp k' e b
      rw [diagonalKernel_eq_zero_of_not_mem k' e b hb, mul_zero, mul_zero]
  · set k' : Fin r → 𝕜ˣ → ℂ := fun i t => k i (eps 𝕜 n * a i * t) with hk'
    have kd : ∀ i, IsRapidDecayAtZeroAndInfinity (k' i) := fun i => (hK (k i) (hk i)).2.2.1 (eps 𝕜 n * a i)
    have hm : ((Measure.pi fun _ : Tri r => μ).prod (muM μ r (n - r - 1))).IsAddHaarMeasure := by
      unfold muM
      have i1 : (Measure.pi fun _ : Fin (n - r - 1) => μ).IsAddHaarMeasure := inferInstance
      have i2 : SigmaFinite (Measure.pi fun _ : Fin (n - r - 1) => μ) := inferInstance
      have i3 : (Measure.pi fun _ : Fin r => Measure.pi fun _ : Fin (n - r - 1) => μ).IsAddHaarMeasure := inferInstance
      have i4 : (Measure.pi fun _ : Tri r => μ).IsAddHaarMeasure := inferInstance
      have i5 : SigmaFinite (Measure.pi fun _ : Tri r => μ) := inferInstance
      have i6 : SigmaFinite (Measure.pi fun _ : Fin r => Measure.pi fun _ : Fin (n - r - 1) => μ) := inferInstance
      infer_instance
    have key := genI ((Measure.pi fun _ : Tri r => μ).prod (muM μ r (n - r - 1))) W hW.1 hd' (RotatedTriangularBlockMatrix : E2 𝕜 n r → Mx n 𝕜) continuous_AR (fun p => kp k' e p.1) (Prod.fst ⁻¹' NonzeroDiagonalSet r)
      (isOpen_nonzeroDiagonal.preimage continuous_fst) (fun p hp => isUnit_AR h p hp)
      ((continuousOn_diagonalKernel k' (fun i => (kd i).1) e).comp continuous_fst.continuousOn fun p hp => hp) (fun p hp => diagonalKernel_eq_zero_of_not_mem k' e p.1 hp) (fun p hp => lq_gm_AR h p hp) (norm_le_norm_AR h)
      (fun M => by obtain ⟨K, hK'⟩ := exists_diagonalKernel_mul_pow_le k' kd e M; exact ⟨K, fun p hp => by rw [hd_AR_eq_prod h.le]; exact hK' p.1 hp⟩) (sg n ^ r * g)
    refine key.congr (Eventually.of_forall fun p => ?_)
    by_cases hb : p.1 ∈ NonzeroDiagonalSet r
    · show W (gm (RotatedTriangularBlockMatrix p) * (sg n ^ r * g)) * kp k' e p.1 = R4 W k a g p
      rw [← mul_assoc, ← sg_pow_mul_gm_Hm h p hb, ← hY_lw_eq_gm_Hm p hb]; rfl
    · show W (gm (RotatedTriangularBlockMatrix p) * (sg n ^ r * g)) * kp k' e p.1 = W (sg n ^ r * hY (lw p.1) p.2 * g) * kp k' e p.1
      rw [diagonalKernel_eq_zero_of_not_mem k' e p.1 hb, mul_zero, mul_zero]

end GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability
