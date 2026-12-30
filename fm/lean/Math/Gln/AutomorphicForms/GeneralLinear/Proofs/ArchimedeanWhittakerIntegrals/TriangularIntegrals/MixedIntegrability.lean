import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.MixedMatrixNorm

open Filter Complex Matrix MeasureTheory Set Function
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularMixedIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability

theorem main : ModulusCharacterKernelRules → St_dec → MixedIntegrandIntegrable := by
  intro hch hdec 𝕜 _ _ _ μ hμ n r h c W k k₀ hW hk hk₀ a a₀ e g
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have := hμ
  obtain ⟨-, -, -, -, -, -, -, hK⟩ := hch 𝕜
  set e' : ℝ := -((n : ℝ) - 1) / 2 - 1 with he
  have hd' := hdec 𝕜 n c W hW
  set k' : Fin r → 𝕜ˣ → ℂ := fun i t => k i.succ (a i.succ * t) with hk'
  set k0' : 𝕜ˣ → ℂ := fun t => k₀ (a₀ * t) with hk0'
  have kd : ∀ i, IsRapidDecayAtZeroAndInfinity (k' i) := fun i => (hK _ (hk i.succ)).2.2.1 _
  have kd0 : IsRapidDecayAtZeroAndInfinity k0' := (hK _ hk₀).2.2.1 _
  have hm : ((Measure.pi fun _ : Tri r => μ).prod (μ.prod (Measure.pi fun _ : Fin (n - 2 - r) => μ))).IsAddHaarMeasure := by
    have i0 := haar (l := n - 2 - r) μ
    have i4 : (Measure.pi fun _ : Tri r => μ).IsAddHaarMeasure := inferInstance
    exact Measure.prod.instIsAddHaarMeasure _ _
  have key := genI ((Measure.pi fun _ : Tri r => μ).prod (μ.prod (Measure.pi fun _ : Fin (n - 2 - r) => μ))) W hW.1 hd'
    (MixedRowMatrix : E3 𝕜 n r → Mx n 𝕜) continuous_mixedRowMatrix (fun p => kp k' e' p.1 * ka k0' e p.2.1) (S3 𝕜 n r) S3_open (isUnit_mixedRowMatrix h)
    (((continuousOn_diagonalKernel k' (fun i => (kd i).1) e').comp continuous_fst.continuousOn (fun p hp => hp.1)).mul
      ((continuousOn_twisted_kernel_ne_zero k0' kd0.1 e).comp (continuous_fst.comp continuous_snd).continuousOn fun p hp => hp.2))
    (fun p hp => by
      by_cases h1 : p.1 ∈ NonzeroDiagonalSet r
      · have h2 : p.2.1 = 0 := by by_contra h2; exact hp ⟨h1, h2⟩
        simp only [h2, ka0, mul_zero]
      · simp only [diagonalKernel_eq_zero_of_not_mem k' e' p.1 h1, zero_mul])
    (lq_gm_mixedRowMatrix h) (norm_le_norm_mixedRowMatrix h)
    (fun M => by
      obtain ⟨K1, h1⟩ := exists_diagonalKernel_mul_pow_le k' kd e' M
      obtain ⟨K2, h2⟩ := kab k0' kd0 e M
      refine ⟨K1 * K2, fun p hp => ?_⟩
      rw [hd_mixedRowMatrix_eq_prod_max h p hp, norm_mul, mul_pow]
      have a1 := h1 p.1 hp.1
      have a2 := h2 p.2.1 hp.2
      calc _ = (‖kp k' e' p.1‖ * (∏ i : Fin r, max ‖p.1 (dgT i)‖ ‖p.1 (dgT i)‖⁻¹) ^ M) * (‖ka k0' e p.2.1‖ * (max ‖p.2.1‖ ‖p.2.1‖⁻¹) ^ M) := by ring
        _ ≤ K1 * K2 := mul_le_mul a1 a2 (by positivity) (le_trans (by positivity) a1))
    (sg n * g)
  refine key.congr (Eventually.of_forall fun p => ?_)
  show W (gm (MixedRowMatrix p) * (sg n * g)) * (kp k' e' p.1 * ka k0' e p.2.1) =
    W (up (by omega) (lw p.1) * (sg n * uj r p.2.1 p.2.2 * g)) * kp k' e' p.1 * ka k0' e p.2.1
  by_cases hp : p ∈ S3 𝕜 n r
  · have e1 : gm (MixedRowMatrix p) * (sg n * g) = up (by omega) (lw p.1) * (sg n * uj r p.2.1 p.2.2 * g) := by
      rw [gm_mixedRowMatrix_eq_mul h p hp, ← up_lw_eq_gm_AL (by omega) p.1 hp.1, uj_eq_gm_firstRowMatrix r p.2, rel r (by omega) p.2 hp.2]; simp only [mul_assoc]
    rw [e1]; ring
  · have : kp k' e' p.1 * ka k0' e p.2.1 = 0 := by
      by_cases h1 : p.1 ∈ NonzeroDiagonalSet r
      · have h2 : p.2.1 = 0 := by by_contra h2; exact hp ⟨h1, h2⟩
        simp only [h2, ka0, mul_zero]
      · simp only [diagonalKernel_eq_zero_of_not_mem k' e' p.1 h1, zero_mul]
    rw [mul_assoc, this, mul_zero, mul_zero]

end GeneralLinearForms.Proofs₂.TriangularMixedIntegrability
