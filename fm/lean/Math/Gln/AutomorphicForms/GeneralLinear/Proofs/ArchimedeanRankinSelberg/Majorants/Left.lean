import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.PolynomialIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeftMajorant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → WhittakerBlockPolynomialBound → St_tor → DualZetaMajorantFarLeft := by
  intro _ hvb htor 𝕜 _ _ _ μ hμ n r hr ν hν r₀ r₁ B₀ B₁ M₀ M₁
  have hprop := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨c, hc⟩ := hvb 𝕜 n r hr r₀ B₀ M₀
  obtain ⟨Nt, hNt⟩ := htor 𝕜 μ hμ r 1
  set K₀ : ℕ := Module.finrank ℝ (Fin r → Fin (n - r - 1) → 𝕜) + 1 with hK
  have hd : 1 ≤ dd 𝕜 := by
    have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
    exact Module.finrank_pos
  refine ⟨2 * n + ((c + r₁ + K₀ + Nt : ℕ) : ℝ), fun R a b hb => ?_⟩
  set N₁ : ℕ := ⌈((c + r₁ : ℕ) : ℝ) + dd 𝕜 * (|a| + n)⌉₊ with hN₁
  obtain ⟨C, M, hCM⟩ := hc (r * N₁ + c + K₀)
  set D : ℝ := B₁ 0 * (max R 1) ^ M₁ 0 with hD
  refine ⟨fun p => |C| * |D| * (2 ^ (c + r₁ + K₀ + Nt)) ^ r * (∏ i, ((1 + ‖p.1.2 i‖) ^ Nt)⁻¹) * ((1 + ‖p.2‖) ^ K₀)⁻¹, M, ?_, ?_⟩
  · have ht : Integrable (fun t : Fin r → 𝕜 => ∏ i, ((1 + ‖t i‖) ^ Nt)⁻¹) (Measure.pi fun _ => μ) := by
      have := hNt (fun _ => 1) (fun _ => ⟨one_pos, le_refl _⟩)
      simpa using this
    have := hν.1
    have h1 : Integrable (fun q : GL (Fin r) 𝕜 × (Fin r → 𝕜) => (|C| * |D| * (2 ^ (c + r₁ + K₀ + Nt)) ^ r) * ∏ i, ((1 + ‖q.2 i‖) ^ Nt)⁻¹)
        (ν.prod (Measure.pi fun _ => μ)) := (integrable_const (μ := ν) (|C| * |D| * (2 ^ (c + r₁ + K₀ + Nt)) ^ r)).mul_prod ht
    have : SFinite (muM μ r (n - r - 1)) := by
      unfold muM
      have : SigmaFinite (Measure.pi fun _ : Fin (n - r - 1) => μ) := inferInstance
      infer_instance
    exact h1.mul_prod (integrable_inv_one_add_norm_pow_matrix μ hμ r (n - r - 1))
  · intro W W' hW hW' y z B s hB hy hz ha hb' p hp
    have hB0 : 0 ≤ B ^ M := by positivity
    unfold inI
    split_ifs with h
    swap
    · rw [norm_zero]; positivity
    set T : Fin r → 𝕜ˣ := fun i => Units.mk0 _ (h i) with hT
    have hTv : ∀ i, ‖p.1.2 i‖ = ‖(T i).val‖ := fun i => rfl
    simp only [hTv]
    unfold dualZetaUnipotentIntegrand
    rw [mul_assoc, norm_mul, norm_mul, show (∏ i, mp (p.1.2 i) (2 * (i.val : ℂ) - r)) = ∏ i, mp (T i).val ((fun i : Fin r => 2 * (i.val : ℂ) - r) i) from rfl, nrm_prod T p.1.1 hp]
    beta_reduce
    have hu : ∀ i, 0 < ‖(T i).val‖ := fun i => norm_pos_iff.2 (T i).ne_zero
    have hρ : ∀ i (h : i.val + 1 < r), ‖(rt T i).val‖ = ‖(T i).val‖ / ‖(T ⟨i.val + 1, h⟩).val‖ := fun i h => by
      simp [rt, h, div_eq_mul_inv]
    have w1 := hCM W hW T p.2 p.1.1 y B hp hB hy
    have hz' : HasEntriesBoundedBy (max R 1) z := fun a b => ⟨((hz a b).1).trans (le_max_left _ _), ((hz a b).2).trans (le_max_left _ _)⟩
    have u1 : Uni (1 : GL (Fin r) 𝕜) := fun a b _ => by simp [Matrix.one_apply]
    have w2 := hW'.2.2 z (max R 1) (le_max_right _ _) hz' 0 1 T p.1.1 u1 hp
    simp only [pow_zero, ite_self, prod_const_one, mul_one, one_mul] at w2
    have hrn : (r : ℝ) < n := by exact_mod_cast hr
    refine asm r c r₁ K₀ Nt N₁ (dd 𝕜) hd (fun i => ‖(T i).val‖) _ _ _ ‖p.2‖ _ _ C D (B ^ M) hu
      (one_le_prod_one_add_ite r _ (fun i => ‖(rt T i).val‖) (fun i => (hu i).le) (fun i => norm_nonneg _))
      (chain r _ (fun i => ‖(rt T i).val‖) hu hρ) (by linarith [norm_nonneg (fun a k => (T a).val⁻¹ * p.2 a k)])
      (norm_nonneg _) (norm_nonneg _) hB0 (norm_nonneg _) w1 w2 (one_add_norm_le_rescaled_mul_prod r _ T p.2) (fun i => ?_) (fun i => ?_)
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have e : (s - ((n : ℂ) - r) / 2).re + (2 * (i.val : ℂ) - r).re = s.re - ((n : ℝ) - r) / 2 + (2 * i.val - r) := by simp
      rw [e]
      have hN := Nat.le_ceil (((c + r₁ : ℕ) : ℝ) + dd 𝕜 * (|a| + n))
      rw [← hN₁] at hN
      have hdd : (0 : ℝ) ≤ dd 𝕜 := Nat.cast_nonneg _
      have : -(|a| + n) ≤ s.re - ((n : ℝ) - r) / 2 + (2 * i.val - r) := by
        have := neg_abs_le a
        linarith
      nlinarith
    · have hi : (i.val : ℝ) < r := by exact_mod_cast i.isLt
      have e : (s - ((n : ℂ) - r) / 2).re + (2 * (i.val : ℂ) - r).re = s.re - ((n : ℝ) - r) / 2 + (2 * i.val - r) := by simp
      rw [e]
      linarith

end GeneralLinearForms.Proofs₂.LeftMajorant
