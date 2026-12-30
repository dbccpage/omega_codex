import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.SquareIntegrals.RightIntegrand

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightSquareIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LeftTriangularIntegral GeneralLinearForms.Proofs₂.LeftSquareIntegral

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → St_tor → NearCentreMajorantRight := by
  intro _ hiw htor μ hSD r ν hν W W' e ε A _ _ hTB hε he hUn a b ha
  have hμ := hSD.1
  have := hν.1
  set F : GL (Fin r) ℝ → ℂ := fun x => ((‖W' x‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ x‖) ^ A : ℝ) : ℂ) * mp x.val.det (1 - ε) with hFd
  have hF : INi μ ν F := hUn
  obtain ⟨N, hN⟩ := htor ℝ μ hμ r (2 * |a| + 1 + 2 * ε)
  set q : Fin r → ℝ := fun i => 2 * e i.val + 2 * a - 1 + ε with hq
  have hI := hN q fun i => by
    have h1 := (abs_lt.1 (he i.val)).1
    have h2 := (abs_lt.1 (he i.val)).2
    have h3 := le_abs_self a
    simp only [hq]
    constructor <;> linarith
  set K : ℕ := ⌈2 * (b - a)⌉₊ with hK
  obtain ⟨C, hC⟩ := hTB (A + r * (N + K))
  refine ⟨fun p => (‖inI F p.1 p.2‖ + C ^ 2 * ∏ i, md (p.2 i) ^ (q i - 1) * ((1 + ‖p.2 i‖) ^ N)⁻¹) / 2, ?_, ?_⟩
  · exact ((Integrable.norm hF).add ((hI.const_mul (C ^ 2)).comp_snd ν)).div_const 2
  · intro s ha' hb' p hp
    by_cases h : ∀ i, p.2 i ≠ 0
    swap
    · have : inI (archZetaIntegrand r.le_succ W W' s) p.1 p.2 = 0 := by unfold inI; rw [dif_neg h]
      rw [this, norm_zero]
      have : 0 ≤ ∏ i, md (p.2 i) ^ (q i - 1) * ((1 + ‖p.2 i‖) ^ N)⁻¹ :=
        prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (by rw [modulus_real_eq_norm]; exact norm_nonneg _) _) (by positivity)
      positivity
    set T : Fin r → ℝˣ := fun i => Units.mk0 _ (h i) with hT
    have hp2 : p.2 = fun i => (T i).val := rfl
    have hu : ∀ i, 0 < ‖(T i).val‖ := fun i => norm_pos_iff.2 (T i).ne_zero
    set ρ : ℝ := ∏ i ∈ range (r + 1), gq (r + 1) (uu T) i with hρd
    have hρ1 : 1 ≤ ρ := by
      simpa using Finset.prod_le_prod₀ (s := range (r + 1)) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (fun i _ => one_le_gq (r + 1) (uu T) (zero_lt_uu T) i)
    have hρj : ∀ j : Fin r, 1 + ‖(T j).val‖ ≤ ρ := fun j => by
      have := chain1 (r + 1) r (by omega) (uu T) (zero_lt_uu T) (fun k hk => by unfold uu; rw [dif_neg (by omega)]) j.val j.isLt
      have e1 : uu T j.val = ‖(T j).val‖ := by unfold uu; rw [dif_pos j.isLt]
      rwa [e1] at this
    have hl := lastRow_le_bound hiw T p.1 hp (ρ - 1) (by linarith) (fun j => by have := hρj j; linarith)
    have w1 := hC 1 (TT (r + 1) T) (up r.le_succ p.1) uni_one (TelescopingExponentProduct₂.unitary_up p.1 hp)
    rw [← gW, prodL, prod_modulus_TT_rpow] at w1
    set l : ℝ := 1 + ‖ArchimedeanWhittaker.lastRow₃ (dg T * p.1)‖ with hld
    have hl0 : 0 < l := by rw [hld]; positivity
    have hYb := sq_mul_prod_rpow_le_prod_mul_inv r A N K (fun i => ‖(T i).val‖) (fun i => e i.val + (r : ℝ) / 2 - i.val) (fun i => 2 * s.re - 2 + ε + 2 * i.val - r) q ρ _ l C (2 * (s.re - a)) hu hρ1 hρj
      (norm_nonneg _) hl0.le (by rw [hld]; linarith) w1 (fun i => by simp only [hq]; ring) (by linarith)
      ((by linarith : 2 * (s.re - a) ≤ 2 * (b - a)).trans (Nat.le_ceil _))
    have hz := norm_right_integrand_eq W W' s p.1 hp T
    have hxf := xform W' ε A p.1 hp T
    rw [← hp2] at hz hxf
    have hsq := sq_mul_prod_rpow_eq_mul r (fun i => ‖(T i).val‖) (fun i => s.re - 1 / 2 + 2 * i.val - r) (fun i => (1 - ε) + 2 * i.val - r) (fun i => 2 * s.re - 2 + ε + 2 * i.val - r) hu
      (fun i => by ring) ‖W (up r.le_succ (dg T * p.1))‖ ‖W' (dg T * p.1)‖ (l ^ A) (by positivity)
    rw [← hz, ← hxf] at hsq
    have h3 := le_mean_of_sq_eq_mul _ _ _ (norm_nonneg _) (norm_nonneg _) (by positivity) hsq
    refine h3.trans ?_
    have : ∏ i, md (p.2 i) ^ (q i - 1) * ((1 + ‖p.2 i‖) ^ N)⁻¹ = ∏ i, ‖(T i).val‖ ^ (q i - 1) * ((1 + ‖(T i).val‖) ^ N)⁻¹ :=
      prod_congr rfl fun i _ => by rw [modulus_real_eq_norm]; rfl
    show _ ≤ (‖inI F p.1 p.2‖ + C ^ 2 * ∏ i, md (p.2 i) ^ (q i - 1) * ((1 + ‖p.2 i‖) ^ N)⁻¹) / 2
    rw [this, hFd]
    linarith

end GeneralLinearForms.Proofs₂.RightSquareIntegral
