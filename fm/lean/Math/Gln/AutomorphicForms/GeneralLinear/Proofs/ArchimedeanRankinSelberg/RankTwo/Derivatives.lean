import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.RankTwo.UnipotentCurve

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankTwoWhittakerFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

theorem der (k1c : ChainRuleAlongCurve) {h : GL (Fin 2) ℝ → ℂ} (hh : Sm h) (s : ℝ) : HasDerivAt (fun u => h (wl 2 * nn u)) (li E h (wl 2 * nn s)) s := by
  have := k1c ℝ 2 h hh (fun u => wl 2 * nn u) _ s (curve s)
  rwa [ad_E] at this

theorem smooth_iterate_lieDeriv_two (k1 : St_k1) {h : GL (Fin 2) ℝ → ℂ} (hh : Sm h) (k : ℕ) : Sm ((li E)^[k] h) := by
  induction k generalizing h with
  | zero => exact hh
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih ((k1 ℝ 2 h h hh hh).2.2.2.2 E)

theorem iteratedDeriv_weyl_mul_unipotent (k1 : St_k1) (k1c : ChainRuleAlongCurve) {h : GL (Fin 2) ℝ → ℂ} (hh : Sm h) (k : ℕ) :
    iteratedDeriv k (fun u => h (wl 2 * nn u)) = fun u => ((li E)^[k] h) (wl 2 * nn u) := by
  induction k generalizing h with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun u => h (wl 2 * nn u)) = fun u => li E h (wl 2 * nn u) from funext fun s => (der k1c hh s).deriv,
      ih ((k1 ℝ 2 h h hh hh).2.2.2.2 E)]
    rfl

theorem cd (k1 : St_k1) (k1c : ChainRuleAlongCurve) {h : GL (Fin 2) ℝ → ℂ} (hh : Sm h) (k : ℕ) : ContDiff ℝ k (fun u => h (wl 2 * nn u)) := by
  have := contDiff_of_differentiable_iteratedDeriv (𝕜 := ℝ) (f := fun u => h (wl 2 * nn u)) (n := k) fun m _ => by
    rw [iteratedDeriv_weyl_mul_unipotent k1 k1c hh]; exact fun s => (der k1c (smooth_iterate_lieDeriv_two k1 hh m) s).differentiableAt
  exact_mod_cast this

theorem iterate_lieDeriv_mem_induced (k1d : InducedSpaceStability) {L : List CharacterEntry} {F : GL (Fin 2) ℝ → ℂ} (hF : F ∈ NormalisedPrincipalSeries L) (k : ℕ) : (li E)^[k] F ∈ NormalisedPrincipalSeries L := by
  induction k generalizing F with
  | zero => exact hF
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih ((k1d ℝ 2 L F F hF hF).2.1 E)

theorem functional_iterate_lieDeriv (k1d : InducedSpaceStability) {L : List CharacterEntry} (l : (GL (Fin 2) ℝ → ℂ) →ₗ[ℂ] ℂ) (hT : TpL 1 (NormalisedPrincipalSeries L) l) {F : GL (Fin 2) ℝ → ℂ} (hF : F ∈ NormalisedPrincipalSeries L) (k : ℕ) :
    l ((li E)^[k] F) = (2 * Real.pi * I) ^ k * l F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := hT _ (iterate_lieDeriv_mem_induced k1d hF k) 0 1 1 (by simp)
    rw [show li E ((li E)^[k] F) = li (single 0 1 1) ((li E)^[k] F) from rfl, this, ih, dd1]
    simp; ring

theorem mp_one (s : ℂ) : mp (1 : ℝ) s = 1 := by unfold mp md; simp

theorem pref (hch : ModulusCharacterKernelRules) (L : List CharacterEntry) (τ : ℝˣ) :
    (∏ i : Fin 2, ch (L.getD i 0) ((![1, τ] : Fin 2 → ℝˣ) i) * mp ((![1, τ] : Fin 2 → ℝˣ) i).val ((((2 : ℕ) : ℂ) - 1) / 2 - i.val)) =
      ch (L.getD 1 0) τ * mp τ.val (-1 / 2) := by
  rw [Fin.prod_univ_two]
  have h1 := ((hch ℝ).2.2.2.1 (L.getD 0 0)).2.1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Units.val_one, mp_one, h1, one_mul]
  congr 2; push_cast; ring

theorem mp_half (τ : ℝˣ) : mp τ.val (-1 / 2) * ((|τ.val| : ℝ) : ℂ) = mp τ.val (1 / 2) := by
  unfold mp md
  rw [dd1, pow_one, Real.norm_eq_abs]
  nth_rewrite 2 [← Real.exp_log (abs_pos.2 τ.ne_zero)]
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring

theorem unipotent_one_two : Uni (1 : GL (Fin 2) ℝ) := fun a b _ => by rw [Units.val_one, Matrix.one_apply]

theorem ctk (hlst : ExponentListShiftRules) {μ : Measure ℝ} (hl : IsLam (n := 2) μ 1 (lam μ 1)) (L : List CharacterEntry) : Ctk (NormalisedPrincipalSeries L) (lam (n := 2) μ (1 : ℝ) L) := by
  have hII0 : NormalisedPrincipalSeries (𝕜 := ℝ) (n := 2) (auxiliaryItem₄ L (0 : Fin 2 → ℂ)) = NormalisedPrincipalSeries L := by
    refine (hlst 2 L 0 0 0 0).2.2.2.2.2.2 ℝ _ fun i hi => ?_
    have := (hlst 2 L 0 0 0 0).2.1 ⟨i, hi⟩
    simp only [Pi.zero_apply, add_zero] at this
    exact this
  obtain ⟨N, C, hN0⟩ := hl.cts L 0
  refine ⟨N, C, fun u hu B hB => ?_⟩
  have := hN0 0 (by simp) u (by rw [hII0]; exact hu) B hB
  rwa [← hl.nrm L] at this

end GeneralLinearForms.Proofs₂.RankTwoWhittakerFormula
