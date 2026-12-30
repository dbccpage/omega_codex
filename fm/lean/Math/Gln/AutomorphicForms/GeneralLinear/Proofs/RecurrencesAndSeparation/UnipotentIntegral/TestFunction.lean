import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.UnipotentIntegral.TriangularCoordinates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalUnipotentIntegral₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis

variable {K : Type} [NormedField K] {n : ℕ}

def gH : (Fin n → K) × (Off n → K) ≃ₜ (Tri n → K) where
  toFun := glue
  invFun := split
  left_inv := split_glue
  right_inv := glue_split
  continuous_toFun := by
    refine continuous_pi fun x => ?_
    by_cases h : x.1.1 = x.1.2
    · simp only [glue, dif_pos h]; fun_prop
    · simp only [glue, dif_neg h]; fun_prop
  continuous_invFun := by unfold split; fun_prop

def th (Φ : (Fin n → K) × (Off n → K) → ℂ) (d : Fin n → K) : ℂ := if ∀ i : Fin n, i.val ≠ 0 → d i ≠ 0 then Φ (d, xi d) else 0

theorem th_bd {Φ : (Fin n → K) × (Off n → K) → ℂ} {R : ℝ} (hR : ∀ p, Φ p ≠ 0 → ‖p‖ ≤ R) {d : Fin n → K} (h : th Φ d ≠ 0) :
    ‖d‖ ≤ R ∧ ∀ i : Fin n, i.val ≠ 0 → R⁻¹ ≤ ‖d i‖ := by
  unfold th at h
  split_ifs at h with h0
  · have h1 := hR _ h
    refine ⟨(norm_fst_le _).trans h1, fun i hi => ?_⟩
    have hlt : (⟨i.val - 1, by omega⟩ : Fin n) < i := Fin.lt_def.2 (by simp; omega)
    have h2 : ‖xi d ⟨(⟨i.val - 1, by omega⟩, i), hlt⟩‖ ≤ R := (norm_le_pi_norm _ _).trans ((norm_snd_le (d, xi d)).trans h1)
    have h3 : xi d ⟨(⟨i.val - 1, by omega⟩, i), hlt⟩ = (d i)⁻¹ := if_pos (by simp; omega)
    rw [h3, norm_inv] at h2
    have hp : 0 < ‖d i‖ := norm_pos_iff.2 (h0 i hi)
    exact (inv_le_comm₀ hp (lt_of_lt_of_le (inv_pos.2 hp) h2)).1 h2 |>.trans' le_rfl
  · exact absurd rfl h

theorem xi_cont {d : Fin n → K} (h : ∀ i : Fin n, i.val ≠ 0 → d i ≠ 0) : ContinuousAt (fun d : Fin n → K => (d, xi d)) d := by
  refine continuousAt_id.prodMk (continuousAt_pi.2 fun j => ?_)
  by_cases e : j.1.1.val + 1 = j.1.2.val
  · simp only [xi, if_pos e]
    exact (continuousAt_apply _ _).inv₀ (h _ (by omega))
  · simp only [xi, if_neg e]
    exact continuousAt_const

theorem th_lc {Φ : (Fin n → K) × (Off n → K) → ℂ} (hΦ : IsLocallyConstant Φ) {R : ℝ} (hR : ∀ p, Φ p ≠ 0 → ‖p‖ ≤ R) (R0 : 0 < R) :
    IsLocallyConstant (th Φ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro d
  by_cases h : ∀ i : Fin n, i.val ≠ 0 → d i ≠ 0
  · have hU : IsOpen {d : Fin n → K | ∀ i : Fin n, i.val ≠ 0 → d i ≠ 0} := by
      simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => isOpen_ne.preimage (continuous_apply i)
    have h1 := (xi_cont h).eventually (hΦ.eventually_eq (d, xi d))
    filter_upwards [h1, hU.mem_nhds h] with d' e1 e2
    unfold th
    rw [if_pos h, if_pos e2, e1]
  · have h' := h
    push Not at h'
    obtain ⟨i, hi, di⟩ := h'
    have hc : ∀ᶠ d' : Fin n → K in 𝓝 d, ‖d' i‖ < R⁻¹ := by
      have : Continuous fun d' : Fin n → K => ‖d' i‖ := by fun_prop
      exact this.continuousAt.eventually (gt_mem_nhds (by simpa [di] using R0))
    filter_upwards [hc] with d' e
    have z : th Φ d = 0 := if_neg h
    rw [z]
    by_contra hne
    exact absurd ((th_bd hR hne).2 i hi) (not_le.2 e)

theorem bd_of {X : Type} [NormedAddCommGroup X] {Φ : X → ℂ} (h : HasCompactSupport Φ) : ∃ R : ℝ, 0 < R ∧ ∀ p, Φ p ≠ 0 → ‖p‖ ≤ R := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.exists_norm_le
  exact ⟨max R 1, lt_max_of_lt_right one_pos, fun p hp => (hR p (subset_tsupport _ hp)).trans (le_max_left _ _)⟩

theorem locallyConstant_compactSupport_norm_lowerBound [ProperSpace K] {Φ : (Fin n → K) × (Off n → K) → ℂ} (hΦ : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) :
    IsLocallyConstant (th Φ) ∧ HasCompactSupport (th Φ) ∧ ∃ r : ℝ, 0 < r ∧ ∀ d, th Φ d ≠ 0 → ∀ i : Fin n, i.val ≠ 0 → r ≤ ‖d i‖ := by
  obtain ⟨R, R0, hR⟩ := bd_of hc
  refine ⟨th_lc hΦ hR R0, ?_, R⁻¹, inv_pos.2 R0, fun d hd => (th_bd hR hd).2⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin n → K) R) fun d hd => ?_
  by_contra hne
  exact hd (by simpa using (th_bd hR hne).1)

end GeneralLinearForms.Proofs₂.LocalUnipotentIntegral₂
