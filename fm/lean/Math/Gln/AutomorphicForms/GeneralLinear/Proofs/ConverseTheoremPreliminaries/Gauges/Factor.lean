import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Gauges.Weight

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerRestrictionGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

open scoped Classical in
theorem gaugeFactor_nonneg (N : ℕ) (M : (Ad k)ˣ) (x : Ad k) : 0 ≤ gz N M x := by
  unfold gz; split_ifs <;> positivity

theorem norm_torusRatio_le_sq {T : Finset (Pl k)} (R : ℝ) (hR : 1 ≤ R) (t : Fin m → (Ad k)ˣ)
    (ht : ∀ v ∈ T, ∀ j, ‖pv v (t j).val‖ ≤ R ∧ ‖pv v ((t j)⁻¹).val‖ ≤ R) (i : Fin m) :
    ∀ v ∈ T, ‖pv v (rt t i).val‖ ≤ R ^ 2 ∧ ‖pv v ((rt t i)⁻¹).val‖ ≤ R ^ 2 := by
  intro v hvT
  set u : (Ad k)ˣ := if h : i.val + 1 < m then t ⟨i.val + 1, h⟩ else 1
  have hu : ‖pv v u.val‖ ≤ R ∧ ‖pv v (u⁻¹).val‖ ≤ R := by
    simp only [u]; split_ifs
    · exact ht v hvT _
    · simp [hR]
  have e1 : rt t i = t i * u⁻¹ := rfl
  have hR0 : (0 : ℝ) ≤ R := by linarith
  constructor
  · rw [e1, Units.val_mul, map_mul, norm_mul, sq]
    exact mul_le_mul (ht v hvT i).1 hu.2 (norm_nonneg _) hR0
  · rw [e1, _root_.mul_inv_rev, inv_inv, Units.val_mul, map_mul, norm_mul, sq]
    exact mul_le_mul hu.1 (ht v hvT i).2 (norm_nonneg _) hR0

open scoped Classical in
theorem fac (hl : IdeleLogNormProperties k) {T : Finset (Pl k)} (e f : Ad k) (he : e * e = e) (hf : f * f = f) (hef : e * f = 0)
    (hs : e + f = 1) (hpe : pinf e = 1) (hpf : pinf f = 0)
    (hv : ∀ v, (v ∈ T → pv v e = 0 ∧ pv v f = 1) ∧ (v ∉ T → pv v e = 1 ∧ pv v f = 0))
    (R : ℝ) (hR : 1 ≤ R) (d : (Ad k)ˣ) (hd1 : ∀ v, ‖pv v d.val‖ ≤ 1) (hdT : ∀ v ∈ T, ‖pv v d.val‖ ≤ (R ^ 2)⁻¹)
    (N : ℕ) (M : (Ad k)ˣ) (r : ℝ) (s : (Ad k)ˣ)
    (hsb : ∀ v ∈ T, ‖pv v s.val‖ ≤ R ^ 2 ∧ ‖pv v (s⁻¹).val‖ ≤ R ^ 2) :
    gz N M (idempotentCutUnits e he s).val * Real.exp (-r * ln (idempotentCutUnits e he s)) ≤
      Real.exp (|r| * (T.card * (2 * Real.log R))) * (gz N (M * d) s.val * Real.exp (-r * ln s)) := by
  have hval : (idempotentCutUnits e he s).val = kU e he s.val := rfl
  have hvalf : (idempotentCutUnits f hf s).val = kU f hf s.val := rfl
  have hpinf : pinf (idempotentCutUnits e he s).val = pinf s.val := by rw [hval, pinf_kU_eq, hpe]; ring
  have hln : ln s = ln (idempotentCutUnits e he s) + ln (idempotentCutUnits f hf s) := by
    rw [← hl.mul, ← eq_idempotentCutUnits_mul e f he hf hef hs]
  have hfin : ln (idempotentCutUnits f hf s) = ∑ v ∈ T, Real.log ‖pv v s.val‖ := by
    rw [hl.fin _ T (by rw [hvalf, pinf_kU_eq, hpf]; ring)
      (fun v hvT => by rw [hvalf, pv_kU_eq, ((hv v).2 hvT).2]; simp)]
    refine Finset.sum_congr rfl fun v hvT => ?_
    rw [hvalf, pv_kU_eq, ((hv v).1 hvT).2]; simp
  have hR2 : Real.log (R ^ 2) = 2 * Real.log R := by rw [Real.log_pow]; push_cast; ring
  have hlog : |ln (idempotentCutUnits f hf s)| ≤ T.card * (2 * Real.log R) := by
    rw [hfin]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have : ∀ v ∈ T, |Real.log ‖pv v s.val‖| ≤ 2 * Real.log R := by
      intro v hvT
      obtain ⟨h1, h2⟩ := hsb v hvT
      have hmul : ‖pv v s.val‖ * ‖pv v (s⁻¹).val‖ = 1 := by
        rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
      have hpos : 0 < ‖pv v s.val‖ := by
        rcases (norm_nonneg (pv v s.val)).lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at hmul; exact absurd hmul zero_ne_one
      have hpos2 : 0 < ‖pv v (s⁻¹).val‖ := by
        rcases (norm_nonneg (pv v (s⁻¹).val)).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at hmul; exact absurd hmul zero_ne_one
      have l1 : Real.log ‖pv v s.val‖ ≤ 2 * Real.log R := by rw [← hR2]; exact Real.log_le_log hpos h1
      have l2 : Real.log ‖pv v (s⁻¹).val‖ ≤ 2 * Real.log R := by rw [← hR2]; exact Real.log_le_log hpos2 h2
      have l3 : Real.log ‖pv v s.val‖ + Real.log ‖pv v (s⁻¹).val‖ = 0 := by
        rw [← Real.log_mul hpos.ne' hpos2.ne', hmul, Real.log_one]
      rw [abs_le]; constructor <;> linarith
    calc ∑ v ∈ T, |Real.log ‖pv v s.val‖| ≤ ∑ _v ∈ T, 2 * Real.log R := Finset.sum_le_sum this
      _ = T.card * (2 * Real.log R) := by simp
  have hexp : Real.exp (-r * ln (idempotentCutUnits e he s)) ≤
      Real.exp (|r| * (T.card * (2 * Real.log R))) * Real.exp (-r * ln s) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    rw [hln]
    have : r * ln (idempotentCutUnits f hf s) ≤ |r| * (T.card * (2 * Real.log R)) :=
      le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlog (abs_nonneg r))
    linarith [show -r * (ln (idempotentCutUnits e he s) + ln (idempotentCutUnits f hf s)) = -r * ln (idempotentCutUnits e he s) - r * ln (idempotentCutUnits f hf s) by ring]
  unfold gz
  rw [hpinf]
  by_cases h : IsIntegralAdele₂ (M.val * (idempotentCutUnits e he s).val)
  · have h' : IsIntegralAdele₂ ((M * d).val * s.val) := by
      intro v
      have hv' := h v
      rw [map_mul, hval, pv_kU_eq] at hv'
      rw [Units.val_mul, map_mul, map_mul, norm_mul, norm_mul]
      by_cases hvT : v ∈ T
      · rw [((hv v).1 hvT).1] at hv'
        simp only [zero_mul, zero_add, sub_zero, mul_one] at hv'
        have h3 := (hsb v hvT).1
        have hRp : (0 : ℝ) < R ^ 2 := by positivity
        calc ‖pv v M.val‖ * ‖pv v d.val‖ * ‖pv v s.val‖ ≤ 1 * (R ^ 2)⁻¹ * R ^ 2 :=
              mul_le_mul (mul_le_mul hv' (hdT v hvT) (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by positivity)
          _ = 1 := by rw [one_mul, inv_mul_cancel₀ hRp.ne']
      · rw [((hv v).2 hvT).1] at hv'
        simp only [one_mul, sub_self, add_zero, norm_mul] at hv'
        calc ‖pv v M.val‖ * ‖pv v d.val‖ * ‖pv v s.val‖ = ‖pv v d.val‖ * (‖pv v M.val‖ * ‖pv v s.val‖) := by ring
          _ ≤ 1 * 1 := mul_le_mul (hd1 v) hv' (by positivity) zero_le_one
          _ = 1 := one_mul 1
    rw [if_pos h, if_pos h']
    have hg : 0 ≤ ((1 + ‖pinf s.val‖) ^ N)⁻¹ := by positivity
    calc ((1 + ‖pinf s.val‖) ^ N)⁻¹ * Real.exp (-r * ln (idempotentCutUnits e he s)) ≤
          ((1 + ‖pinf s.val‖) ^ N)⁻¹ * (Real.exp (|r| * (T.card * (2 * Real.log R))) * Real.exp (-r * ln s)) :=
          mul_le_mul_of_nonneg_left hexp hg
      _ = _ := by ring
  · rw [if_neg h, zero_mul]
    apply mul_nonneg (Real.exp_pos _).le
    apply mul_nonneg _ (Real.exp_pos _).le
    split_ifs <;> positivity
