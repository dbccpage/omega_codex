import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.ZetaIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.GammaDuplication

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalZetaEulerFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.ParameterGodementJacquet (id_right)

theorem eul_cons (a : ℂ) (B : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (a ::ₘ B) X = (1 - a * X) * eulerFactorPolynomial B X := by
  simp [eulerFactorPolynomial]

theorem eul_diff (B : Multiset ℂ) : Differentiable ℂ (eulerFactorPolynomial B) := by
  induction B using Multiset.induction_on with
  | empty =>
    have : eulerFactorPolynomial 0 = fun _ => (1 : ℂ) := by funext X; simp [eulerFactorPolynomial]
    rw [this]; exact differentiable_const _
  | cons a B ih =>
    have : eulerFactorPolynomial (a ::ₘ B) = fun X => (1 - a * X) * eulerFactorPolynomial B X := funext (eul_cons a B)
    rw [this]
    exact ((differentiable_const _).sub ((differentiable_const _).mul differentiable_id)).mul ih

theorem X_diff {q : ℝ} (hq : 1 < q) : Differentiable ℂ fun s : ℂ => (q : ℂ) ^ (-s) :=
  differentiable_id.neg.const_cpow (Or.inl (by exact_mod_cast (by linarith : q ≠ 0)))

theorem X_surj {q : ℝ} (hq : 1 < q) {w : ℂ} (hw : w ≠ 0) : ∃ s : ℂ, (q : ℂ) ^ (-s) = w := by
  have hl : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  refine ⟨-(Complex.log w / Real.log q), ?_⟩
  rw [cpow_def_of_ne_zero (by exact_mod_cast (by linarith : q ≠ 0)), ← Complex.ofReal_log (by linarith), neg_neg,
    mul_div_cancel₀ _ hl, Complex.exp_log hw]

theorem core0 {q : ℝ} (hq : 1 < q) : ∀ (β A : Multiset ℂ) (E : ℂ → ℂ) (c : ℂ), (0 : ℂ) ∉ β → Differentiable ℂ E → c ≠ 0 →
    (∀ s : ℂ, eulerFactorPolynomial β ((q : ℂ) ^ (-s)) * E s = c * eulerFactorPolynomial A ((q : ℂ) ^ (-s))) → β ≤ A := by
  intro β
  induction β using Multiset.induction_on with
  | empty => intro A _ _ _ _ _ _; exact Multiset.zero_le A
  | cons z β ih =>
    intro A E c h0 hE hc h
    have hz : z ≠ 0 := fun e => h0 (e ▸ Multiset.mem_cons_self _ _)
    obtain ⟨s0, hs0⟩ := X_surj hq (inv_ne_zero hz)
    have h1 := h s0
    rw [hs0, eul_cons, mul_inv_cancel₀ hz, sub_self, zero_mul, zero_mul] at h1
    have h2 : eulerFactorPolynomial A z⁻¹ = 0 := (mul_eq_zero.1 h1.symm).resolve_left hc
    obtain ⟨a, ha, hae⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h2)
    have haz : a = z := by
      have : a * z⁻¹ = 1 := (sub_eq_zero.1 hae).symm
      field_simp at this
      exact this
    subst haz
    obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem ha
    refine (Multiset.cons_le_cons_iff a).2 (ih A' E c (fun e => h0 (Multiset.mem_cons_of_mem e)) hE hc fun s => ?_)
    obtain ⟨s1, hs1⟩ := X_surj hq (inv_ne_zero (mul_ne_zero two_ne_zero hz))
    have := GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter.cancel (f := fun s => 1 - a * (q : ℂ) ^ (-s))
      (g := fun s => eulerFactorPolynomial β ((q : ℂ) ^ (-s)) * E s - c * eulerFactorPolynomial A' ((q : ℂ) ^ (-s)))
      ((differentiable_const _).sub ((differentiable_const _).mul (X_diff hq)))
      ((((eul_diff β).comp (X_diff hq)).mul hE).sub ((differentiable_const _).mul ((eul_diff A').comp (X_diff hq))))
      ⟨s1, by
        show 1 - a * (q : ℂ) ^ (-s1) ≠ 0
        rw [hs1]; field_simp; norm_num⟩
      (fun s => by
        have := h s
        rw [eul_cons, eul_cons] at this
        show (1 - a * (q : ℂ) ^ (-s)) * (eulerFactorPolynomial β ((q : ℂ) ^ (-s)) * E s - c * eulerFactorPolynomial A' ((q : ℂ) ^ (-s))) = 0
        linear_combination this) s
    exact sub_eq_zero.1 this

theorem core {q : ℝ} (hq : 1 < q) (β A : Multiset ℂ) (E : ℂ → ℂ) (c : ℂ) (σ : ℝ) (h0 : (0 : ℂ) ∉ β) (hE : Differentiable ℂ E) (hc : c ≠ 0)
    (h : ∀ s : ℂ, σ < s.re → eulerFactorPolynomial β ((q : ℂ) ^ (-s)) * E s = c * eulerFactorPolynomial A ((q : ℂ) ^ (-s))) : β ≤ A :=
  core0 hq β A E c h0 hE hc fun s => congrFun (id_right (((eul_diff β).comp (X_diff hq)).mul hE)
    ((differentiable_const _).mul ((eul_diff A).comp (X_diff hq))) σ h) s

theorem integral_matrix_indicator_mem_TsF {K : Type} [NormedField K] [IsUltrametricDist K] [ProperSpace K] (n : ℕ) :
    (fun x : Mx n K => if ∀ a b, ‖x a b‖ ≤ 1 then (1 : ℂ) else 0) ∈ TsF K n := by
  have nm : ∀ x : Mx n K, ‖x‖ ≤ 1 ↔ ∀ a b, ‖x a b‖ ≤ 1 := fun x => by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    exact forall_congr' fun a => pi_norm_le_iff_of_nonneg zero_le_one
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro (isCompact_closedBall (0 : Mx n K) 1) fun x hx => ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
    have hyx : ∀ a b, ‖(y - x) a b‖ ≤ 1 := (nm _).1 (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hy)
    refine if_congr ⟨fun h a b => ?_, fun h a b => ?_⟩ rfl rfl
    · have := (IsUltrametricDist.norm_add_le_max (y a b) (-(y - x) a b)).trans (max_le (h a b) (by rw [norm_neg]; exact hyx a b))
      simpa using this
    · have := (IsUltrametricDist.norm_add_le_max (x a b) ((y - x) a b)).trans (max_le (h a b) (hyx a b))
      simpa using this
  · rw [if_neg]
    intro h
    exact hx (Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact (nm x).2 h))

end GeneralLinearForms.Proofs₂.SphericalZetaEulerFactors
