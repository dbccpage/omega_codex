import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.TestVector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

theorem euler (k : Type) [Field k] [NumberField k] (D : ℕ) : ∃ B : ℝ, ∀ (S : Finset (Pl k)) (β : Sys k), (∀ v ∉ S, (β v).card ≤ D ∧ ∀ z ∈ β v, ‖z‖ ^ 2 ≤ q v) →
    ∃ P, DifferentiableOn ℂ P {s | 2 < s.re} ∧ IsEuler S (fun v => eulerFactorPolynomial (β v)) P ∧ ∀ s : ℂ, 2 < s.re → ‖P s‖ ≤ B ∧ 1 ≤ B * ‖P s‖ := by
  have sm := (number_field_places_second_quadratic_statement k (3 / 2) (by norm_num)).mul_left (D * (3 / 2) : ℝ)
  have q2 := (numberFieldPlaces_residueCard_holds k).1
  have q0 : ∀ v : Pl k, 0 < q v := fun v => by linarith [q2 v]
  refine ⟨Real.exp (∑' v : Pl k, D * (3 / 2) * q v ^ (-(3 / 2 : ℝ))), fun S β h => ?_⟩
  have le : ∀ v ∉ S, ∀ z ∈ β v, ∀ s : ℂ, 2 < s.re → ‖-(z * qs v s)‖ ≤ q v ^ (-(3 / 2 : ℝ)) ∧ ‖-(z * qs v s)‖ ≤ 1 / 2 := fun v hv z hz s hs => by
    have : ‖-(z * qs v s)‖ ≤ q v ^ (-(3 / 2 : ℝ)) := by
      rw [norm_neg, norm_mul, qs, norm_cpow_eq_rpow_re_of_pos (q0 v), show -(3 / 2 : ℝ) = 1 / 2 + -2 by norm_num, Real.rpow_add (q0 v), ← Real.sqrt_eq_rpow]
      exact mul_le_mul (Real.le_sqrt_of_sq_le ((h v hv).2 z hz)) (Real.rpow_le_rpow_of_exponent_le (by linarith [q2 v]) (by simpa using hs.le))
        (Real.rpow_nonneg (q0 v).le _) (Real.sqrt_nonneg _)
    refine ⟨this, this.trans ((Real.rpow_le_rpow_of_exponent_le (z := -1) (by linarith [q2 v]) (by norm_num)).trans ?_)⟩
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos (q2 v)
  let g : {v // v ∉ S} → ℂ → ℂ := fun v s => -((β v).map fun z => log (1 + -(z * qs v.1 s))).sum
  have gb : ∀ v (s : ℂ), 2 < s.re → ‖g v s‖ ≤ D * (3 / 2) * q v.1 ^ (-(3 / 2 : ℝ)) := fun v s hs => by
    have := q0 v
    rw [norm_neg]
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (3 / 2 * q v.1 ^ (-(3 / 2 : ℝ))) ?_).trans ?_)
    · simp only [Multiset.map_map, Multiset.forall_mem_map_iff]
      exact fun z hz => (norm_log_one_add_half_le_self (le v v.2 z hz s hs).2).trans (by gcongr; exact (le v v.2 z hz s hs).1)
    · simp only [Multiset.card_map, nsmul_eq_mul, mul_assoc]; gcongr; exact (h v v.2).1
  have sp : ∀ v ∉ S, ∀ z ∈ β v, ∀ s : ℂ, 2 < s.re → 1 + -(z * qs v s) ∈ slitPlane := fun v hv z hz s hs =>
    mem_slitPlane_of_norm_lt_one ((le v hv z hz s hs).2.trans_lt (by norm_num))
  have gd : ∀ v, DifferentiableOn ℂ (g v) {s | 2 < s.re} := fun v => by
    have := sp v v.2
    refine .neg ?_
    generalize β v = b at this
    induction b using Multiset.induction_on with
    | empty => simp
    | cons z b ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact .add (.clog (.const_add _ (.neg (.const_mul (differentiable_id.neg.const_cpow (.inl (ofReal_ne_zero.2 (q0 v).ne'))).differentiableOn _)))
        (this z (by simp))) (ih fun x hx => this x (by simp [hx]))
  have sm' := sm.subtype (· ∉ S)
  refine ⟨fun s => exp (∑' v, g v s), (differentiableOn_tsum_of_summable_norm sm' gd (isOpen_lt continuous_const continuous_re) gb).cexp, fun s hs => ?_, fun s hs => ?_⟩
  · convert (Summable.of_norm_bounded sm' fun v => gb v s hs).hasSum.cexp using 2 with v
    simp only [Function.comp, g, exp_neg, exp_multiset_sum, Multiset.map_map, eulerFactorPolynomial]
    exact congrArg (fun x : Multiset ℂ => x.prod⁻¹) (Multiset.map_congr rfl fun z hz => by
      rw [exp_log (slitPlane_ne_zero (sp v v.2 z hz s hs)), sub_eq_add_neg])
  · have := (abs_re_le_norm _).trans ((tsum_of_norm_bounded sm'.hasSum fun v => gb v s hs).trans
      (sm.tsum_subtype_le _ {v | v ∉ S} fun v => by have := q0 v; positivity))
    rw [norm_exp, ← Real.exp_add]
    exact ⟨Real.exp_le_exp.2 (abs_le.1 this).2, Real.one_le_exp (by linarith [(abs_le.1 this).1])⟩

theorem eq_of_right {U : Set ℂ} {f g : ℂ → ℂ} {σ : ℝ} {s₀ : ℂ} (o : IsOpen U) (c : Convex ℝ U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (h0 : s₀ ∈ U) (h1 : σ < s₀.re) (e : ∀ s ∈ U, σ < s.re → f s = g s) : Set.EqOn f g U :=
  (hf.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd o) c.isPreconnected h0
    (mem_of_superset ((o.inter (isOpen_lt continuous_const continuous_re)).mem_nhds ⟨h0, h1⟩) fun s hs => e s hs.1 hs.2)

theorem of_discs {P : ℂ → ℂ} {σ : ℝ} (h : ∀ R : ℝ, ∃ H, DifferentiableOn ℂ H (Metric.ball 0 R) ∧ ∀ s : ℂ, ‖s‖ < R → σ < s.re → H s = P s) :
    ∃ Λ, Differentiable ℂ Λ ∧ ∀ s : ℂ, σ < s.re → Λ s = P s := by
  choose H d e using h
  have a := le_abs_self σ
  have a0 := abs_nonneg σ
  refine ⟨fun s => H (‖s‖ + |σ| + 2) s, fun s => ?_, fun s hs => e _ s (by linarith) hs⟩
  have n0 := norm_nonneg s
  refine ((d (‖s‖ + |σ| + 3)).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp; linarith))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one ‖s‖)] with z (hz : ‖z‖ < _)
  have := norm_nonneg z
  refine eq_of_right (σ := σ) (s₀ := (|σ| + 1 : ℝ)) Metric.isOpen_ball (convex_ball _ _) (d _) ((d _).mono (Metric.ball_subset_ball (by linarith))) ?_
    (by simp; linarith) (fun x hx h => ?_) (by simp; linarith)
  · rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg] <;> linarith
  · rw [mem_ball_zero_iff] at hx; rw [e _ x hx h, e _ x (by linarith) h]

theorem part_of {S : Finset (Pl k)} {β : Sys k} {D : ℕ} {L : ℂ → ℂ} {σ : ℝ} (h : ∀ v ∉ S, (β v).card ≤ D ∧ ∀ z ∈ β v, ‖z‖ ^ 2 ≤ q v) (d : Differentiable ℂ L)
    (e : ∀ s : ℂ, σ < s.re → L s = ∏' v : {v // v ∉ S}, (eulerFactorPolynomial (β v) (qs v.1 s))⁻¹) : IsEntirePartialLFunction S β L := by
  obtain ⟨_, H⟩ := euler k D
  obtain ⟨P, dP, eP, -⟩ := H S β h
  have a := le_abs_self σ
  refine ⟨d, fun s hs => ?_⟩
  rw [eq_of_right (σ := σ) (s₀ := (|σ| + 3 : ℝ)) (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 2) d.differentiableOn dP
    (by simp; linarith [abs_nonneg σ]) (by simp; linarith) (fun z hz h => (e z h).trans (eP z hz).tprod_eq) hs]
  exact eP s hs

end GeneralLinearForms.Growth
