import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.BallIndicators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalFourierIndicator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction

theorem orth {E : Type} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] (m : Measure E) [m.IsAddLeftInvariant]
    (g : E → ℂ) (z : E) (c : ℂ) (hc : c ≠ 1) (h : ∀ x, g (x + z) = c * g x) : ∫ x, g x ∂m = 0 := by
  have h1 := integral_add_right_eq_self g z (μ := m)
  simp_rw [h, integral_const_mul] at h1
  have h2 : (c - 1) * ∫ x, g x ∂m = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hc)

theorem nle {K : Type} [NormedField K] {n : ℕ} (x : Mx n K) {r : ℝ} (hr : 0 ≤ r) : ‖x‖ ≤ r ↔ ∀ a b, ‖x a b‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  exact forall_congr' fun a => pi_norm_le_iff_of_nonneg hr

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem ev_add (u : Pl k) (x y : u.adicCompletion k) : ev u (x + y) = ev u x + ev u y :=
  Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)

theorem mul_ev (Bs : AdeleComponentProperties k) (v : Pl k) (D : Ad k) (z : v.adicCompletion k) : D * ev v z = ev v (pv v D * z) := by
  refine Bs.ext _ _ (by rw [map_mul, (Bs.ev v _).1, (Bs.ev v _).1, mul_zero]) fun w => ?_
  by_cases h : w = v
  · subst h; rw [map_mul, (Bs.ev w _).2.1, (Bs.ev w _).2.1]
  · rw [map_mul, (Bs.ev v _).2.2 w h, (Bs.ev v _).2.2 w h, mul_zero]

theorem um (Bs : AdeleComponentProperties k) {x z : Mx n (v.adicCompletion k)} {r : ℝ} (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r) : ‖x + z‖ ≤ r := by
  rw [nle _ hr] at *
  exact fun a b => (((Bs.nrm v (x a b)).2.2 (z a b)).2).trans (max_le (hx a b) (hz a b))

theorem norm_add_le_iff_of_norm_le (Bs : AdeleComponentProperties k) {x z : Mx n (v.adicCompletion k)} {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ ≤ r) : ‖x + z‖ ≤ r ↔ ‖x‖ ≤ r :=
  ⟨fun h => by simpa using um Bs hr h (by rwa [norm_neg] : ‖-z‖ ≤ r), fun h => um Bs hr h hz⟩

theorem addHaar_closedBall_norm (lcF : GodementJacquet.AdicCompletionProperMeasure) (μ : Measure (v.adicCompletion k)) (hμ : μ.IsAddHaarMeasure) {t : v.adicCompletion k} (ht : t ≠ 0) :
    μ (Metric.closedBall 0 ‖t‖) = ENNReal.ofReal ‖t‖ * μ {x | ‖x‖ ≤ 1} := by
  have h := ((lcF k v).2.2 μ hμ).2.1 t⁻¹ (inv_ne_zero ht)
  have hO : MeasurableSet {x : v.adicCompletion k | ‖x‖ ≤ 1} := (isClosed_le continuous_norm continuous_const).measurableSet
  have h2 := congrArg (fun m : Measure _ => m {x : v.adicCompletion k | ‖x‖ ≤ 1}) h
  simp only [Measure.smul_apply, smul_eq_mul] at h2
  rw [Measure.map_apply (show Measurable fun x : v.adicCompletion k => t⁻¹ * x from (continuous_const.mul continuous_id).measurable) hO, norm_inv, inv_inv] at h2
  rw [← h2]
  congr 1
  ext x
  simp only [mem_closedBall_zero_iff, Set.mem_preimage, Set.mem_ofPred_eq, norm_mul, norm_inv]
  rw [inv_mul_le_iff₀ (norm_pos_iff.2 ht), mul_one]

theorem vol (lcF : GodementJacquet.AdicCompletionProperMeasure) (μ : Measure (v.adicCompletion k)) (hμ : μ.IsAddHaarMeasure) {t : v.adicCompletion k} (ht : t ≠ 0) :
    (muM μ n n).real (Metric.closedBall 0 ‖t‖) = (‖t‖ * (μ {x | ‖x‖ ≤ 1}).toReal) ^ (n * n) := by
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have e : Metric.closedBall (0 : Mx n (v.adicCompletion k)) ‖t‖ = Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall 0 ‖t‖ := by
    rw [closedBall_pi _ (norm_nonneg t)]
    congr 1
    funext a
    exact closedBall_pi _ (norm_nonneg t)
  rw [Measure.real, e, muM, Measure.pi_pi]
  simp_rw [Measure.pi_pi, addHaar_closedBall_norm lcF μ hμ ht]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg t)]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → GodementJacquet.AdicCompletionProperMeasure → BallIndicatorTransform := by
  intro hb hp hlc k _ _ v n μ D t x₀ y hμ hD ht
  have pr : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have Bs := hb k
  obtain ⟨padd, -, -, -, -⟩ := hp k
  have ul : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((Bs.nrm v x).2.2 y).2
  have hO : {x : v.adicCompletion k | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by ext x; simp
  have i1 : SigmaFinite (muM μ n n) := by unfold muM; infer_instance
  have i0 : (Measure.pi fun _ : Fin n => μ).IsAddLeftInvariant := inferInstance
  have i2 : (muM μ n n).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant (fun _ : Fin n => Measure.pi fun _ : Fin n => μ)
  have i3 : IsFiniteMeasureOnCompacts (muM μ n n) := by unfold muM; infer_instance
  have d0 : pv v D.val ≠ 0 := (D.isUnit.map (pv v)).ne_zero
  refine ⟨ENNReal.toReal_pos ?_ ?_, ?_, ?_⟩
  · rw [hO]; exact (Metric.measure_closedBall_pos μ 0 one_pos).ne'
  · rw [hO]; exact (isCompact_closedBall _ _).measure_lt_top.ne
  · have e : BallIndicator v t x₀ = (Metric.closedBall x₀ ‖t‖).indicator (fun _ => (1 : ℂ)) := by
      funext x; simp [BallIndicator, Set.indicator, dist_eq_norm]
    rw [e, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  set χ : Mx n (v.adicCompletion k) → ℂ := fun x => conj (psi (ev v (∑ a, ∑ b, x a b * y a b))) with hχ
  have hadd : ∀ x z, χ (x + z) = χ x * χ z := by
    intro x z
    simp only [hχ, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ev_add, padd, map_mul]
  set g : Mx n (v.adicCompletion k) → ℂ := fun x => (if ‖x‖ ≤ ‖t‖ then (1 : ℂ) else 0) * χ x with hg
  have s1 : LocalMatrixFourierTransform₂ v μ (BallIndicator v t x₀) y = χ x₀ * ∫ x, g x ∂muM μ n n := by
    unfold LocalMatrixFourierTransform₂
    rw [← integral_add_right_eq_self _ x₀, ← integral_const_mul]
    congr 1
    funext x
    have := hadd x x₀
    simp only [hχ] at this
    simp only [BallIndicator, add_sub_cancel_right, hg, hχ, this]
    ring
  have psi1 : ∀ s : v.adicCompletion k, ‖s‖ ≤ ‖pv v D.val‖ → psi (ev v s) = 1 := by
    intro s hs
    have := (hD.2.2 v 1).2 norm_one.le ((pv v D.val)⁻¹ * s) (by
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 d0), mul_one]; exact hs)
    rwa [mul_ev Bs, one_mul, mul_inv_cancel_left₀ d0] at this
  rw [s1]
  split_ifs with hc
  · have e : g = (Metric.closedBall 0 ‖t‖).indicator (fun _ => (1 : ℂ)) := by
      funext x
      by_cases hx : ‖x‖ ≤ ‖t‖
      · have h1 : ‖∑ a, ∑ b, x a b * y a b‖ ≤ ‖pv v D.val‖ :=
          IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun a _ =>
            IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun b _ => by
              refine le_trans ?_ (hc a b)
              rw [norm_mul, norm_mul]
              exact mul_le_mul_of_nonneg_right ((nle x (norm_nonneg t)).1 hx a b) (norm_nonneg _)
        simp [hg, hχ, hx, psi1 _ h1, Set.indicator]
      · simp [hg, hx, Set.indicator]
    rw [e, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, vol hlc μ hμ ht, Complex.real_smul, mul_one, mul_comm]
  · push Not at hc
    obtain ⟨a, b, hab⟩ := hc
    have hn : ¬ ‖(pv v D.val)⁻¹ * (t * y a b)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 d0), mul_one]; exact not_le.2 hab
    rw [← hD.2.2 v] at hn
    push Not at hn
    obtain ⟨w, hw, hne⟩ := hn
    rw [mul_ev Bs, ← mul_assoc, mul_inv_cancel_left₀ d0] at hne
    set z : Mx n (v.adicCompletion k) := fun a' b' => if a' = a then (if b' = b then t * w else 0) else 0 with hz
    have hzn : ‖z‖ ≤ ‖t‖ := by
      rw [nle _ (norm_nonneg t)]
      intro a' b'
      simp only [hz]
      split_ifs
      · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hw
      · simp
      · simp
    have hzs : ∑ a', ∑ b', z a' b' * y a' b' = t * y a b * w := by
      rw [Finset.sum_eq_single a (by intro a' _ h; simp [hz, h]) (by simp),
        Finset.sum_eq_single b (by intro b' _ h; simp [hz, h]) (by simp)]
      simp [hz]; ring
    have hzc : χ z ≠ 1 := by
      intro h
      simp only [hχ, hzs] at h
      exact hne (by simpa using congrArg conj h)
    rw [orth (muM μ n n) g z (χ z) hzc fun x => by
      simp only [hg, norm_add_le_iff_of_norm_le Bs (norm_nonneg t) hzn, hadd]; ring, mul_zero]

end GeneralLinearForms.Proofs₂.LocalFourierIndicator
