import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Unfolding.TorusExponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerIntegrability₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant GeneralLinearForms.Proofs₂.WhittakerIntegrability

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem fac (N e e' ρ : ℕ) (M : (Ad k)ˣ) (r L : ℝ) (a : Ad k) (h : IsIntegralAdele₂ (M.val * a)) :
    gz (N + e * ρ) M a * Real.exp (-r * L) * ((1 + ‖pinf a‖) ^ e * Real.exp (-e' * L)) ^ ρ = gz N M a * Real.exp (-(r + e' * ρ) * L) := by
  have hX : (0 : ℝ) < 1 + ‖pinf a‖ := by positivity
  have hE : Real.exp (-(r + e' * ρ) * L) = Real.exp (-r * L) * Real.exp (-e' * L) ^ ρ := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  unfold gz
  rw [if_pos h, if_pos h, hE, mul_pow, ← pow_mul, pow_add]
  field_simp

theorem gauge_mul_pow_le (N e e' ρ : ℕ) (M : (Ad k)ˣ) (r Ch H : ℝ) (t : Fin m → (Ad k)ˣ) (H0 : 0 ≤ H)
    (hH : (∀ i, IsIntegralAdele₂ (M.val * (rt t i).val)) → H ≤ Ch * ∏ i, ((1 + ‖pinf (rt t i).val‖) ^ e * Real.exp (-e' * ln (rt t i)))) :
    P (N + e * ρ) M r t * H ^ ρ ≤ |Ch| ^ ρ * P N M (r + e' * ρ) t := by
  by_cases hi : ∀ i, IsIntegralAdele₂ (M.val * (rt t i).val)
  · have hp : 0 ≤ ∏ i, ((1 + ‖pinf (rt t i).val‖) ^ e * Real.exp (-e' * ln (rt t i))) := Finset.prod_nonneg fun i _ => by positivity
    have h1 : H ^ ρ ≤ |Ch| ^ ρ * ∏ i, ((1 + ‖pinf (rt t i).val‖) ^ e * Real.exp (-e' * ln (rt t i))) ^ ρ := by
      rw [Finset.prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ H0 ((hH hi).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp)) _
    refine (mul_le_mul_of_nonneg_left h1 (P_nonneg _ _ _ _)).trans (le_of_eq ?_)
    rw [mul_left_comm]
    congr 1
    unfold P
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => fac N e e' ρ M r _ _ (hi i)
  · push Not at hi
    obtain ⟨i, hi⟩ := hi
    have : P (N + e * ρ) M r t = 0 := by
      unfold P
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      unfold gz
      rw [if_neg hi, zero_mul]
    rw [this, zero_mul]
    exact mul_nonneg (by positivity) (P_nonneg _ _ _ _)

theorem unipotentHeight_mul_le_height (ht : AdelicHeightRules k m) (hm : MatApi (Ad k) m) (y x : G k m) (hy : Uni y) : hN (y * x) ≤ hh x := by
  have hy' : Uni y⁻¹ := ((hm.z0 y⁻¹).1).2 ((hm.qs 0).2.2 y ((hm.z0 y).1.1 hy))
  have := ciInf_le (f := fun z : {z : G k m // Uni z} => hh (z.1 * (y * x))) ⟨0, by rintro _ ⟨z, rfl⟩; exact zero_le_one.trans (ht.one _).1⟩ ⟨y⁻¹, hy'⟩
  simpa [hN] using this

theorem hN_nonneg_of_heightRules (ht : AdelicHeightRules k m) (x : G k m) : 0 ≤ hN x :=
  Real.iInf_nonneg fun _ => zero_le_one.trans (ht.one _).1

theorem main : AdelicAnalysis.St_cmp → ReductionTheory.ReductionTheoryDef4 → ReductionTheory.St_mod → ReductionTheory.St_tor0 → ReductionTheory.St_int0 → ConverseTheoremPreliminaries.St_L1 → AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.St_iw → ReductionTheory.ReductionTheoryDef2 → ReductionTheory.ReductionTheoryDef3 → ConverseTheoremPreliminaries.GaugeTorusIntegralConverges → GodementJacquet.St_ht → DiagonalElementHeightBound → GaugeIntegrableFarRight := by
  intro _ _ _ _ _ _ hbs' hl' hm' hiw hmj ho' hJ ht' hht k _ _ _ m A ρ hA
  have hl := hl' k
  have hbs := hbs' k
  have hm := hm' (Ad k) m
  have ho := ho' k m
  have ht := ht' k m
  obtain ⟨-, r₀, hr⟩ := hA
  obtain ⟨e₁, e₂, hh1⟩ := hht k m
  obtain ⟨r, hrr⟩ : ∃ r : ℝ, r = r₀ + e₂ * ρ := ⟨_, rfl⟩
  refine ⟨m + |r| + 2, fun σ hσ => ?_⟩
  have hσ0 : 0 ≤ σ := by
    have := abs_nonneg r
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  set e : Fin m → ℝ := fun i => ((i.val : ℝ) + 1) * (σ - m + 1 + i.val) - r with he
  have he1 : ∀ i, 1 < e i := by
    intro i
    have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hX : |r| + 3 ≤ σ - m + 1 + i.val := by linarith
    have hX0 : 0 ≤ σ - m + 1 + i.val := by have := abs_nonneg r; linarith
    have h2 : σ - m + 1 + i.val ≤ ((i.val : ℝ) + 1) * (σ - m + 1 + i.val) :=
      le_mul_of_one_le_left hX0 (by linarith)
    have := le_abs_self r
    simp only [he]
    linarith
  obtain ⟨N, hNJ⟩ := hJ k m e he1
  obtain ⟨C', hC'⟩ := (hiw k m).1
  obtain ⟨M, B, hAB⟩ := hr C' (N + e₁ * ρ)
  obtain ⟨Ch, hCh⟩ := hh1 M
  obtain ⟨Bo, hBo⟩ := (ho.cpt C').exists_bound_of_continuousOn ht.cont.continuousOn
  obtain ⟨B0, hB0, hmaj⟩ := hmj k m 0 C'
  obtain ⟨b, -, hbd⟩ := logNormDet_bounded_on_boundedSet ho C'
  obtain ⟨b', -, hbd'⟩ := logNormDet_bounded_on_boundedSet ho 2
  set K : ℝ := 4 ^ N * Real.exp (|r| * (2 * (Module.finrank ℚ k * Real.log 2))) with hK
  have hKp : 0 ≤ K := by positivity
  set B1 : ℝ := max B 0 * |Bo| ^ ρ * |Ch| ^ ρ with hB1
  have hB1p : 0 ≤ B1 := by positivity
  set c0 : ℝ := B1 * K ^ m * Real.exp (σ * (b + b')) with hc0
  have hc0p : 0 ≤ c0 := by positivity
  have hIf : ∫⁻ t, ENNReal.ofReal (Y N M e t) ∂(Measure.pi fun _ => Measure.haar) < ⊤ := hNJ M
  refine lt_of_le_of_lt (hmaj (fun h => ‖A h‖ₑ * ENNReal.ofReal (hN h ^ ρ * Real.exp (σ * lnd h)))
    (fun t => ENNReal.ofReal (c0 * Y N M e t * W t))
    (((measurable_const.mul (Y_meas hbs hl N M e)).mul (W_meas hl)).ennreal_ofReal) ?_) ?_
  · intro g
    obtain ⟨y, o', t, hy, hO, eg⟩ := hC' g
    refine ⟨1, y, o', t, index_condition_zero_one, hy, hO, by rw [map_one, one_mul]; exact eg, fun c hc => ?_⟩
    have hs : ‖A g‖ * hN g ^ ρ ≤ B1 * P N M r t := by
      have h1 : ‖A g‖ ≤ max B 0 * P (N + e₁ * ρ) M r₀ t := by
        rw [eg]
        exact (hAB y t o' hy hO).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (P_nonneg _ _ _ _))
      have h2 : hN g ≤ hh (dg t : G k m) * |Bo| := by
        rw [eg, mul_assoc]
        refine (unipotentHeight_mul_le_height ht hm y _ hy).trans (((ht.one _).2.2.2 _).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (ht.one _).1)))
        exact (le_abs_self _).trans ((hBo o' hO).trans (le_abs_self _))
      have h3 := gauge_mul_pow_le N e₁ e₂ ρ M r₀ Ch (hh (dg t : G k m)) t (zero_le_one.trans (ht.one _).1) (hCh t)
      rw [← hrr] at h3
      calc ‖A g‖ * hN g ^ ρ ≤ (max B 0 * P (N + e₁ * ρ) M r₀ t) * (hh (dg t : G k m) * |Bo|) ^ ρ :=
            mul_le_mul h1 (pow_le_pow_left₀ (hN_nonneg_of_heightRules ht g) h2 _) (pow_nonneg (hN_nonneg_of_heightRules ht g) _) (mul_nonneg (le_max_right _ _) (P_nonneg _ _ _ _))
        _ = max B 0 * |Bo| ^ ρ * (P (N + e₁ * ρ) M r₀ t * hh (dg t : G k m) ^ ρ) := by rw [mul_pow]; ring
        _ ≤ max B 0 * |Bo| ^ ρ * (|Ch| ^ ρ * P N M r t) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = B1 * P N M r t := by rw [hB1]; ring
    have hcv := conv hl N M r σ (t * c)
    rw [← he] at hcv
    have hreal : B1 * P N M r t * Real.exp (σ * lnd g) ≤ c0 * Y N M e (t * c) * W (t * c) := by
      rw [mul_assoc c0, hcv]
      calc B1 * P N M r t * Real.exp (σ * lnd g)
          ≤ B1 * (K ^ m * P N M r (t * c)) * (Real.exp (σ * (b + b')) * Real.exp (σ * ∑ i, ln ((t * c) i))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (torusMajorant_le_mul_translate hl N M r t c hc) hB1p)
              (exp_mul_lnd_le_of_decomposition hl hm ho hσ0 hbd hbd' g y o' t c hy hO eg hc) (Real.exp_pos _).le
              (mul_nonneg hB1p (mul_nonneg (pow_nonneg hKp _) (P_nonneg _ _ _ _)))
        _ = c0 * (P N M r (t * c) * Real.exp (σ * ∑ i, ln ((t * c) i))) := by rw [hc0]; ring
    show ‖A g‖ₑ * ENNReal.ofReal (hN g ^ ρ * Real.exp (σ * lnd g)) ≤ _
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans hreal)
  · have e1 : ∀ t : Fin m → (Ad k)ˣ, ENNReal.ofReal (c0 * Y N M e t * W t) *
        ENNReal.ofReal (Real.exp (-∑ i, ((m : ℝ) - 1 - 2 * i.val) * ln (t i))) = ENNReal.ofReal c0 * ENNReal.ofReal (Y N M e t) := by
      intro t
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc0p (Y_nonneg _ _ _ _)) (show 0 ≤ W t from (Real.exp_pos _).le)),
        ← ENNReal.ofReal_mul hc0p, mul_assoc, W, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    simp_rw [e1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top hB0 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIf)

end GeneralLinearForms.Proofs₂.WhittakerIntegrability₂
