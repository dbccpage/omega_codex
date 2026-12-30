import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

variable [AdeleTopologyProperties k]

theorem one_add_norm_pow_mul_prod_gz_le (Q Nd : ℕ) (M : (Ad k)ˣ) (y : Fin n → Ad k) : (1 + ‖pinf ∘ y‖) ^ Q * ∏ a, gz (Nd + Q) M (y a) ≤ ∏ a, gz Nd M (y a) := by
  have h1 : ∀ a, 1 ≤ 1 + ‖pinf (y a)‖ := fun a => le_add_of_nonneg_right (norm_nonneg _)
  have h0 : 1 ≤ ∏ a, (1 + ‖pinf (y a)‖) := Finset.one_le_prod₀ fun a _ => h1 a
  have h2 : 1 + ‖pinf ∘ y‖ ≤ ∏ a, (1 + ‖pinf (y a)‖) := by
    rw [← le_sub_iff_add_le', pi_norm_le_iff_of_nonneg (by linarith)]
    intro a
    rw [le_sub_iff_add_le', ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    exact le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun a _ => h1 a)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 Q)
    (Finset.prod_nonneg fun a _ => Proofs₂.IntegrabilityTorusMajorant.decayWeight_nonneg₃ _ _ _)).trans (le_of_eq ?_)
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have := h1 a
  unfold gz
  split_ifs
  · rw [pow_add]; field_simp
  · simp

theorem exists_enorm_mul_th_le_exp_lnd (φ : G k n → ℂ) (hc : ∀ z g, ‖φ (blockScalarDiagonal n z * g)‖ = ‖φ g‖) (hD : UniformDecay.UniformRapidDecay fun _ : Unit => φ) (M : (Ad k)ˣ) (i Nd : ℕ) :
    ∃ (j : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g, ‖φ g‖ₑ * th j M g ≤ .ofReal (K * Real.exp (i * lnd g)) * th Nd M g := by
  have hb := adelic_analysis_basis_statement k
  have hl := adelic_analysis_logarithm_statement k
  obtain ⟨N₀, hN, hN0⟩ := hb.den (M⁻¹).val
  obtain ⟨C, hC⟩ := hD i
  set Q := i * n * Module.finrank ℚ k with hQ
  refine ⟨Nd + Q, max C 0 * (N₀ : ℝ) ^ Q, by positivity, fun g => ?_⟩
  unfold th
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ξ => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have P0 : ∀ j, 0 ≤ ∏ a, gz j M ((g.inv *ᵥ ra ξ.1) a) := fun j => Finset.prod_nonneg fun a _ => Proofs₂.IntegrabilityTorusMajorant.decayWeight_nonneg₃ _ _ _
  by_cases h : ∀ a, IsIntegralAdele₂ (M.val * (g.inv *ᵥ ra ξ.1) a)
  swap
  · obtain ⟨a, ha⟩ := not_forall.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [gz, if_neg ha]), mul_zero]
    exact mul_nonneg (by positivity) (P0 _)
  have hz : ∀ a, IsIntegralAdele₂ ((N₀ : Ad k) * (g.inv *ᵥ ra ξ.1) a) := fun a => by
    have : (N₀ : Ad k) * (g.inv *ᵥ ra ξ.1) a = ((N₀ : Ad k) * (M⁻¹).val) * (M.val * (g.inv *ᵥ ra ξ.1) a) := by
      rw [mul_assoc, ← mul_assoc (M⁻¹).val, Units.inv_mul, one_mul]
    rw [this]; exact Proofs₂.IntegrabilityTorusMajorant.isIntegralAdele_mul hN0 (h a)
  have h4 := one_add_norm_pow_mul_prod_gz_le Q Nd M (g.inv *ᵥ ra ξ.1)
  set uu := pinf ∘ (g.inv *ᵥ ra ξ.1) with huu
  set lam : ℝ := N₀ * (1 + ‖uu‖) with hlam
  set y : ℝ := (Module.finrank ℚ k : ℝ) * Real.log lam with hy
  have N1 : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN
  have lam0 : 0 < lam := by positivity
  have pt : ‖φ g‖ ≤ max C 0 * (Real.exp (i * lnd g) * lam ^ Q) := by
    rw [← hc (zr k y)]
    refine (hC () _ ⟨⟨(N₀ : k) • ξ.1, smul_ne_zero (Nat.cast_ne_zero.2 hN) ξ.2⟩, fun a => by
      rw [Proofs₂.UniformDecayContinuation.inv_vec hl]
      exact Proofs₂.UniformDecayContinuation.box_scal hb hl N₀ hN _ (hz a) ‖uu‖ (norm_le_pi_norm uu a)⟩).trans ?_
    rw [(reduction_theory_aux_two k n).lnd.2.1, Proofs₂.TestFunctionDecay.logNormDet_scalar₃ hl (reductionTheory_matrix_holds _ n), (hl.zr y).1]
    have hp : lam ^ Q = Real.exp ((Q : ℝ) * Real.log lam) := by rw [Real.exp_nat_mul, Real.exp_log lam0]
    have e1 : Real.exp ((i : ℝ) * (n * y + lnd g)) = Real.exp (i * lnd g) * lam ^ Q := by
      rw [hp, ← Real.exp_add, hy, hQ]; congr 1; push_cast; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  calc _ ≤ max C 0 * (Real.exp (i * lnd g) * lam ^ Q) * _ := mul_le_mul_of_nonneg_right pt (P0 _)
    _ = max C 0 * (N₀ : ℝ) ^ Q * Real.exp (i * lnd g) * ((1 + ‖uu‖) ^ Q * ∏ a, gz (Nd + Q) M ((g.inv *ᵥ ra ξ.1) a)) := by
      rw [hlam, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

theorem measurableSet_slab₂ (x : ℝ) : MeasurableSet {g : G k n | lnd g ∈ Set.Icc x (x + 1)} := (reduction_theory_aux_two k n).lnd.1.measurable measurableSet_Icc

theorem lintegral_slab_translate (f : G k n → ℝ≥0∞) (hf : Measurable f) (hi : IsInvariantRationalUnipotentFromRow n f) (y : G k n) (x : ℝ) :
    ∫⁻ g in {g | lnd g ∈ Set.Icc (x + lnd y) (x + lnd y + 1)}, f g ∂qm k n n = ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, f (g * y) ∂qm k n n := by
  have ho := (reduction_theory_aux_two k n).lnd
  rw [← lintegral_indicator (measurableSet_slab₂ _), ← lintegral_indicator (measurableSet_slab₂ _),
    ← (reduction_theory_right_statement k n n _ (hf.indicator (measurableSet_slab₂ _)) fun γ g hγ => by
      simp only [Set.indicator, Set.mem_setOf_eq, ho.2.1, ho.2.2, zero_add, hi γ g hγ]).1 y]
  congr 1; funext g
  simp only [Set.indicator, Set.mem_setOf_eq, ho.2.1, Set.mem_Icc, add_le_add_iff_right, add_right_comm x (lnd y) 1]

theorem exists_slab_volume_le (h0 : 0 < n) : ∃ V : ℝ, 0 ≤ V ∧ ∀ x, ∫⁻ _ in {g | lnd g ∈ Set.Icc x (x + 1)}, 1 ∂qm k n n ≤ .ofReal V := by
  obtain ⟨B, hB⟩ := reduction_theory_aux_eight k n h0
  have h := (hB 0 1 (fun _ => 1) measurable_const (fun _ _ _ => rfl) (by simp) (by simp)).2.1.2
  refine ⟨_, ENNReal.toReal_nonneg (a := ∫⁻ _ in {g | lnd g ∈ Set.Icc 0 (0 + 1)}, 1 ∂qm k n n), fun x => ?_⟩
  have e := lintegral_slab_translate (fun _ => 1) measurable_const (fun _ _ _ => rfl) (blockScalarDiagonal n (zr k (x / n)) : G k n) 0
  have hn : (n : ℝ) ≠ 0 := by positivity
  rw [Proofs₂.TestFunctionDecay.logNormDet_scalar₃ (adelic_analysis_logarithm_statement k) (reductionTheory_matrix_holds _ n), ((adelic_analysis_logarithm_statement k).zr _).1, mul_div_cancel₀ _ hn, zero_add] at e
  rw [e, ENNReal.ofReal_toReal]
  refine ne_of_lt ?_
  simpa [HasFiniteIntegral] using h

theorem slab_mellin_transform_bound (F : G k n → ℂ) (hF : Measurable F) (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (h : ∀ x : ℝ, x + 1 ≤ 0 → ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖F g‖ₑ ∂qm k n n ≤ .ofReal (K * Real.exp (a * x))) :
    DifferentiableOn ℂ (fun s => ∫ g in {g | lnd g < 0}, F g * exp (s * lnd g) ∂qm k n n) {s | -a < s.re} ∧
      ∀ s : ℂ, 1 - a ≤ s.re → ‖∫ g in {g | lnd g < 0}, F g * exp (s * lnd g) ∂qm k n n‖ ≤ 2 * K := by
  have hl : Measurable (lnd : G k n → ℝ) := (reduction_theory_aux_two k n).lnd.1.measurable
  obtain ⟨h1, h2⟩ := rankinSelbergIntegrals_mel_holds (G k n) (qm k n n) (fun g => F g * (Real.exp (-(a * lnd g)) : ℂ)) lnd K
    (hF.mul (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (hl.const_mul _).neg))).aestronglyMeasurable hl hK fun x hx => by
      calc _ ≤ ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖F g‖ₑ * .ofReal (Real.exp (-(a * x))) ∂qm k n n := by
            refine setLIntegral_mono' (measurableSet_slab₂ x) fun g hg => ?_
            rw [enorm_mul, ← ofReal_norm (_ : ℂ), ← ofReal_norm (_ : ℂ), Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            gcongr
            exact hg.1
        _ ≤ .ofReal (K * Real.exp (a * x)) * .ofReal (Real.exp (-(a * x))) := by
            rw [lintegral_mul_const _ hF.enorm]; gcongr; exact h x hx
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; simp
  have e : ∀ s : ℂ, ∫ g in {g | lnd g < 0}, F g * exp (s * lnd g) ∂qm k n n =
      ∫ g in {g | lnd g < 0}, F g * (Real.exp (-(a * lnd g)) : ℂ) * exp ((s + a) * lnd g) ∂qm k n n := fun s => by
    congr 1; funext g
    rw [mul_assoc, ofReal_exp, ← Complex.exp_add]; congr 2; push_cast; ring
  simp only [e]
  refine ⟨h1.comp (differentiableOn_id.add_const (a : ℂ)) fun s hs => ?_, fun s hs => ?_⟩
  · have : -a < s.re := hs
    show 0 < (s + a).re
    simp only [add_re, ofReal_re]; linarith
  · have r : 1 ≤ (s + a).re := by simp only [add_re, ofReal_re]; linarith
    refine (h2 _ (by linarith)).2.trans ?_
    have : 1 / (s + a).re ≤ 1 := (div_le_one (by linarith)).2 r
    nlinarith

end GeneralLinearForms.Growth
