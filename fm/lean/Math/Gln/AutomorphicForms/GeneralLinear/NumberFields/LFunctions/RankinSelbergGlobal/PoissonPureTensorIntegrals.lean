import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.RootExchangeColumns

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant iteratedLocalOperators)
open GeneralLinearForms.Growth.RootExchange₄ (el cl HeisenbergExchange)
namespace Poisson
open GeneralLinearForms.Growth.RootExchange₄ GeneralLinearForms.Proofs₂ Exchange
open scoped ENNReal
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {m : ℕ} {u : Pl K}

theorem exists_modulus_localNorm_le (S : Finset (Pl K)) (ε : Pl K → ℝ) (h : ∀ u ∈ S, 0 < ε u) : ∃ M : (Ad K)ˣ, IsModulus₂ S M ∧ ∀ u ∈ S, ‖pv u M.val‖ ≤ ε u := by
  obtain ⟨e, h1, h2⟩ := (eventually_mem_nhdsWithin.and (((eventually_all_finset S).2 fun u hu => ge_mem_nhds (h u hu)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).exists
  obtain ⟨M, hM, hm⟩ := WhittakerSeriesGluing.exM (adelic_analysis_basis_statement K) S e h1
  exact ⟨M, hM, fun u hu => (hm u hu).2.trans (h2 u hu)⟩
theorem exists_den (S : Finset (Pl K)) (β : Pl K → ℝ) : ∃ M : (Ad K)ˣ, IsModulus₂ S M ∧ ∀ x : Ad K, (∀ u ∈ S, ‖pv u x‖ ≤ β u) → (∀ u ∉ S, ‖pv u x‖ ≤ 1) → IsIntegralAdele₂ (M.val * x) := by
  obtain ⟨M, hM, hm⟩ := exists_modulus_localNorm_le S (fun u => (max (β u) 1)⁻¹) fun u _ => by positivity
  refine ⟨M, hM, fun x h h' u => ?_⟩
  rw [map_mul, norm_mul]
  by_cases hu : u ∈ S
  · exact (mul_le_mul (hm u hu) ((h u hu).trans (le_max_left _ 1)) (norm_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  · rw [hM.2.2 u hu, one_mul]; exact h' u hu

theorem summable (S : Finset (Pl K)) (β : Pl K → ℝ) (T : (Fin m → Ad K) → ℂ) (h1 : ∀ y, T y ≠ 0 → (∀ u ∈ S, ‖pv u ∘ y‖ ≤ β u) ∧ ∀ u ∉ S, ‖pv u ∘ y‖ ≤ 1)
    (h2 : ∀ N : ℕ, ∃ C, ∀ y, (1 + ‖pinf ∘ y‖) ^ N * ‖T y‖ ≤ C) (g : G K m) : Summable fun ξ : Fin m → K => ‖T (g.inv *ᵥ ra ξ)‖ := by
  have Bs := adelic_analysis_basis_statement K
  obtain ⟨M₁, m1, k1⟩ := exists_den S β
  have fin : {u | ¬∀ i k, ‖pv u (g.val i k)‖ ≤ 1}.Finite := eventually_all.2 fun i => eventually_all.2 fun k => Bs.ae _
  obtain ⟨M₂, m2, k2⟩ := exists_den fin.toFinset fun u => ‖fun p : Fin m × Fin m => pv u (g.val p.1 p.2)‖
  have k3 : ∀ i k, IsIntegralAdele₂ (M₂.val * g.val i k) := fun i k => k2 _ (fun u _ => norm_le_pi_norm (fun p : Fin m × Fin m => pv u (g.val p.1 p.2)) (i, k)) fun u hu => (not_not.1 (fin.mem_toFinset.not.1 hu)) i k
  obtain ⟨j, hj⟩ := exists_lintegral_prod_lt_top (k := K) (ι := Fin m)
  have ms : Measurable fun z : Fin m → Ad K => ENNReal.ofReal (∏ a, gz j (M₂ * M₁) (z a)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun a _ => (IntegrabilityTorusMajorant.measurable_decayWeight Bs _ _).comp (measurable_pi_apply a))
  have u1 := (unfold ms).trans_lt (hj _ (by simp [m1.1, m2.1]))
  have : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm
  have := (adelicAnalysis_average_holds K (Fin m)).prob
  obtain ⟨z, hz, hz'⟩ := ((ae_restrict_mem (MeasurableSet.univ_pi fun _ => (adelic_analysis_strong_approximation K).2.1)).and (ae_lt_top (Measurable.tsum fun ξ => ms.comp (measurable_const_add _)) u1.ne)).exists
  have g0 := fun x : Fin m → Ad K => Finset.prod_nonneg (s := Finset.univ) fun a _ => IntegrabilityTorusMajorant.decayWeight_nonneg₃ j (M₂ * M₁) (x a)
  have s1 := ENNReal.summable_toReal hz'.ne
  simp only [Function.comp, ENNReal.toReal_ofReal (g0 _)] at s1
  obtain ⟨C, hC⟩ := h2 (j * m)
  have C0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  set A : ℝ := 1 + ‖pinf ∘ z‖ + ∑ i, ∑ k, ‖pinf (g.val i k)‖ with hA
  refine (s1.mul_left (C * A ^ (j * m))).of_nonneg_of_le (fun _ => norm_nonneg _) fun ξ => ?_
  set y := g.inv *ᵥ ra ξ with hy
  have e : ∀ a, (-ra ξ + z) a = -(∑ k, g.val a k * y k) + z a := fun a => by
    have : g.val *ᵥ y = ra ξ := by rw [hy, mulVec_mulVec, g.val_inv, one_mulVec]
    rw [← this]; rfl
  by_cases h0 : T y = 0
  · rw [h0, norm_zero]; exact mul_nonneg (by positivity) (g0 _)
  have b : ∀ a, ((A * (1 + ‖pinf ∘ y‖)) ^ j)⁻¹ ≤ gz j (M₂ * M₁) ((-ra ξ + z) a) := fun a => by
    rw [gz, if_pos]
    · gcongr
      rw [e, map_add, map_neg, map_sum]
      have a1 : ‖∑ k, pinf (g.val a k * y k)‖ ≤ (∑ i, ∑ k, ‖pinf (g.val i k)‖) * ‖pinf ∘ y‖ := by
        refine (norm_sum_le_of_le (n := fun k => ‖pinf (g.val a k)‖ * ‖pinf ∘ y‖) _ fun k _ => ?_).trans ?_
        · rw [map_mul]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (pinf ∘ y) k) (norm_nonneg _))
        · rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ k, ‖pinf (g.val i k)‖) (fun _ _ => by positivity) (Finset.mem_univ a)) (norm_nonneg _)
      have a2 : ‖pinf (z a)‖ ≤ ‖pinf ∘ z‖ := norm_le_pi_norm (pinf ∘ z) a
      have a3 := norm_add_le (-∑ k, pinf (g.val a k * y k)) (pinf (z a))
      have a4 : 0 ≤ ∑ i, ∑ k, ‖pinf (g.val i k)‖ := by positivity
      rw [norm_neg] at a3
      nlinarith [norm_nonneg (pinf ∘ y), norm_nonneg (pinf ∘ z), mul_nonneg (norm_nonneg (pinf ∘ y)) (norm_nonneg (pinf ∘ z))]
    · rw [e, mul_add, mul_neg, Finset.mul_sum, Units.val_mul]
      refine PureTensorFourierTransform.integralAdele_add Bs (PureTensorFourierTransform.neg_integralAdele (Finset.sum_induction _ _ (fun _ _ => PureTensorFourierTransform.integralAdele_add Bs) (fun u => by simp) fun k _ => ?_))
        (PureTensorFourierTransform.mul_integralAdele (PureTensorFourierTransform.mul_integralAdele m2.2.1 m1.2.1) (hz a trivial).2)
      rw [mul_mul_mul_comm]
      exact PureTensorFourierTransform.mul_integralAdele (k3 a k) (k1 _ (fun u hu => (norm_le_pi_norm (pv u ∘ y) k).trans ((h1 y h0).1 u hu)) fun u hu => (norm_le_pi_norm (pv u ∘ y) k).trans ((h1 y h0).2 u hu))
  have b1 := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by positivity) fun a _ => b a
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul, mul_pow] at b1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b1 (by positivity))
  have := hC y
  have A0 : A ≠ 0 := by positivity
  field_simp
  linarith

theorem cs_sum {X ι : Type} [TopologicalSpace X] (s : Finset ι) (f : ι → X → ℂ) (h : ∀ i, HasCompactSupport (f i)) : HasCompactSupport fun x => ∑ i ∈ s, f i x := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => HasCompactSupport.add) HasCompactSupport.zero fun i _ => h i
def cut (M : (Ad K)ˣ) (Φ : ∀ u : Pl K, (Fin m → kv u) → ℂ) (f : (Fin m → EE K) → ℂ) (P : Finset (Pl K)) (x : Fin m → Ad K) : ℂ :=
  (if ∀ u ∉ P, ‖pv u ∘ x‖ ≤ ‖pv u M.val‖ then ∏ u ∈ P, Φ u (pv u ∘ x) else 0) * f (pinf ∘ x)
theorem cut_int {S : Finset (Pl K)} {M : (Ad K)ˣ} (hM : IsModulus₂ S M) (Φ) {f : (Fin m → EE K) → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f) (ν : ∀ u : Pl K, (Fin m → kv u) →₀ ℂ) (P : Finset (Pl K))
    (h : ∀ u ∈ P, ∀ y, Φ u y = ∑ b ∈ (ν u).support, ν u b * if ‖y - b‖ ≤ ‖pv u M.val‖ then 1 else 0) : Continuous (cut M Φ f P) ∧ HasCompactSupport (cut M Φ f P) ∧
      ∫ x, cut M Φ f P x ∂muP K _ = (∏ u ∈ P, ∑ b ∈ (ν u).support, ν u b) * ((((base K m).choose * ∏ u ∈ S, ‖pv u M.val‖) ^ m : ℝ) * ∫ p, f p) := by
  have Bs := adelic_analysis_basis_statement K
  have := (adelicAnalysis_average_holds K (Fin m)).haar
  induction P using Finset.induction_on with
  | empty =>
    have e : cut M Φ f ∅ = {z : Fin m → Ad K | ∀ u, ‖pv u ∘ z‖ ≤ ‖pv u M.val‖}.indicator fun z => f (pinf ∘ z) := by
      funext z; simp [cut, Set.indicator_apply]
    have o : IsClopen {z : Fin m → Ad K | ∀ u, ‖pv u ∘ z‖ ≤ ‖pv u M.val‖} := by
      simp only [← integral_inv_mul_iff_norm_le, Set.ofPred_forall]
      exact isClopen_iInter_of_finite fun i => Bs.opn.preimage (continuous_const.mul (continuous_apply i))
    obtain ⟨R, hR⟩ := hf'.isCompact.isBounded.exists_norm_le
    rw [e, integral_indicator o.isOpen.measurableSet, ((base K m).choose_spec.2 S M hM f (hf.integrable_of_hasCompactSupport hf')).2]
    refine ⟨o.continuous_indicator (hf.comp (continuous_pi fun i => Bs.cont.1.comp (continuous_apply i))),
      HasCompactSupport.intro (isCompact_univ_pi fun _ => adelic_analysis_box_statement K R) fun z hz => by_contra fun h0 => hz fun i _ => ?_, by simp⟩
    obtain ⟨a, b⟩ := Set.indicator_apply_ne_zero.1 h0
    exact ⟨(norm_le_pi_norm (pinf ∘ z) i).trans (hR _ (subset_tsupport _ b)), fun u => (norm_le_pi_norm (pv u ∘ z) i).trans ((a u).trans (hM.2.1 u))⟩
  | insert u P hu ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun w hw => h w (Finset.mem_insert_of_mem hw)
    have e : cut M Φ f (insert u P) = fun x => ∑ b ∈ (ν u).support, ν u b * cut M Φ f P (x - ev u ∘ b) := by
      funext x
      have a1 : ∀ b : Fin m → kv u, pinf ∘ (x - ev u ∘ b) = pinf ∘ x := fun b => by funext i; simp [(Bs.ev u _).1]
      have a2 : ∀ b : Fin m → kv u, pv u ∘ (x - ev u ∘ b) = pv u ∘ x - b := fun b => by funext i; simp [(Bs.ev u _).2.1]
      have a3 : ∀ b : Fin m → kv u, ∀ w ≠ u, pv w ∘ (x - ev u ∘ b) = pv w ∘ x := fun b w hw => by funext i; simp [(Bs.ev u _).2.2 w hw]
      have a4 : ∀ b : Fin m → kv u, (∀ w ∉ P, ‖pv w ∘ (x - ev u ∘ b)‖ ≤ ‖pv w M.val‖) ↔ (∀ w ∉ insert u P, ‖pv w ∘ x‖ ≤ ‖pv w M.val‖) ∧ ‖pv u ∘ x - b‖ ≤ ‖pv u M.val‖ := fun b => by
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun k => ⟨fun w hw => a3 b w hw.1 ▸ k w hw.2, a2 b ▸ k u hu⟩, fun k w hw => ?_⟩
        by_cases c : w = u
        · subst c; rw [a2]; exact k.2
        · rw [a3 b w c]; exact k.1 w ⟨c, hw⟩
      have a5 : ∀ b : Fin m → kv u, ∏ w ∈ P, Φ w (pv w ∘ (x - ev u ∘ b)) = ∏ w ∈ P, Φ w (pv w ∘ x) := fun b => Finset.prod_congr rfl fun w hw => by rw [a3 b w fun c => hu (c ▸ hw)]
      simp only [cut, a1, a4, a5, Finset.prod_insert hu, h u (Finset.mem_insert_self ..)]
      by_cases c : ∀ w ∉ insert u P, ‖pv w ∘ x‖ ≤ ‖pv w M.val‖
      · simp only [eq_true c, true_and, if_true, Finset.sum_mul, mul_assoc, ite_mul, one_mul, zero_mul]
      · simp only [eq_false c, false_and, if_false, zero_mul, mul_zero, Finset.sum_const_zero]
    have c1 : ∀ b : Fin m → kv u, Continuous fun x => ν u b * cut M Φ f P (x - ev u ∘ b) := fun b => continuous_const.mul (i1.comp (continuous_id.sub continuous_const))
    have c2 : ∀ b : Fin m → kv u, HasCompactSupport fun x => ν u b * cut M Φ f P (x - ev u ∘ b) := fun b => (i2.comp_homeomorph (Homeomorph.subRight (ev u ∘ b))).mul_left
    rw [e]
    refine ⟨continuous_finsetSum _ fun b _ => c1 b, cs_sum _ _ c2, ?_⟩
    rw [integral_finsetSum _ fun b _ => (c1 b).integrable_of_hasCompactSupport (c2 b)]
    simp only [integral_const_mul, integral_sub_right_eq_self, i3, Finset.prod_insert hu, Finset.sum_mul, mul_assoc]

theorem tensor (L : ∀ u : Pl K, Place u) (S : Finset (Pl K)) (m : ℕ) : ∃ c : ℂ, ∀ (Φ : ∀ u : Pl K, (Fin m → kv u) → ℂ) (f : (Fin m → EE K) → ℂ), (∀ u ∈ S, IsLocallyConstant (Φ u) ∧ HasCompactSupport (Φ u)) →
    Continuous f → HasCompactSupport f → (Continuous fun x => finitePart S Φ x * f (pinf ∘ x)) ∧ (HasCompactSupport fun x => finitePart S Φ x * f (pinf ∘ x)) ∧
      ∫ x, finitePart S Φ x * f (pinf ∘ x) ∂muP K _ = (∏ u ∈ S, ∫ x, Φ u x ∂(WeightedShifting.vec (L u).μ m)) * (c * ∫ p, f p) := by
  refine ⟨((base K m).choose * ∏ u ∈ S, √‖(L u).δ.val‖ : ℝ) ^ m, fun Φ f hΦ hf hf' => ?_⟩
  choose! ε ε0 hε using fun u hu => test_span (L u) (hΦ u hu).1 (hΦ u hu).2
  obtain ⟨M, hM, hm⟩ := exists_modulus_localNorm_le S ε ε0
  choose! ν hν using fun u hu => hε u hu (Units.mk0 _ (localComponent_unit_ne_zero₂ M u)) (hm u hu)
  have e : cut M Φ f S = fun x => finitePart S Φ x * f (pinf ∘ x) := by
    funext x
    rw [cut, finitePart, forall₂_congr fun u hu => by rw [hM.2.2 u hu]]
  have := cut_int hM Φ hf hf' ν S fun u hu y => by rw [hν u hu]; simp [Finsupp.sum, ballTruncatedRowCharacter]
  rw [e] at this
  refine ⟨this.1, this.2.1, this.2.2.trans ?_⟩
  have a : ∀ u ∈ S, ∫ x, Φ u x ∂(WeightedShifting.vec (L u).μ m) = (∑ b ∈ (ν u).support, ν u b) * ((‖pv u M.val‖ / √‖(L u).δ.val‖ : ℝ) : ℂ) ^ m := fun u hu => by
    have := proper u
    have := (L u).self.haar
    have : IsFiniteMeasureOnCompacts (WeightedShifting.vec (L u).μ m) := by unfold WeightedShifting.vec; infer_instance
    have w := fun b => isLocallyConstant_hasCompactSupport_wave (L u) (Units.mk0 _ (localComponent_unit_ne_zero₂ M u)) b (0 : Fin m → kv u)
    have w' := fun b => fourier_wave₂ (L u) (Units.mk0 _ (localComponent_unit_ne_zero₂ M u)) b (0 : Fin m → kv u) 0
    simp only [hat, dotProduct_zero, AddChar.map_zero_eq_one, mul_one, Units.val_mk0] at w'
    rw [hν u hu, Finset.sum_mul]
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ fun b _ => ((w b).1.continuous.integrable_of_hasCompactSupport (w b).2).const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, w', ballTruncatedRowCharacter, if_pos (by rw [neg_zero, sub_zero, norm_zero]; exact norm_nonneg _)]; simp
  have p2 : ((∏ u ∈ S, √‖(L u).δ.val‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Finset.prod_pos fun u _ => Real.sqrt_pos.2 (norm_pos_iff.2 (L u).δ.ne_zero)).ne'
  rw [Finset.prod_congr rfl a, Finset.prod_mul_distrib, Finset.prod_pow, ← ofReal_prod, Finset.prod_div_distrib, ofReal_pow, ofReal_mul, ofReal_mul, ofReal_div, div_pow, mul_pow, mul_pow]
  field_simp

end Poisson
end GeneralLinearForms.Pairs
