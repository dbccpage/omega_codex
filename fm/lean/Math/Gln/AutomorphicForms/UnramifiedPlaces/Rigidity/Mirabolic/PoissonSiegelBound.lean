import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.PoissonSiegelParseval
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergIntegrals (cut)
open GeneralLinearForms.Proofs₂.ContinuationEqualRank
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (isIntegralAdele_mul decayWeight_nonneg₃)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem infiniteCharacter_add (x y : EE k) : ee (x + y) = ee x * ee y := by
  simp only [ee, map_add, ofReal_add, mul_add, Complex.exp_add]
theorem norm_infiniteCharacter (x : EE k) : ‖ee x‖ = 1 := by
  rw [ee, show 2 * Real.pi * I * Algebra.trace ℝ (EE k) x = (2 * Real.pi * Algebra.trace ℝ (EE k) x : ℝ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

variable (k m) in
theorem arch (K : ℕ) : ∃ C > (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∃ b : (Fin m → EE k) → ℝ, 0 ≤ b ∧ Continuous b ∧ (∀ x, b x ≠ 0 → ‖x‖ < ε) ∧
    ∀ e, ∫ x, (b (x - e) : ℂ) = 1 ∧ ∀ u, ‖∫ x, conj (ee (x ⬝ᵥ u)) * b (x - e)‖ * (1 + ‖u‖) ^ K ≤ C / ε ^ K := by
  have bs0 : BorelSpace (EE k) := Prod.borelSpace
  have bs : BorelSpace (Fin m → EE k) := Pi.borelSpace
  have i1 : (volume : Measure (EE k)).IsAddHaarMeasure := inferInstance
  have i2 : MeasurableAdd (EE k) := inferInstance
  have i3 : SigmaFinite (volume : Measure (EE k)) := inferInstance
  have i4 : (volume : Measure (Fin m → EE k)).IsAddHaarMeasure := inferInstance
  let f : ContDiffBump (0 : Fin m → EE k) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨β, b0, bs, bc, b1, bI⟩ : ∃ β : (Fin m → EE k) → ℝ, (∀ x, 0 ≤ β x) ∧ ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      (∀ x, β x ≠ 0 → ‖x‖ < 1) ∧ ∫ x, β x = 1 :=
    ⟨f.normed volume, f.nonneg_normed, f.contDiff_normed, f.hasCompactSupport_normed, fun x hx => by
      have := (f.support_normed_eq (μ := volume)).subset hx
      rwa [mem_ball_zero_iff] at this, f.integral_normed⟩
  obtain ⟨c, hE⟩ := archimedean_fourier_transform_holds k m
  obtain ⟨-, hdec, -⟩ := hE ℂ (fun x => (β x : ℂ)) (ofRealCLM.contDiff.comp bs) (bc.comp_left (g := ofReal) ofReal_zero) _ fun u => rfl
  obtain ⟨C, hC⟩ := hdec K
  have C0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  refine ⟨C + 1, by positivity, fun ε ⟨h0, h1⟩ => ?_⟩
  set d := Module.finrank ℝ (Fin m → EE k)
  have key (e u : Fin m → EE k) : ∫ x, conj (ee (x ⬝ᵥ u)) * ((ε ^ d)⁻¹ * β (ε⁻¹ • (x - e)) : ℝ) =
      conj (ee (e ⬝ᵥ u)) * ∫ x, conj (ee (x ⬝ᵥ (ε • u))) • (β x : ℂ) := by
    have := Measure.integral_comp_inv_smul_of_nonneg volume (fun x : Fin m → EE k => conj (ee (x ⬝ᵥ (ε • u))) • (β x : ℂ)) h0.le
    simp only [smul_dotProduct, dotProduct_smul, smul_smul, mul_inv_cancel₀ h0.ne', one_smul] at this
    rw [← integral_add_right_eq_self _ e]
    simp only [add_sub_cancel_right, add_dotProduct, infiniteCharacter_add, map_mul, dotProduct_smul]
    have e1 : (ε : ℂ) ^ d ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 h0.ne')
    rw [← inv_mul_cancel_left₀ e1 (∫ x, conj (ee (ε • (x ⬝ᵥ u))) • (β x : ℂ)), ← ofReal_pow, ← real_smul, ← this,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    push_cast; ring
  refine ⟨fun x => (ε ^ d)⁻¹ * β (ε⁻¹ • x), fun x => mul_nonneg (by positivity) (b0 _),
    continuous_const.mul (bs.continuous.comp (continuous_const_smul _)), fun x hx => ?_, fun e => ⟨?_, fun u => ?_⟩⟩
  · have := b1 _ (right_ne_zero_of_mul hx)
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_lt_iff₀ h0, mul_one] at this
  · have := key e 0
    simp only [smul_zero, dotProduct_zero, archAddChar_zero_eq_one, map_one, one_mul, one_smul] at this
    rw [this, integral_complex_ofReal, bI, ofReal_one]
  · rw [key, norm_mul, RCLike.norm_conj, norm_infiniteCharacter, one_mul, le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
    refine le_trans ?_ ((hC (ε • u)).trans (by linarith))
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    gcongr
    nlinarith

def rb (M : (Ad k)ˣ) (b : (Fin m → EE k) → ℝ) (x : Fin m → Ad k) : ℝ := if cut M x then b (pinf ∘ x - pinf ∘ lastRow₄ (1 : G k m)) else 0
theorem rb_eq_Fx (M : (Ad k)ˣ) (b : (Fin m → EE k) → ℝ) (x : Fin m → Ad k) :
    (rb M b x : ℂ) = CutoffArchimedeanFunction M (fun y => (b (y - pinf ∘ lastRow₄ (1 : G k m)) : ℂ)) x := by
  unfold rb CutoffArchimedeanFunction; split_ifs <;> simp
theorem cut_norm (M : (Ad k)ˣ) (x : Fin m → Ad k) : cut M x ↔ ∀ i v, ‖pv v (x i - lastRow₄ (1 : G k m) i)‖ ≤ ‖pv v M.val‖ := by
  refine forall_congr' fun i => forall_congr' fun v => ?_
  have : 0 < ‖pv v M.val‖ := norm_pos_iff.2 (M.isUnit.map (pv v)).ne_zero
  rw [map_mul, map_units_inv, norm_mul, norm_inv, inv_mul_le_iff₀ this, mul_one]
theorem one_le_row (hm : 0 < m) : 1 ≤ ‖pinf ∘ lastRow₄ (1 : G k m)‖ := by
  refine le_trans ?_ (norm_le_pi_norm _ (⟨m - 1, by omega⟩ : Fin m))
  rw [Function.comp, lastRow_one_apply, ite_eq_left (by show m - 1 + 1 = m; omega), map_one]
  exact one_le_norm_one _

theorem num {C₁ Cd β l ε t : ℝ} {K C : ℕ} (h1 : 0 ≤ C₁) (hβ : β ≤ 0) (hl : l ≤ 0) (h0 : 0 < ε) (hε : ε ≤ 1) (ht : 0 ≤ t) (c1 : 0 < C) (c2 : K ≤ C)
    (c3 : |Cd| ≤ C) (c4 : C₁ * |Cd| * Real.exp (-|Cd| * β) ≤ C) :
    C₁ / ε ^ K * (Cd * Real.exp (-t - 1 - Cd * (l + β))) ≤ C * (Real.exp (-l) / ε) ^ C * Real.exp (-t / C) := by
  have a1 := le_abs_self Cd
  have a0 := abs_nonneg Cd
  have a2 : (1 : ℝ) ≤ C := by exact_mod_cast c1
  have a3 : t / C ≤ t := div_le_self ht a2
  have a4 : ε ^ C ≤ ε ^ K := pow_le_pow_of_le_one h0.le hε c2
  calc _ ≤ C₁ / ε ^ K * (|Cd| * Real.exp (-t - 1 - Cd * (l + β))) := by gcongr
    _ ≤ C₁ / ε ^ C * (|Cd| * Real.exp (-|Cd| * β + C * -l + -t / C)) := by
        gcongr
        rw [neg_div]
        nlinarith
    _ = C₁ * |Cd| * Real.exp (-|Cd| * β) * (Real.exp (-l) / ε) ^ C * Real.exp (-t / C) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, div_pow]; ring
    _ ≤ _ := by gcongr

variable [AdeleTopologyProperties k]
theorem poisson_sub_mean_le_dual_series (Ψ : (Fin m → Ad k) → ℝ) (c : Continuous Ψ) (s : HasCompactSupport Ψ) (z : Ψ 0 = 0) (o : ft (fun x => (Ψ x : ℂ)) 0 = 1)
    (N : ℕ) (M : (Ad k)ˣ) (K : ℝ) (hK : 0 < K) (h : ∀ y, ‖ft (fun x => (Ψ x : ℂ)) y‖ ≤ K * ∏ i, gz N M (y i)) (g : G k m) :
    ‖Real.exp (lnd g) * ∑' ξ : NonzeroVector k m, Ψ (ra ξ.1 ᵥ* g.val) - 1‖ₑ ≤ ENNReal.ofReal K * ThetaMajorantSum N M g := by
  by_cases hg : ThetaMajorantSum N M g = ⊤
  · rw [hg, ENNReal.mul_top (by simpa using hK)]; exact le_top
  have sT : Summable fun ξ : Fin m → k => ‖ft (fun x => (Ψ x : ℂ)) (g.inv *ᵥ ra ξ)‖ := by
    refine summable_nz _ ?_
    have := ENNReal.summable_toReal hg
    simp only [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => decayWeight_nonneg₃ _ _ _)] at this
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ξ => h _) (this.mul_left K)
  obtain ⟨s1, e⟩ := conductorAsZeroCountLimit_holds k m (fun x => (Ψ x : ℂ)) g (continuous_ofReal.comp c) (s.comp_left (g := ofReal) ofReal_zero) sT
  rw [tsum_nz _ s1.of_norm, tsum_nz _ sT.of_norm] at e
  simp only [rationalVector_fin_zero, zero_vecMul, mulVec_zero, z, o, ofReal_zero, zero_add] at e
  have e2 : ((Real.exp (lnd g) * ∑' ξ : NonzeroVector k m, Ψ (ra ξ.1 ᵥ* g.val) - 1 : ℝ) : ℂ) = ∑' ξ : NonzeroVector k m, ft (fun x => (Ψ x : ℂ)) (g.inv *ᵥ ra ξ.1) := by
    rw [ofReal_sub, ofReal_mul, ofReal_tsum, e, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
    simp
  rw [← ofReal_norm, ← Complex.norm_real, ofReal_norm, e2, ThetaMajorantSum, ← ENNReal.tsum_mul_left]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun ξ => ?_)
  rw [← ENNReal.ofReal_mul hK.le, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h _)

variable (k) in
theorem main (hm : 0 < m) : ∃ C : ℕ, 0 < C ∧ ∀ M : (Ad k)ˣ, IsModulus₂ Set.univ M → ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∃ b : (Fin m → EE k) → ℝ, 0 ≤ b ∧ (∀ x, b x ≠ 0 → ‖x‖ ≤ ε) ∧
    Continuous (rb M b) ∧ HasCompactSupport (rb M b) ∧ ∫ x, rb M b x ∂muP k (Fin m) = 1 ∧ ∀ t ≥ (0 : ℝ),
    ∫⁻ g in {g | lnd g ∈ Set.Icc (-t - 1) (-t - 1 + 1)}, ‖Real.exp (lnd g) * ∑' ξ : NonzeroVector k m, rb M b (ra ξ.1 ᵥ* g.val) - 1‖ₑ ∂qm k m m ≤
      .ofReal (C * (Real.exp (-ln M) / ε) ^ C * Real.exp (-t / C)) := by
  have hb := adelic_analysis_basis_statement k
  have hl := adelic_analysis_logarithm_statement k
  have hp := adelic_analysis_additive_character k
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  obtain ⟨c, c0, hc⟩ := adelic_analysis_fourier_transform k m
  obtain ⟨N, Cd, hdu⟩ := s_RankinSelbergIntegrals_St_dual k m hm
  obtain ⟨C₁, hC₁, H⟩ := arch k m (N * m)
  obtain ⟨C, hC⟩ := exists_nat_ge (max (max 1 ((N * m : ℕ) : ℝ)) (max |Cd| (C₁ * |Cd| * Real.exp (-|Cd| * ln D⁻¹))))
  simp only [max_le_iff, Nat.cast_le, Nat.one_le_cast] at hC
  refine ⟨C, hC.1.1, fun M hM ε hε => ?_⟩
  obtain ⟨b, b0, bc, bs, hI⟩ := H ε hε
  obtain ⟨I1, I2⟩ := hI (pinf ∘ lastRow₄ (1 : G k m))
  have h0 := hε.1
  have hDi : pinf (D⁻¹).val = 1 := by
    have : pinf D.val * pinf (D⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
    rwa [hD.1, one_mul] at this
  have hM' : IsModulus₂ Set.univ (M * D⁻¹) :=
    ⟨by rw [Units.val_mul, map_mul, hM.1, hDi, one_mul], by rw [Units.val_mul]; exact isIntegralAdele_mul hM.2.1 hD.2.1, fun v hv => absurd trivial hv⟩
  obtain ⟨a, a0, ha⟩ : ∃ a > (0 : ℝ), (c : ℂ) * Real.exp (m * ln M) * a = 1 :=
    ⟨(c * Real.exp (m * ln M))⁻¹, by positivity, by rw [← ofReal_mul, ← ofReal_mul, mul_inv_cancel₀ (by positivity), ofReal_one]⟩
  set b' : (Fin m → EE k) → ℝ := fun x => a * b x with hb'
  have bs' (x) (hx : b' x ≠ 0) : ‖x‖ < ε := bs x (right_ne_zero_of_mul hx)
  set f : (Fin m → EE k) → ℂ := fun y => (b' (y - pinf ∘ lastRow₄ (1 : G k m)) : ℂ) with hf
  have fc : Continuous f := continuous_ofReal.comp (continuous_const.mul (bc.comp (continuous_id.sub continuous_const)))
  have fs : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (pinf ∘ lastRow₄ (1 : G k m)) ε) fun x hx => by
    by_contra h
    exact hx (mem_closedBall_iff_norm.2 (bs' _ (ofReal_ne_zero.1 h)).le)
  have e : (fun x => (rb M b' x : ℂ)) = CutoffArchimedeanFunction M f := funext (rb_eq_Fx M b')
  have e' : rb M b' = re ∘ CutoffArchimedeanFunction M f := by rw [← e]; rfl
  have rc : Continuous (rb M b') := e' ▸ continuous_re.comp (continuous_cutoffTensor hb M f fc)
  have rs : HasCompactSupport (rb M b') := e' ▸ (hasCompactSupport_Fx hb adelic_analysis_box_statement M hM.2.1 f fs).comp_left zero_re
  have F (y : Fin m → Ad k) : ft (fun x => (rb M b' x : ℂ)) y = if ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * y i) then
      conj (psi (Proofs₂.ContinuationEqualRank.e' ⬝ᵥ y)) * ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ y))) * b (x - pinf ∘ lastRow₄ (1 : G k m)) else 0 := by
    rw [e, ft_Fx_eq_ite_integral hb hc D M hD hM.1 f fc fs]
    congr 1
    simp only [hf, hb', ofReal_mul, mul_left_comm _ (a : ℂ)]
    rw [integral_const_mul]
    linear_combination (conj (psi (Proofs₂.ContinuationEqualRank.e' ⬝ᵥ y)) * ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ y))) * b (x - pinf ∘ lastRow₄ (1 : G k m))) * ha
  have p0 : psi (0 : Ad k) = 1 := by simpa using hp.2.2.2.1 0
  have o : ft (fun x => (rb M b' x : ℂ)) 0 = 1 := by
    rw [F, ite_eq_left fun i => by simpa using zero_integralAdele, pinf_comp_zero]
    simp only [dotProduct_zero, p0, archAddChar_zero_eq_one, map_one, one_mul, I1]
  have z : rb M b' 0 = 0 := by
    unfold rb
    split_ifs
    · by_contra h
      have := bs' _ h
      rw [pinf_comp_zero, zero_sub, norm_neg] at this
      linarith [one_le_row (k := k) hm, hε.2]
    · rfl
  have K0 : 0 < C₁ / ε ^ (N * m) := by positivity
  have le (y : Fin m → Ad k) : ‖ft (fun x => (rb M b' x : ℂ)) y‖ ≤ C₁ / ε ^ (N * m) * ∏ i, gz N (M * D⁻¹) (y i) := by
    rw [F]
    split_ifs with h
    · rw [norm_mul, RCLike.norm_conj, hp.2.1, one_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_pow_le_prod_gauge N _ y h) K0.le)
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact I2 _
    · rw [norm_zero]; exact mul_nonneg K0.le (Finset.prod_nonneg fun i _ => decayWeight_nonneg₃ _ _ _)
  refine ⟨b', fun x => mul_nonneg a0.le (b0 x), fun x hx => (bs' x hx).le, rc, rs, ?_, fun t ht => ?_⟩
  · simp only [ft, dotProduct_zero, p0, map_one, mul_one, integral_complex_ofReal] at o
    exact_mod_cast o
  · refine (lintegral_mono (poisson_sub_mean_le_dual_series _ rc rs z o N _ _ K0 le)).trans ?_
    rw [lintegral_const_mul _ (measurable_gaugeSum hb N _)]
    refine (mul_le_mul' le_rfl (hdu _ _ hM' (by linarith))).trans ?_
    rw [← ENNReal.ofReal_mul K0.le, hl.mul]
    exact ENNReal.ofReal_le_ofReal (num hC₁.le (ideleLogNorm_nonpos_of_integral hl _ hDi hD.2.1) (ideleLogNorm_nonpos_of_integral hl M hM.1 hM.2.1) h0 hε.2 ht hC.1.1 hC.1.2 hC.2.1 hC.2.2)

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.PoissonSiegelParseval
