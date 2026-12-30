import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.AlmostEverywhereNonzero

open Matrix MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldedIntegralFactorisation
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

open Classical in
def aa (W : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (q : GL (Fin n) 𝕜 × (Fin n → 𝕜)) : ℝ :=
  (if ∀ j, q.2 j ≠ 0 then 1 else 0) * (‖W (tk q)‖ ^ 2 * Φ (ArchimedeanWhittaker.lastRow₃ (tk q)) * (dl q).toReal)
def el (q : GL (Fin n) 𝕜 × (Fin n → 𝕜)) : ℝ := Real.log (md (tk q).val.det)
def SquareNormIntegrand (W : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ) (g : GL (Fin n) 𝕜) : ℂ :=
  ((‖W g‖ ^ 2 * Φ (ArchimedeanWhittaker.lastRow₃ g) : ℝ) : ℂ) * mp g.val.det x
def bb (W : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ) (q : GL (Fin n) 𝕜 × (Fin n → 𝕜)) : ℝ :=
  aa W Φ q * Real.exp (x * el q)

theorem iwasawaIntegrand_squareNormIntegrand (W : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ) (q : GL (Fin n) 𝕜 × (Fin n → 𝕜)) :
    inI (SquareNormIntegrand W Φ x) q.1 q.2 = ((bb W Φ x q : ℝ) : ℂ) := by
  by_cases h : ∀ j, q.2 j ≠ 0
  · rw [← loc _ q h]
    simp only [bb, aa, if_pos h, SquareNormIntegrand, el, mp, one_mul]
    push_cast
    ring
  · unfold inI bb aa
    rw [dif_neg h, if_neg h]; simp

theorem bb_nonneg_of_nonneg {W : GL (Fin n) 𝕜 → ℂ} {Φ : (Fin n → 𝕜) → ℝ} (hΦ : ∀ y, 0 ≤ Φ y) (x : ℝ) (q) : 0 ≤ bb W Φ x q := by
  unfold bb aa
  have := hΦ (ArchimedeanWhittaker.lastRow₃ (tk q))
  split_ifs <;> positivity

theorem lastRow_continuous : Continuous (ArchimedeanWhittaker.lastRow₃ : GL (Fin n) 𝕜 → Fin n → 𝕜) := by
  unfold ArchimedeanWhittaker.lastRow₃
  refine continuous_pi fun b => continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact Continuous.matrix_elem Units.continuous_val a b
  · exact continuous_const

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem measurable_bb₃ {W : GL (Fin n) 𝕜 → ℂ} {Φ : (Fin n → 𝕜) → ℝ} (hW : Continuous W) (hΦ : Continuous Φ) (x : ℝ) :
    Measurable (bb W Φ x) := by
  unfold bb aa el
  have hs : MeasurableSet {q : GL (Fin n) 𝕜 × (Fin n → 𝕜) | ∀ j, q.2 j ≠ 0} := by
    have : {q : GL (Fin n) 𝕜 × (Fin n → 𝕜) | ∀ j, q.2 j ≠ 0} = ⋂ j, {q | q.2 j ≠ 0} := by ext q; simp
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    have hm : Measurable fun q : GL (Fin n) 𝕜 × (Fin n → 𝕜) => q.2 j := (measurable_pi_apply j).comp measurable_snd
    exact hm (measurableSet_singleton (0 : 𝕜)).compl
  have h1 : Measurable fun q : GL (Fin n) 𝕜 × (Fin n → 𝕜) => ‖W (tk q)‖ ^ 2 :=
    ((hW.measurable.comp measurable_tk).norm).pow_const 2
  have h2 : Measurable fun q : GL (Fin n) 𝕜 × (Fin n → 𝕜) => Φ (ArchimedeanWhittaker.lastRow₃ (tk q)) :=
    hΦ.measurable.comp (lastRow_continuous.measurable.comp measurable_tk)
  have h3 : Measurable fun q : GL (Fin n) 𝕜 × (Fin n → 𝕜) => Real.log (md (tk q).val.det) :=
    Real.measurable_log.comp (local_modulus_continuous.measurable.comp (Units.continuous_val.matrix_det.measurable.comp measurable_tk))
  exact ((Measurable.ite hs measurable_const measurable_const).mul ((h1.mul h2).mul measurable_dl.ennreal_toReal)).mul
    (Real.measurable_exp.comp (h3.const_mul x))

variable {ι : Type} [Fintype ι]

theorem prod_mul_exp_sum_eq_prod (W : ι → GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ) (p : ι → GL (Fin n) 𝕜 × (Fin n → 𝕜)) :
    (∏ i, aa (W i) Φ (p i)) * Real.exp (x * ∑ i, el (p i)) = ∏ i, bb (W i) Φ x (p i) := by
  unfold bb
  rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]

variable (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin n) 𝕜)) [IsProbabilityMeasure ν]

theorem INi_Ps_iff_integrable_bb (W : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ) :
    INi μ ν (SquareNormIntegrand W Φ x) ↔ Integrable (bb W Φ x) (ν.prod (Measure.pi fun _ => μ)) := by
  unfold INi
  simp only [iwasawaIntegrand_squareNormIntegrand]
  exact ⟨fun h => by simpa using h.re, fun h => h.ofReal⟩

theorem in_eq (W : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ) (h : INi μ ν (SquareNormIntegrand W Φ x)) :
    UnipotentQuotientIntegral₄ μ ν (SquareNormIntegrand W Φ x) = ((∫ q, bb W Φ x q ∂(ν.prod (Measure.pi fun _ => μ)) : ℝ) : ℂ) := by
  unfold UnipotentQuotientIntegral₄
  rw [← integral_prod _ h]
  simp only [iwasawaIntegrand_squareNormIntegrand]
  exact integral_ofReal

theorem L3 (W : ι → GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ) (h : ∀ i, INi μ ν (SquareNormIntegrand (W i) Φ x)) :
    Integrable (fun p : ι → GL (Fin n) 𝕜 × (Fin n → 𝕜) => ∏ i, bb (W i) Φ x (p i))
      (Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)) ∧
    ((∫ p : ι → GL (Fin n) 𝕜 × (Fin n → 𝕜), ∏ i, bb (W i) Φ x (p i)
      ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)) : ℝ) : ℂ) = ∏ i, UnipotentQuotientIntegral₄ μ ν (SquareNormIntegrand (W i) Φ x) := by
  have i1 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have i2 : SigmaFinite (ν.prod (Measure.pi fun _ : Fin n => μ)) := inferInstance
  constructor
  · exact Integrable.fintype_prod (f := fun i => bb (W i) Φ x) fun i => (INi_Ps_iff_integrable_bb μ ν _ _ _).1 (h i)
  · rw [integral_fintype_prod_eq_prod (μ := fun _ : ι => ν.prod (Measure.pi fun _ : Fin n => μ))
      (fun i => bb (W i) Φ x)]
    push_cast
    exact Finset.prod_congr rfl fun i _ => (in_eq μ ν _ _ _ (h i)).symm

theorem enorm_eq {W : GL (Fin n) 𝕜 → ℂ} {Φ : (Fin n → 𝕜) → ℝ} (hΦ : ∀ y, 0 ≤ Φ y) (x : ℝ) (q : GL (Fin n) 𝕜 × (Fin n → 𝕜)) :
    ‖inI (SquareNormIntegrand W Φ x) q.1 q.2‖ₑ = ENNReal.ofReal (bb W Φ x q) := by
  rw [iwasawaIntegrand_squareNormIntegrand, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (bb_nonneg_of_nonneg hΦ x q)]

theorem L4 (W : ι → GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ) (hW : ∀ i, Continuous (W i)) (hΦc : Continuous Φ)
    (hΦ : ∀ y, 0 ≤ Φ y)
    (h : Integrable (fun p : ι → GL (Fin n) 𝕜 × (Fin n → 𝕜) => ∏ i, bb (W i) Φ x (p i))
      (Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)))
    (hpos : ∀ i, 0 < ∫⁻ q : GL (Fin n) 𝕜 × (Fin n → 𝕜), ‖inI (SquareNormIntegrand (W i) Φ x) q.1 q.2‖ₑ ∂(ν.prod (Measure.pi fun _ => μ))) :
    ∀ i, INi μ ν (SquareNormIntegrand (W i) Φ x) := by
  have i1 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have i2 : SigmaFinite (ν.prod (Measure.pi fun _ : Fin n => μ)) := inferInstance
  have h1 : ∫⁻ p : ι → GL (Fin n) 𝕜 × (Fin n → 𝕜), ENNReal.ofReal (∏ i, bb (W i) Φ x (p i))
      ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => Finset.prod_nonneg fun i _ => bb_nonneg_of_nonneg hΦ x _)).1 h.2
  have h2 : ∫⁻ p : ι → GL (Fin n) 𝕜 × (Fin n → 𝕜), ENNReal.ofReal (∏ i, bb (W i) Φ x (p i))
      ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)) =
      ∏ i, ∫⁻ q, ENNReal.ofReal (bb (W i) Φ x q) ∂(ν.prod (Measure.pi fun _ => μ)) := by
    rw [← lint_pi' (ν.prod (Measure.pi fun _ : Fin n => μ)) ι (fun i q => ENNReal.ofReal (bb (W i) Φ x q))
      fun i => ENNReal.measurable_ofReal.comp (measurable_bb₃ (hW i) hΦc x)]
    refine lintegral_congr fun p => ?_
    exact ENNReal.ofReal_prod_of_nonneg fun i _ => bb_nonneg_of_nonneg hΦ x _
  rw [h2] at h1
  intro i
  rw [INi_Ps_iff_integrable_bb]
  refine ⟨(measurable_bb₃ (hW i) hΦc x).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => bb_nonneg_of_nonneg hΦ x q)).2 ?_⟩
  by_contra hc
  classical
  have htop : ∫⁻ q, ENNReal.ofReal (bb (W i) Φ x q) ∂(ν.prod (Measure.pi fun _ => μ)) = ⊤ := not_lt_top_iff.1 hc
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), htop, ENNReal.top_mul] at h1
  · exact lt_irrefl _ h1
  · refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    have := hpos j
    simp only [enorm_eq hΦ] at this
    exact this.ne'

theorem L5 (W : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ) (hΦ : ∀ y, 0 ≤ Φ y) (h : INi μ ν (SquareNormIntegrand W Φ x))
    (hpos : 0 < ∫⁻ q : GL (Fin n) 𝕜 × (Fin n → 𝕜), ‖inI (SquareNormIntegrand W Φ x) q.1 q.2‖ₑ ∂(ν.prod (Measure.pi fun _ => μ))) :
    UnipotentQuotientIntegral₄ μ ν (SquareNormIntegrand W Φ x) ≠ 0 := by
  rw [in_eq μ ν _ _ _ h]
  have hi := (INi_Ps_iff_integrable_bb μ ν _ _ _).1 h
  simp only [enorm_eq hΦ] at hpos
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := ν.prod (Measure.pi fun _ : Fin n => μ))
    (ae_of_all _ fun q => bb_nonneg_of_nonneg hΦ x q) hi.1
  have h2 := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => bb_nonneg_of_nonneg hΦ x q)).1 hi.2
  rw [h1]
  exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos hpos.ne' h2.ne).ne'

end GeneralLinearForms.Proofs₂.UnfoldedIntegralFactorisation
