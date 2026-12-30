import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.GroupIntegralHolomorphic

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Nat ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.Proofs₂.L_j35 (uf continuousAt_toUnit unit_open)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ut (t : 𝕜) : 𝕜ˣ := if h : t = 0 then 1 else Units.mk0 t h

lemma continuousOn_ut_compl_zero : ContinuousOn (ut : 𝕜 → 𝕜ˣ) {0}ᶜ := by
  rw [Units.isEmbedding_val₀.isInducing.continuousOn_iff]
  refine continuousOn_id.congr fun t ht => ?_
  have : t ≠ 0 := ht
  simp [ut, this]

def OO (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Set (Mx n 𝕜 × 𝕜) := {p | IsUnit (of p.1) ∧ p.2 ≠ 0}

lemma isOpen_auxiliary_set : IsOpen (OO n 𝕜) :=
  (unit_open.preimage continuous_fst).inter (isOpen_compl_singleton.preimage continuous_snd)

def ZeroExtensionDivModulus (Vf : 𝕜ˣ × GL (Fin n) 𝕜 → ℂ) (p : Mx n 𝕜 × 𝕜) : ℂ := (OO n 𝕜).piecewise (fun p => Vf (ut p.2, uf p.1)) 0 p / md p.2

lemma EE_of_isUnit (Vf : 𝕜ˣ × GL (Fin n) 𝕜 → ℂ) {x : Mx n 𝕜} (hx : IsUnit (of x)) (t : 𝕜) :
    ZeroExtensionDivModulus Vf (x, t) = (if h : t = 0 then 0 else Vf (Units.mk0 t h, uf x)) / md t := by
  by_cases h : t = 0
  · subst h
    have : ((x, 0) : Mx n 𝕜 × 𝕜) ∉ OO n 𝕜 := fun hp => hp.2 rfl
    simp [ZeroExtensionDivModulus, Set.piecewise_eq_of_notMem _ _ _ this]
  · have : ((x, t) : Mx n 𝕜 × 𝕜) ∈ OO n 𝕜 := ⟨hx, h⟩
    simp [ZeroExtensionDivModulus, Set.piecewise_eq_of_mem _ _ _ this, ut, h]

lemma EE_of_not_isUnit (Vf : 𝕜ˣ × GL (Fin n) 𝕜 → ℂ) {x : Mx n 𝕜} (hx : ¬ IsUnit (of x)) (t : 𝕜) : ZeroExtensionDivModulus Vf (x, t) = 0 := by
  have : ((x, t) : Mx n 𝕜 × 𝕜) ∉ OO n 𝕜 := fun hp => hx hp.1
  simp [ZeroExtensionDivModulus, Set.piecewise_eq_of_notMem _ _ _ this]

lemma EE_of_ne_zero (Vf : 𝕜ˣ × GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) {t : 𝕜} (h : t ≠ 0) :
    ZeroExtensionDivModulus Vf (x, t) = ex0 (fun y => Vf (Units.mk0 t h, y)) x / md t := by
  by_cases hx : IsUnit (of x)
  · rw [EE_of_isUnit _ hx, extendByZero_of_isUnit _ hx]; simp [h]
  · rw [EE_of_not_isUnit _ hx, extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp

lemma zeroExtensionDivModulus_zero (Vf : 𝕜ˣ × GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) : ZeroExtensionDivModulus Vf (x, 0) = 0 := by
  have : ((x, 0) : Mx n 𝕜 × 𝕜) ∉ OO n 𝕜 := fun hp => hp.2 rfl
  simp [ZeroExtensionDivModulus, Set.piecewise_eq_of_notMem _ _ _ this]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma measurable_zeroExtensionDivModulus {Vf : 𝕜ˣ × GL (Fin n) 𝕜 → ℂ} (hV : Continuous Vf) : Measurable (ZeroExtensionDivModulus Vf) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hmd : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  refine Measurable.div ?_ (Complex.measurable_ofReal.comp (hmd.comp measurable_snd))
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const isOpen_auxiliary_set.measurableSet
  refine hV.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
  · exact continuousOn_ut_compl_zero.comp continuousOn_snd fun p hp => hp.2
  · intro p hp
    exact ((continuousAt_toUnit p.1 hp.1).comp continuousAt_fst).continuousWithinAt

theorem fubini_torus_group (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Vf : 𝕜ˣ × GL (Fin n) 𝕜 → ℂ) (hV : Continuous Vf) (q : GL (Fin n) 𝕜 → ℂ) (hq : Measurable q)
    (Bd : GL (Fin n) 𝕜 → ℝ) (h1 : ∀ y, IUc μ (fun t => ((‖Vf (t, y)‖ : ℝ) : ℂ)))
    (h2 : ∀ y, ‖UnitsIntegral μ (fun t => ((‖Vf (t, y)‖ : ℝ) : ℂ))‖ ≤ Bd y)
    (h3 : Integrable (fun x => ‖ww q x‖ * Bd (uf x)) (muM μ n n)) :
    IUc μ (fun t => GeneralLinearIntegral μ fun y => Vf (t, y) * q y) ∧
      UnitsIntegral μ (fun t => GeneralLinearIntegral μ fun y => Vf (t, y) * q y) = GeneralLinearIntegral μ (fun y => UnitsIntegral μ (fun t => Vf (t, y)) * q y) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hH : (muM μ n n).IsAddHaarMeasure := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar μ
  have hE := measurable_zeroExtensionDivModulus hV
  have nE : ∀ {x : Mx n 𝕜} (hx : IsUnit (of x)) (t : 𝕜), ((‖ZeroExtensionDivModulus Vf (x, t)‖ : ℝ) : ℂ) =
      (if h : t = 0 then 0 else ((‖Vf (Units.mk0 t h, uf x)‖ : ℝ) : ℂ)) / md t := by
    intro x hx t
    rw [EE_of_isUnit _ hx]
    have : 0 ≤ md t := by unfold md; positivity
    by_cases h : t = 0
    · simp [h]
    · simp [h, abs_of_nonneg this]
  have iN : ∀ x : Mx n 𝕜, Integrable (fun t => ‖ZeroExtensionDivModulus Vf (x, t)‖) μ := by
    intro x
    by_cases hx : IsUnit (of x)
    · have := (h1 (uf x)).re
      unfold IUc at this
      refine this.congr (Eventually.of_forall fun t => ?_)
      simp only
      rw [← nE hx t]; simp
    · simp only [EE_of_not_isUnit _ hx, norm_zero]; exact integrable_zero _ _ _
  have iE : ∀ x : Mx n 𝕜, Integrable (fun t => ZeroExtensionDivModulus Vf (x, t)) μ := fun x =>
    (integrable_norm_iff (hE.comp measurable_prodMk_left).aestronglyMeasurable).1 (iN x)
  have bN : ∀ x : Mx n 𝕜, ∫ t, ‖ZeroExtensionDivModulus Vf (x, t)‖ ∂μ ≤ Bd (uf x) := by
    intro x
    have h0 : 0 ≤ Bd (uf x) := (norm_nonneg _).trans (h2 _)
    by_cases hx : IsUnit (of x)
    · have e : UnitsIntegral μ (fun t => ((‖Vf (t, uf x)‖ : ℝ) : ℂ)) = ((∫ t, ‖ZeroExtensionDivModulus Vf (x, t)‖ ∂μ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        unfold UnitsIntegral
        exact integral_congr_ae (Eventually.of_forall fun t => (nE hx t).symm)
      have := h2 (uf x)
      rw [e, Complex.norm_real] at this
      exact (le_abs_self _).trans this
    · simp only [EE_of_not_isUnit _ hx, norm_zero, integral_zero]; exact h0
  set Ph : Mx n 𝕜 × 𝕜 → ℂ := fun p => ww q p.1 * ZeroExtensionDivModulus Vf p with hPh
  have mP : Measurable Ph := ((measurable_densityWeight hq).comp measurable_fst).mul hE
  have iP : Integrable Ph ((muM μ n n).prod μ) := by
    rw [integrable_prod_iff mP.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => (iE x).const_mul (ww q x), ?_⟩
    refine h3.mono' (mP.aestronglyMeasurable.norm.integral_prod_right') (Eventually.of_forall fun x => ?_)
    simp only [hPh, norm_mul]
    rw [integral_const_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (bN x) (norm_nonneg _)
  have eT : ∀ t : 𝕜, ∫ x, Ph (x, t) ∂muM μ n n = (if h : t = 0 then 0 else GeneralLinearIntegral μ fun y => Vf (Units.mk0 t h, y) * q y) / md t := by
    intro t
    by_cases h : t = 0
    · subst h; simp [hPh, zeroExtensionDivModulus_zero]
    · simp only [h, dif_neg, not_false_eq_true]
      unfold GeneralLinearIntegral
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hPh, EE_of_ne_zero _ _ h, ww]
      by_cases hx : IsUnit (of x)
      · simp only [extendByZero_of_isUnit _ hx]; ring
      · simp only [extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp
  have eX : ∀ x : Mx n 𝕜, ∫ t, Ph (x, t) ∂μ = ex0 (fun y => UnitsIntegral μ (fun t => Vf (t, y)) * q y) x / md (of x).det ^ n := by
    intro x
    simp only [hPh]
    rw [integral_const_mul]
    by_cases hx : IsUnit (of x)
    · rw [extendByZero_of_isUnit _ hx, ww, extendByZero_of_isUnit _ hx]
      unfold UnitsIntegral
      simp only [EE_of_isUnit _ hx]
      ring
    · simp only [EE_of_not_isUnit _ hx, extendByZero_eq_zero_of_not_isUnit₂ _ hx, ww]; simp
  constructor
  · unfold IUc
    exact iP.integral_prod_right.congr (Eventually.of_forall fun t => eT t)
  · unfold UnitsIntegral
    rw [← integral_congr_ae (Eventually.of_forall fun t => eT t)]
    rw [← integral_integral_swap (f := fun x t => Ph (x, t)) iP]
    unfold GeneralLinearIntegral
    exact integral_congr_ae (Eventually.of_forall fun x => eX x)

end GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation
