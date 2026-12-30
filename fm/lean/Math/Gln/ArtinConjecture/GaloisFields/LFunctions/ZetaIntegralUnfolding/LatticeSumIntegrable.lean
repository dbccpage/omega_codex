import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.LeftDensity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def wt (X : Setup K N) (x : X.H) : ℝ := (1 + ‖x‖) ^ (-((Module.finrank ℝ X.H : ℝ) + 1))

def LatticeSumPointwiseBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q),
  X.Closed true η' → X.Closed false η → ∀ φ, X.IsTest φ → ∀ (C' C : Set X.H) (A' A : Finset (FiniteAdelicGeneralLinear₂ K N)),
  IsCompact C' → C' ⊆ X.cone → IsCompact C → C ⊆ X.cone → ∃ r : ℝ, ∀ s : ℂ, r < s.re → ∃ c : ℝ,
  ∀ w ∈ (Ray X C' A' ∩ DeterminantSlab₃ X) ×ˢ Ray X C A,
    ∑' l, ‖term X φ η' η s l w‖ₑ ≤ ENNReal.ofReal (c * (wt X w.1.1 * wt X w.2.1))

lemma wt_int (X : Setup K N) : Integrable (wt X) (volume : Measure X.H) :=
  integrable_one_add_norm (by linarith)

lemma wt_nonneg (X : Setup K N) (x : X.H) : 0 ≤ wt X x := by
  unfold wt; exact Real.rpow_nonneg (by positivity) _

lemma wt_meas (X : Setup K N) : Measurable (wt X) := by
  unfold wt
  exact (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (ne_of_gt (by positivity : (0:ℝ) < 1 + ‖x‖))) |>.measurable

lemma side_fin (X : Setup K N) (S : Set (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) (hS : S.Finite) :
    ∫⁻ z : X.Z, {z : X.Z | z.2 ∈ S}.indicator (fun z => ENNReal.ofReal (wt X z.1)) z ∂X.μ < ⊤ := by
  have hS' : MeasurableSet S := MeasurableSpace.measurableSet_top
  have e : (fun z : X.Z => {z : X.Z | z.2 ∈ S}.indicator (fun z => ENNReal.ofReal (wt X z.1)) z) =
      fun z => ENNReal.ofReal (wt X z.1) * S.indicator 1 z.2 := by
    funext z
    by_cases h : z.2 ∈ S
    · rw [Set.indicator_of_mem (show z ∈ {z : X.Z | z.2 ∈ S} from h), Set.indicator_of_mem h, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem (show z ∉ {z : X.Z | z.2 ∈ S} from h), Set.indicator_of_notMem h, mul_zero]
  rw [e]
  unfold Setup.μ
  rw [lintegral_prod_mul (f := fun x => ENNReal.ofReal (wt X x)) (g := S.indicator 1)
    (ENNReal.measurable_ofReal.comp (wt_meas X)).aemeasurable
    ((measurable_one.indicator hS').aemeasurable), lintegral_indicator_one hS']
  exact ENNReal.mul_lt_top (wt_int X).lintegral_lt_top (Measure.count_apply_lt_top.2 hS)

theorem lattice_sum_integrable_of_pointwise_bound (hC : Cnt) (hP : LatticeSumPointwiseBound) : LatticeSumCompactBound := by
  intro K _ _ N X η' η hη' hη φ hφ C' C A' A h1 h2 h3 h4
  obtain ⟨r, hr⟩ := hP K N X η' η hη' hη φ hφ C' C A' A h1 h2 h3 h4
  refine ⟨r, fun s hs => ?_⟩
  obtain ⟨c, hc⟩ := hr s hs
  have hcn := hC K N X
  have := measurableSingletonClass_levelQuotient X
  have hsf : SFinite X.μ := by unfold Setup.μ; infer_instance
  have hE : MeasurableSet ((Ray X C' A' ∩ DeterminantSlab₃ X) ×ˢ Ray X C A) :=
    ((ray_meas X h1.isClosed A').inter (measurableSet_Mset X hcn)).prod (ray_meas X h3.isClosed A)
  have hS'f : ((QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A' : Set (FiniteAdelicGeneralLinear₂ K N))).Finite := A'.finite_toSet.image _
  have hSf : ((QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A : Set (FiniteAdelicGeneralLinear₂ K N))).Finite := A.finite_toSet.image _
  have hm1 : ∀ S : Set (FiniteAdelicGeneralLinear₂ K N ⧸ X.U), Measurable ({z : X.Z | z.2 ∈ S}.indicator (fun z => ENNReal.ofReal (wt X z.1))) :=
    fun S => (ENNReal.measurable_ofReal.comp ((wt_meas X).comp measurable_fst)).indicator
      (measurable_snd (MeasurableSpace.measurableSet_top : MeasurableSet S))
  calc ∫⁻ w in (Ray X C' A' ∩ DeterminantSlab₃ X) ×ˢ Ray X C A, ∑' l, ‖term X φ η' η s l w‖ₑ ∂(X.μ.prod X.μ)
      ≤ ∫⁻ w in (Ray X C' A' ∩ DeterminantSlab₃ X) ×ˢ Ray X C A, ENNReal.ofReal (max c 0) *
          ({z : X.Z | z.2 ∈ (QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A' : Set (FiniteAdelicGeneralLinear₂ K N))}.indicator
            (fun z => ENNReal.ofReal (wt X z.1)) w.1 *
          {z : X.Z | z.2 ∈ (QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A : Set (FiniteAdelicGeneralLinear₂ K N))}.indicator
            (fun z => ENNReal.ofReal (wt X z.1)) w.2) ∂(X.μ.prod X.μ) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hE).2 (Eventually.of_forall fun w hw => ?_))
        rw [Set.indicator_of_mem (show w.1 ∈ {z : X.Z | z.2 ∈ (QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A' : Set (FiniteAdelicGeneralLinear₂ K N))}
            from hw.1.1.2.2),
          Set.indicator_of_mem (show w.2 ∈ {z : X.Z | z.2 ∈ (QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A : Set (FiniteAdelicGeneralLinear₂ K N))}
            from hw.2.2.2),
          ← ENNReal.ofReal_mul (wt_nonneg X _), ← ENNReal.ofReal_mul (le_max_right c 0)]
        refine (hc w hw).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right (le_max_left c 0) (mul_nonneg (wt_nonneg X _) (wt_nonneg X _))
    _ ≤ ∫⁻ w, ENNReal.ofReal (max c 0) *
          ({z : X.Z | z.2 ∈ (QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A' : Set (FiniteAdelicGeneralLinear₂ K N))}.indicator
            (fun z => ENNReal.ofReal (wt X z.1)) w.1 *
          {z : X.Z | z.2 ∈ (QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A : Set (FiniteAdelicGeneralLinear₂ K N))}.indicator
            (fun z => ENNReal.ofReal (wt X z.1)) w.2) ∂(X.μ.prod X.μ) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (max c 0) *
          ((∫⁻ z, {z : X.Z | z.2 ∈ (QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A' : Set (FiniteAdelicGeneralLinear₂ K N))}.indicator
            (fun z => ENNReal.ofReal (wt X z.1)) z ∂X.μ) *
          ∫⁻ z, {z : X.Z | z.2 ∈ (QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' (A : Set (FiniteAdelicGeneralLinear₂ K N))}.indicator
            (fun z => ENNReal.ofReal (wt X z.1)) z ∂X.μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod_mul (hm1 _).aemeasurable (hm1 _).aemeasurable]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (side_fin X _ hS'f) (side_fin X _ hSf))

end ArtinGaloisProofs.ThetaIntegralUnfolding
