import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
open NumberField MeasureTheory Matrix Filter Topology Set
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G)
namespace ConvolutionOperatorBounds
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {η : Fa K n}
theorem mu_haar : (muG K n).IsHaarMeasure := by unfold muG; infer_instance
set_option synthInstance.maxHeartbeats 400000 in
theorem sc_G : SecondCountableTopology (G K n) := inferInstance
theorem firstCountableTopology_adelicGL₃ : FirstCountableTopology (G K n) := by
  have := sc_G (K := K) (n := n)
  exact TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
set_option synthInstance.maxHeartbeats 400000 in
theorem sfinite_adelicGL_measure : SFinite (muG K n) := by
  have := mu_haar (K := K) (n := n)
  have := sc_G (K := K) (n := n)
  infer_instance
set_option synthInstance.maxHeartbeats 400000 in
theorem innerRegular_adelicGL_measure : (muG K n).InnerRegular := by
  have := mu_haar (K := K) (n := n)
  have := sc_G (K := K) (n := n)
  have : LocallyCompactSpace (G K n) := inferInstance
  have : SigmaCompactSpace (G K n) := inferInstance
  have : SigmaFinite (muG K n) := Measure.IsHaarMeasure.sigmaFinite _
  have : (muG K n).Regular := by unfold muG; infer_instance
  infer_instance
theorem inv_cs (hs : HasCompactSupport η) : HasCompactSupport (fun z : G K n => η z⁻¹) :=
  hs.comp_homeomorph (Homeomorph.inv _)
theorem int_inv (hc : Continuous η) (hs : HasCompactSupport η) : Integrable (fun z : G K n => η z⁻¹) (muG K n) := by
  have := mu_haar (K := K) (n := n)
  exact (hc.comp continuous_inv).integrable_of_hasCompactSupport (inv_cs hs)
def opKer (hc : Continuous η) (hs : HasCompactSupport η) : Oper (G K n) where
  Z := G K n
  ν := muG K n
  sf := sfinite_adelicGL_measure
  a := fun z => η z⁻¹
  ma := (hc.comp continuous_inv).measurable
  int := int_inv hc hs
  j := id
  mj := measurable_id
  C := (tsupport η)⁻¹
  cpt := hs.inv
  supp := fun z hz => by
    have : z⁻¹ ∈ tsupport η := subset_tsupport η (Function.mem_support.2 hz)
    simpa using this
theorem act_eq (hc : Continuous η) (hs : HasCompactSupport η) (φ : Fa K n) (g : G K n) :
    (opKer hc hs).act φ g = ∫ z, η z⁻¹ * φ (g * z) ∂muG K n := rfl
theorem act_kernelOperator_eq_convolution (hc : Continuous η) (hs : HasCompactSupport η) (φ : Fa K n) : (opKer hc hs).act φ = cvK η φ := by
  funext g
  have := mu_haar (K := K) (n := n)
  rw [act_eq, cvK, ← integral_mul_left_eq_self (fun y => η (y⁻¹ * g) * φ y) g]
  simp [mul_assoc]
theorem off_zero {V : Set (G K n)} (h1 : (1 : G K n) ∈ V) {y' z : G K n} (hy : y' ∈ V)
    (hz : z ∉ V * (tsupport η)⁻¹) : η (z⁻¹ * y') = 0 ∧ η z⁻¹ = 0 := by
  constructor
  · by_contra h
    refine hz ⟨y', hy, (z⁻¹ * y')⁻¹, Set.inv_mem_inv.2 (subset_tsupport η (Function.mem_support.2 h)), ?_⟩
    simp
  · by_contra h
    refine hz ⟨1, h1, z, ?_, one_mul z⟩
    exact Set.mem_inv.2 (subset_tsupport η (Function.mem_support.2 h))
theorem int_tr (hc : Continuous η) (hs : HasCompactSupport η) (y' : G K n) :
    Integrable (fun z : G K n => η (z⁻¹ * y')) (muG K n) := by
  have := mu_haar (K := K) (n := n)
  have := (int_inv hc hs).comp_mul_left y'⁻¹
  simpa using this
theorem int_d (hc : Continuous η) (hs : HasCompactSupport η) (y' : G K n) :
    Integrable (fun z : G K n => ‖η (z⁻¹ * y') - η z⁻¹‖) (muG K n) :=
  ((int_tr hc hs y').sub (int_inv hc hs)).norm
theorem d_tend (hc : Continuous η) (hs : HasCompactSupport η) :
    Tendsto (fun y' : G K n => ∫ z, ‖η (z⁻¹ * y') - η z⁻¹‖ ∂muG K n) (𝓝 1) (𝓝 0) := by
  have := mu_haar (K := K) (n := n)
  have := firstCountableTopology_adelicGL₃ (K := K) (n := n)
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds (1 : G K n)
  have h1 : (1 : G K n) ∈ V := mem_of_mem_nhds hV
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  have Dc : IsCompact (V * (tsupport η)⁻¹) := hVc.mul hs.inv
  have key : ContinuousAt (fun y' : G K n => ∫ z, ‖η (z⁻¹ * y') - η z⁻¹‖ ∂muG K n) 1 := by
    refine continuousAt_of_dominated (bound := (V * (tsupport η)⁻¹).indicator fun _ => 2 * M) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun y' => (int_d hc hs y').1
    · filter_upwards [hV] with y' hy'
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ V * (tsupport η)⁻¹
      · rw [indicator_of_mem hz, norm_norm]
        refine (norm_sub_le _ _).trans ?_
        linarith [hM (z⁻¹ * y'), hM z⁻¹]
      · obtain ⟨a, b⟩ := off_zero h1 hy' hz
        rw [indicator_of_notMem hz, a, b]; simp
    · exact (integrable_indicator_iff Dc.measurableSet).2 (integrableOn_const Dc.measure_lt_top.ne)
    · refine Eventually.of_forall fun z => ?_
      have : Continuous fun y' : G K n => ‖η (z⁻¹ * y') - η z⁻¹‖ :=
        ((hc.comp (continuous_const.mul continuous_id)).sub continuous_const).norm
      exact this.continuousAt
  convert key.tendsto using 2
  simp
theorem smoothing_opKer (hc : Continuous η) (hs : HasCompactSupport η)
    (hI : ∀ (φ : Fa K n) g, IsBorelLocallyBounded φ → Integrable (fun z => η z⁻¹ * φ (g * z)) (muG K n)) : (opKer hc hs).IsSmoothingOrderZero := by
  have := mu_haar (K := K) (n := n)
  obtain ⟨V₀, hVc, hV₀⟩ := exists_compact_mem_nhds (1 : G K n)
  have h1 : (1 : G K n) ∈ V₀ := mem_of_mem_nhds hV₀
  refine ⟨V₀ * (tsupport η)⁻¹ ∪ {1}, (hVc.mul hs.inv).union isCompact_singleton, fun ε hε => ?_⟩
  refine ⟨_, inter_mem hV₀ ((d_tend hc hs).eventually (gt_mem_nhds hε)), fun φ hφ y y' hy' b hb => ?_⟩
  have b0 : 0 ≤ b := by
    have := hb 1 (Or.inr rfl)
    exact (norm_nonneg _).trans this
  have e1 : (opKer hc hs).act φ (y * y') = ∫ z, η (z⁻¹ * y') * φ (y * z) ∂muG K n := by
    rw [act_eq, ← integral_mul_left_eq_self (fun z => η (z⁻¹ * y') * φ (y * z)) y']
    simp [mul_assoc]
  have i1 : Integrable (fun z => η (z⁻¹ * y') * φ (y * z)) (muG K n) := by
    have := (hI φ (y * y') hφ).comp_mul_left y'⁻¹
    simpa [mul_assoc] using this
  rw [e1, act_eq, ← integral_sub i1 (hI φ y hφ)]
  refine (norm_integral_le_of_norm_le (g := fun z => ‖η (z⁻¹ * y') - η z⁻¹‖ * b) ((int_d hc hs y').mul_const b)
    (Eventually.of_forall fun z => ?_)).trans ?_
  · by_cases hz : z ∈ V₀ * (tsupport η)⁻¹
    · rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hb z (Or.inl hz)) (norm_nonneg _)
    · obtain ⟨a, c⟩ := off_zero h1 hy'.1 hz
      simp [a, c]
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (le_of_lt hy'.2) b0
theorem right_inv (hK : IsCompact (StandardMaximalCompactAdelic K n : Set (G K n))) {κ : G K n} (hκ : κ ∈ StandardMaximalCompactAdelic K n) :
    (muG K n).map (· * κ) = muG K n := by
  have := mu_haar (K := K) (n := n)
  have := sc_G (K := K) (n := n)
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds (1 : G K n)
  have Wc : IsCompact (V * (StandardMaximalCompactAdelic K n : Set (G K n))) := hVc.mul hK
  have Wm := Wc.measurableSet
  have pre : (· * κ) ⁻¹' (V * (StandardMaximalCompactAdelic K n : Set (G K n))) = V * (StandardMaximalCompactAdelic K n : Set (G K n)) := by
    ext x
    constructor
    · rintro ⟨v, hv, k, hk, e⟩
      refine ⟨v, hv, k * κ⁻¹, mul_mem hk (inv_mem hκ), ?_⟩
      have e' : v * k = x * κ := e
      show v * (k * κ⁻¹) = x
      rw [← mul_assoc, e']
      simp
    · rintro ⟨v, hv, k, hk, rfl⟩
      exact ⟨v, hv, k * κ, mul_mem hk hκ, by simp [mul_assoc]⟩
  have sub : V ⊆ V * (StandardMaximalCompactAdelic K n : Set (G K n)) := fun v hv => ⟨v, hv, 1, one_mem _, mul_one v⟩
  have pos : muG K n (V * (StandardMaximalCompactAdelic K n : Set (G K n))) ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds (muG K n) (mem_of_superset hV sub)).ne'
  have fin := (Wc.measure_lt_top (μ := muG K n)).ne
  have := innerRegular_adelicGL_measure (K := K) (n := n)
  have e := Measure.map_right_mul_eq_modularCharacterFun_smul (muG K n) κ
  have e2 := congrArg (fun m : Measure (G K n) => m (V * (StandardMaximalCompactAdelic K n : Set (G K n)))) e
  simp only [Measure.smul_apply] at e2
  rw [Measure.map_apply (measurable_mul_const κ) Wm, pre] at e2
  have c1 : Measure.modularCharacterFun κ = 1 := by
    have e3 : (Measure.modularCharacterFun κ : ENNReal) * muG K n (V * (StandardMaximalCompactAdelic K n : Set (G K n))) =
        1 * muG K n (V * (StandardMaximalCompactAdelic K n : Set (G K n))) := by
      rw [one_mul]; exact e2.symm
    have := (ENNReal.mul_left_inj pos fin).1 e3
    exact_mod_cast this
  rw [e, c1, one_smul]
theorem int_right (hK : IsCompact (StandardMaximalCompactAdelic K n : Set (G K n))) {κ : G K n} (hκ : κ ∈ StandardMaximalCompactAdelic K n) (f : G K n → ℂ) :
    ∫ y, f (y * κ) ∂muG K n = ∫ y, f y ∂muG K n := by
  have := (MeasurableEquiv.mulRight κ).measurableEmbedding.integral_map (μ := muG K n) f
  have e : Measure.map (MeasurableEquiv.mulRight κ) (muG K n) = muG K n := right_inv hK hκ
  rw [e] at this
  exact this.symm
theorem integral_mul_mem_submodule {X Y : Type} [MeasurableSpace Y] (μ : Measure Y) (T : Submodule ℂ (X → ℂ)) (hT : FiniteDimensional ℂ T)
    (w : Y → ℂ) (Φ : Y → X → ℂ) (hΦ : ∀ y, Φ y ∈ T) (hi : ∀ x, Integrable (fun y => w y * Φ y x) μ) :
    (fun x => ∫ y, w y * Φ y x ∂μ) ∈ T := by
  have e : Submodule.span ℂ (Set.range fun F : T => F.1) = T := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun F hF => Submodule.subset_span ⟨⟨F, hF⟩, rfl⟩
    rintro _ ⟨F, rfl⟩
    exact F.2
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun F : T => F.1)) := by rw [e]; infer_instance
  obtain ⟨m, t, c, h⟩ := SymplecticTransfer.E4.exists_lagrange_dual_expansion (fun F : T => F.1)
  have h' : ∀ y x, w y * Φ y x = ∑ j, ((c j).sum fun x' a => a * (w y * Φ y x')) * (t j).1 x := by
    intro y x
    have h1 := congrFun (h (Φ y) (by rw [e]; exact hΦ y)) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    conv_lhs => rw [h1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    congr 1
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ => by ring
  have hb : ∀ j, Integrable (fun y => (c j).sum fun x' a => a * (w y * Φ y x')) μ := fun j => by
    simp only [Finsupp.sum]
    exact integrable_finsetSum _ fun x' _ => (hi x').const_mul _
  have e2 : (fun x => ∫ y, w y * Φ y x ∂μ) =
      ∑ j, (∫ y, (c j).sum (fun x' a => a * (w y * Φ y x')) ∂μ) • (t j).1 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have e3 : (fun y => w y * Φ y x) = fun y => ∑ j, ((c j).sum fun x' a => a * (w y * Φ y x')) * (t j).1 x :=
      funext fun y => h' y x
    rw [e3, integral_finsetSum _ fun j _ => (hb j).mul_const _]
    exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _
  rw [e2]
  exact Submodule.sum_mem _ fun j _ => T.smul_mem _ (t j).2
theorem tr_cs (hs : HasCompactSupport η) (a : G K n) : HasCompactSupport (fun y : G K n => η (y⁻¹ * a)) := by
  have := (inv_cs hs).comp_homeomorph (Homeomorph.mulLeft a⁻¹)
  convert this using 1
  funext y
  simp
theorem convolution_preserves_kTypes (hc : Continuous η) (hs : HasCompactSupport η) (hK : IsCompact (StandardMaximalCompactAdelic K n : Set (G K n))) (hcent : IsConjInvariant₂ η)
    (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) (hT : FiniteDimensional ℂ T) : PreservesKTypes T (opKer hc hs) := by
  intro φ hφ hTφ a
  have := mu_haar (K := K) (n := n)
  have e : (fun κ : StandardMaximalCompactAdelic K n => (opKer hc hs).act φ (a * κ.1)) = fun κ => ∫ y, η (y⁻¹ * a) * φ (y * κ.1) ∂muG K n := by
    funext κ
    rw [act_kernelOperator_eq_convolution, cvK, ← int_right hK κ.2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show η ((y * κ.1)⁻¹ * (a * κ.1)) * φ (y * κ.1) = η (y⁻¹ * a) * φ (y * κ.1)
    have h1 := hcent κ.1⁻¹ (inv_mem κ.2) (y⁻¹ * a)
    rw [inv_inv] at h1
    rw [← h1]
    congr 2
    simp [mul_assoc]
  rw [e]
  refine integral_mul_mem_submodule (muG K n) T hT (fun y => η (y⁻¹ * a)) (fun y κ => φ (y * κ.1)) (fun y => hTφ y) fun κ => ?_
  have c1 : Continuous fun y : G K n => η (y⁻¹ * a) * φ (y * κ.1) :=
    (hc.comp (continuous_inv.mul continuous_const)).mul (hφ.comp (continuous_id.mul continuous_const))
  exact c1.integrable_of_hasCompactSupport (tr_cs hs a).mul_right
theorem linv (φ : Fa K n) (h : IsLeftRationalInvariant φ) : IsLeftRationalInvariant (cvK η φ) := by
  intro γ g
  have := mu_haar (K := K) (n := n)
  rw [cvK, cvK, ← integral_mul_left_eq_self (fun y => η (y⁻¹ * (rationalToAdelicGL₄ K _ γ * g)) * φ y) (rationalToAdelicGL₄ K _ γ)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show η ((rationalToAdelicGL₄ K _ γ * y)⁻¹ * (rationalToAdelicGL₄ K _ γ * g)) * φ (rationalToAdelicGL₄ K _ γ * y) = _
  rw [h γ y]
  congr 2
  simp [mul_assoc]
theorem norm_convolution_le_height_pow (hc : Continuous η) (hs : HasCompactSupport η) (cH : Continuous (Hgt : G K n → ℝ))
    (H1 : ∀ g : G K n, 1 ≤ Hgt g) (Hm : ∀ a b : G K n, Hgt (a * b) ≤ Hgt a * Hgt b)
    (hb : ∃ b : ℝ, 0 ≤ b ∧ ∀ (φ : Fa K n) g s, (∀ x ∈ (opKer hc hs).C, ‖φ (g * x)‖ ≤ s) → 0 ≤ s → ‖(opKer hc hs).act φ g‖ ≤ b * s)
    (φ : Fa K n) (C : ℝ) (N : ℕ) (hφ : ∀ g, ‖φ g‖ ≤ C * Hgt g ^ N) : ∃ C' : ℝ, ∀ g, ‖cvK η φ g‖ ≤ C' * Hgt g ^ N := by
  obtain ⟨b, b0, hb⟩ := hb
  have Hp : ∀ g : G K n, 0 < Hgt g := fun g => lt_of_lt_of_le one_pos (H1 g)
  have C0 : 0 ≤ C := by
    by_contra hC
    have h1 := mul_neg_of_neg_of_pos (not_le.1 hC) (pow_pos (Hp 1) N)
    linarith [(norm_nonneg _).trans (hφ 1)]
  obtain ⟨M, hM⟩ := ((opKer hc hs).cpt).bddAbove_image cH.continuousOn
  have M1 : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right _ _)
  refine ⟨b * (C * max M 1 ^ N), fun g => ?_⟩
  rw [← act_kernelOperator_eq_convolution hc hs]
  have s0 : 0 ≤ C * max M 1 ^ N * Hgt g ^ N := mul_nonneg (mul_nonneg C0 (pow_nonneg M1 N)) (pow_nonneg (Hp g).le N)
  have h2 := hb φ g (C * max M 1 ^ N * Hgt g ^ N) (fun x hx => ?_) s0
  · exact h2.trans_eq (by ring)
  · refine (hφ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0
    rw [← mul_pow]
    refine pow_le_pow_left₀ (Hp _).le ?_ N
    refine (Hm g x).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)) (Hp g).le
end ConvolutionOperatorBounds
theorem convolution_isOperator : Kop := by
  intro hB hO hS K _ _ n η hη
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hK, -, cH, H1, Hm, -⟩ := hB K n
  obtain ⟨hLoc, -, hA, hb, -⟩ := hO K n
  have hc := ((hS K n).2.1 η hη.sm hη.lev).1
  have hs := hη.cs
  refine ⟨ConvolutionOperatorBounds.opKer hc hs, fun φ _ => ConvolutionOperatorBounds.act_kernelOperator_eq_convolution hc hs φ,
    ConvolutionOperatorBounds.smoothing_opKer hc hs fun φ g h => (hA (ConvolutionOperatorBounds.opKer hc hs) φ).2.2.2.2 g h,
    fun hC T hT => ConvolutionOperatorBounds.convolution_preserves_kTypes hc hs hK hC T hT, fun φ hφ => ⟨ConvolutionOperatorBounds.linv φ, fun C N h => ?_⟩⟩
  exact ConvolutionOperatorBounds.norm_convolution_le_height_pow hc hs cH (fun g => (H1 g).1) Hm
    (let ⟨b, b0, h'⟩ := hb (ConvolutionOperatorBounds.opKer hc hs); ⟨b, b0, fun φ g s => h' φ g s⟩) φ C N h
end IsobaricSumTheory
end
