import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.Involution
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.ProductKernels
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.Smoothing
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Pointwise
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula.HilbertSchmidtConvolution
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N WhittakerL2Bounds TwistedTraceFormula.ProductIntegratedOperator TwistedTraceFormula.S
section gen
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
theorem bessel (s : Finset ℕ) (e : ℕ → V) (he : ∀ j ∈ s, ∀ k ∈ s, ⟪e j, e k⟫_ℂ = if j = k then 1 else 0) (x : V) :
    ∑ j ∈ s, ‖⟪e j, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have ho : Orthonormal ℂ (fun j : s => e j) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [he _ i.2 _ j.2]
    by_cases h : i = j
    · rw [if_pos h, if_pos (congrArg Subtype.val h)]
    · rw [if_neg h, if_neg fun e => h (Subtype.ext e)]
  have := ho.sum_inner_products_le (s := Finset.univ) (x := x)
  rwa [Finset.sum_coe_sort s (fun j => ‖⟪e j, x⟫_ℂ‖ ^ 2)] at this
theorem hs_mono {A : V →L[ℂ] V} {b b' : ℝ} (h : HilbertSchmidtNormSqLe A b) (hb : b ≤ b') : HilbertSchmidtNormSqLe A b' :=
  fun s e he => (h s e he).trans hb
theorem hs_adj [CompleteSpace V] (A : V →L[ℂ] V) (b : ℝ) (h : HilbertSchmidtNormSqLe (ContinuousLinearMap.adjoint A) b) : HilbertSchmidtNormSqLe A b := by
  intro s e he
  classical
  let W : Submodule ℂ V := Submodule.span ℂ ((fun j => A (e j)) '' (s : Set ℕ))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image _)
  let bW := stdOrthonormalBasis ℂ W
  let f : ℕ → V := fun n => if h : n < Module.finrank ℂ W then (bW ⟨n, h⟩ : W) else 0
  have fv : ∀ i : Fin (Module.finrank ℂ W), f i = (bW i : W) := fun i => by simp [f]
  have hf : ∀ j ∈ Finset.range (Module.finrank ℂ W), ∀ k ∈ Finset.range (Module.finrank ℂ W),
      ⟪f j, f k⟫_ℂ = if j = k then 1 else 0 := by
    intro j hj k hk
    have e1 := fv ⟨j, Finset.mem_range.1 hj⟩
    have e2 := fv ⟨k, Finset.mem_range.1 hk⟩
    simp only at e1 e2
    rw [e1, e2, ← Submodule.coe_inner, orthonormal_iff_ite.1 bW.orthonormal]
    simp [Fin.ext_iff]
  refine le_trans ?_ (h _ f hf)
  have e1 : ∀ j ∈ s, ‖A (e j)‖ ^ 2 =
      ∑ k ∈ Finset.range (Module.finrank ℂ W), ‖⟪e j, ContinuousLinearMap.adjoint A (f k)⟫_ℂ‖ ^ 2 := by
    intro j hj
    have m : A (e j) ∈ W := Submodule.subset_span ⟨j, hj, rfl⟩
    have := bW.sum_sq_norm_inner_right (⟨A (e j), m⟩ : W)
    rw [Finset.sum_range]
    simp only [fv, ContinuousLinearMap.adjoint_inner_right]
    rw [show ‖A (e j)‖ = ‖(⟨A (e j), m⟩ : W)‖ from rfl, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_inner, norm_inner_symm]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => bessel s e he _
end gen
section blocks
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {P : Type} [Fintype P] [DecidableEq P]
theorem adj_blocks (T : PiLp 2 (fun _ : P => E) →L[ℂ] PiLp 2 (fun _ : P => E)) (Y : P → P → E →L[ℂ] E)
    (hT : ∀ c p, T c p = ∑ q, Y p q (c q)) (c : PiLp 2 (fun _ : P => E)) (p : P) :
    ContinuousLinearMap.adjoint T c p = ∑ q, ContinuousLinearMap.adjoint (Y q p) (c q) := by
  refine ext_inner_right ℂ fun v => ?_
  let iv : PiLp 2 (fun _ : P => E) := WithLp.toLp 2 (Pi.single p v)
  have iq : ∀ q, iv q = (Pi.single p v : P → E) q := fun q => rfl
  have h1 : ⟪ContinuousLinearMap.adjoint T c, iv⟫_ℂ = ⟪ContinuousLinearMap.adjoint T c p, v⟫_ℂ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single p]
    · simp [iq]
    · intro b _ hb
      simp [iq, Pi.single_eq_of_ne hb]
    · simp
  rw [← h1, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hT, Finset.sum_eq_single p]
  · simp [iq]
  · intro b _ hb
    simp [iq, Pi.single_eq_of_ne hb]
  · simp
theorem componentwise_piLp_apply (M : E →L[ℂ] E) (c : PiLp 2 (fun _ : P => E)) (p : P) : cwL P M c p = M (c p) := rfl
theorem adjoint_componentwise_of_selfAdjoint {M : E →L[ℂ] E} (h : ContinuousLinearMap.adjoint M = M) :
    ContinuousLinearMap.adjoint (cwL P M) = cwL P M := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [componentwise_piLp_apply, componentwise_piLp_apply]
  conv_rhs => rw [← h]
  rw [ContinuousLinearMap.adjoint_inner_right]
end blocks
end TwistedTraceFormula.HilbertSchmidtConvolution
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Pointwise
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula.HilbertSchmidtConvolution
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N WhittakerL2Bounds TwistedTraceFormula.ProductIntegratedOperator TwistedTraceFormula.S
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {hD : IsFundamentalDomain Γ D μ}
theorem in_self (w : ℂ) : inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; simp
theorem norm_M {F : H → ℝ} (F0 : ∀ x, 0 ≤ F x) {M} (hM : IsMultiplicationOperator hD (fun x => Real.sqrt (F x)) M)
    (u : (LC (∅ : Set (Subgroup H)) hD).E) {h : H → ℂ} (hu : (u.1 : H → ℂ) =ᵐ[μ.restrict D] h) :
    ‖M u‖ ^ 2 = ∫ x in D, F x * ‖h x‖ ^ 2 ∂μ := by
  have e1 : inner ℂ (M u).1 (M u).1 = ((∫ x in D, F x * ‖h x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, show ((∫ x in D, F x * ‖h x‖ ^ 2 ∂μ : ℝ) : ℂ) = ∫ x in D, ((F x * ‖h x‖ ^ 2 : ℝ) : ℂ) ∂μ from
      integral_ofReal.symm]
    refine integral_congr_ae ?_
    filter_upwards [hM u, hu] with z h1 h2
    rw [h1, h2, in_self, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (F0 z)]
  rw [show ‖M u‖ = ‖(M u).1‖ from rfl, @norm_sq_eq_re_inner ℂ, e1]
  simp
section main
variable (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {P : Type} [Fintype P] [DecidableEq P]
  {f : P → P → H → ℂ} (cf : ∀ p q, Continuous (f p q)) (sf : ∀ p q, HasCompactSupport (f p q))
  {U : Set H} (hU : IsCompact U) (hSU : ∀ p q, tsupport (f p q) * (tsupport (f p q))⁻¹ ⊆ U)
  {F : H → ℝ} (F0 : ∀ x, 0 ≤ F x) (Fm : Measurable F) (hI : Integrable (fun x => F x * ConjugateCount Γ U x) (μ.restrict D))
  {M} (hM : IsMultiplicationOperator hD (fun x => Real.sqrt (F x)) M)
def RowRepresenters (hD : IsFundamentalDomain Γ D μ) (p : P) (x : H) : PiLp 2 (fun _ : P => (LC (∅ : Set (Subgroup H)) hD).E) :=
  WithLp.toLp 2 fun q => rv hD (cf p q) (sf p q) x
include hΓ hU hSU in
theorem Rw_sq (p : P) (x : H) : ‖RowRepresenters cf sf hD p x‖ ^ 2 ≤ (∑ q, (eLpNorm (f p q) 2 μ).toReal ^ 2) * ConjugateCount Γ U x := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  exact Finset.sum_le_sum fun q _ => norm_rv_sq_le_conjugateCount hD hΓ (cf p q) (sf p q) hU (hSU p q) x
include hΓ in
theorem Rw_cont (p : P) (c : PiLp 2 (fun _ : P => (LC (∅ : Set (Subgroup H)) hD).E)) :
    Continuous fun x => ⟪RowRepresenters cf sf hD p x, c⟫_ℂ := by
  simp only [PiLp.inner_apply]
  exact continuous_finset_sum _ fun q _ => continuous_inner_rv hD hΓ (cf p q) (sf p q) (c q)
include hΓ in
theorem row_ae (p : P) (c : PiLp 2 (fun _ : P => (LC (∅ : Set (Subgroup H)) hD).E)) :
    ((∑ q, Op (LC (∅ : Set (Subgroup H)) hD) μ (f p q) (c q) : (LC (∅ : Set (Subgroup H)) hD).E).1 : H → ℂ)
      =ᵐ[μ.restrict D] fun x => ⟪RowRepresenters cf sf hD p x, c⟫_ℂ := by
  choose m hm using fun q => ev_op hD hΓ (cf p q) (sf p q) (c q)
  have e : ∑ q, Op (LC (∅ : Set (Subgroup H)) hD) μ (f p q) (c q) = jH (hs hD) (∑ q, ⟨_, m q⟩) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => (hm q).symm
  rw [e]
  refine (jH_ae_eq_restrict _ _).trans (.of_forall fun x => ?_)
  simp only [PiLp.inner_apply, RowRepresenters, Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun q _ => (inner_rv_eq_ev hD _ _ _ _).symm
include hΓ cf sf hU hSU F0 Fm hI hM in
theorem hs_left (T : PiLp 2 (fun _ : P => (LC (∅ : Set (Subgroup H)) hD).E) →L[ℂ] PiLp 2 (fun _ : P => (LC (∅ : Set (Subgroup H)) hD).E))
    (hT : ∀ c p, T c p = ∑ q, Op (LC (∅ : Set (Subgroup H)) hD) μ (f p q) (c q)) :
    HilbertSchmidtNormSqLe ((cwL P M).comp T) ((∑ p, ∑ q, (eLpNorm (f p q) 2 μ).toReal ^ 2) * ∫ x in D, F x * ConjugateCount Γ U x ∂μ) := by
  intro s e he
  set Cp : P → ℝ := fun p => ∑ q, (eLpNorm (f p q) 2 μ).toReal ^ 2 with hCp
  have Cp0 : ∀ p, 0 ≤ Cp p := fun p => Finset.sum_nonneg fun q _ => by positivity
  have hn : ∀ j ∈ s, ‖e j‖ ^ 2 = 1 := fun j hj => by
    have := he j hj j hj
    rw [if_pos rfl] at this
    rw [@norm_sq_eq_re_inner ℂ, this]
    simp
  let h : P → ℕ → H → ℂ := fun p j x => ⟪RowRepresenters cf sf hD p x, e j⟫_ℂ
  have hc : ∀ p j, Continuous (h p j) := fun p j => Rw_cont hΓ cf sf p (e j)
  have hb : ∀ p, ∀ j ∈ s, ∀ x, ‖h p j x‖ ^ 2 ≤ Cp p * ConjugateCount Γ U x := fun p j hj x => by
    have h1 : ‖h p j x‖ ^ 2 ≤ (‖RowRepresenters cf sf hD p x‖ * ‖e j‖) ^ 2 := by
      gcongr
      exact norm_inner_le_norm _ _
    rw [mul_pow, hn j hj, mul_one] at h1
    exact h1.trans (Rw_sq hΓ cf sf hU hSU p x)
  have e1 : ∀ j, ‖((cwL P M).comp T) (e j)‖ ^ 2 = ∑ p, ∫ x in D, F x * ‖h p j x‖ ^ 2 ∂μ := fun j => by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ContinuousLinearMap.comp_apply, componentwise_piLp_apply, hT]
    exact norm_M F0 hM _ (row_ae hΓ cf sf p (e j))
  have hi : ∀ p, ∀ j ∈ s, Integrable (fun x => F x * ‖h p j x‖ ^ 2) (μ.restrict D) := fun p j hj => by
    refine (hI.const_mul (Cp p)).mono' (Fm.mul ((hc p j).norm.pow 2).measurable).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (F0 x) (by positivity))]
    calc F x * ‖h p j x‖ ^ 2 ≤ F x * (Cp p * ConjugateCount Γ U x) := mul_le_mul_of_nonneg_left (hb p j hj x) (F0 x)
      _ = _ := by ring
  calc ∑ j ∈ s, ‖((cwL P M).comp T) (e j)‖ ^ 2 = ∑ p, ∑ j ∈ s, ∫ x in D, F x * ‖h p j x‖ ^ 2 ∂μ := by
        rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm]
    _ = ∑ p, ∫ x in D, ∑ j ∈ s, F x * ‖h p j x‖ ^ 2 ∂μ :=
        Finset.sum_congr rfl fun p _ => (integral_finset_sum s fun j hj => hi p j hj).symm
    _ ≤ ∑ p, ∫ x in D, Cp p * (F x * ConjugateCount Γ U x) ∂μ := Finset.sum_le_sum fun p _ => by
        refine integral_mono (integrable_finset_sum s fun j hj => hi p j hj) (hI.const_mul (Cp p)) fun x => ?_
        simp only
        rw [← Finset.mul_sum]
        have b1 : ∑ j ∈ s, ‖h p j x‖ ^ 2 ≤ ‖RowRepresenters cf sf hD p x‖ ^ 2 := by
          have := bessel s e he (RowRepresenters cf sf hD p x)
          simpa only [h, norm_inner_symm] using this
        calc F x * ∑ j ∈ s, ‖h p j x‖ ^ 2 ≤ F x * (Cp p * ConjugateCount Γ U x) :=
              mul_le_mul_of_nonneg_left (b1.trans (Rw_sq hΓ cf sf hU hSU p x)) (F0 x)
          _ = _ := by ring
    _ = _ := by
        simp only [integral_const_mul]
        rw [Finset.sum_mul]
end main
theorem adj_cont {a : H → ℂ} (ca : Continuous a) : Continuous (adj a) :=
  Complex.continuous_conj.comp (ca.comp continuous_inv)
theorem adj_supp {a : H → ℂ} (sa : HasCompactSupport a) : HasCompactSupport (adj a) :=
  (sa.comp_homeomorph (Homeomorph.inv H)).comp_left (g := starRingEnd ℂ) (map_zero _)
variable (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {P : Type} [Fintype P] [DecidableEq P]
  {f : P → P → H → ℂ} (cf : ∀ p q, Continuous (f p q)) (sf : ∀ p q, HasCompactSupport (f p q))
  {U : Set H} (hU : IsCompact U) (hSU : ∀ p q, tsupport (adj (f p q)) * (tsupport (adj (f p q)))⁻¹ ⊆ U)
  {F : H → ℝ} (F0 : ∀ x, 0 ≤ F x) (Fm : Measurable F) (hI : Integrable (fun x => F x * ConjugateCount Γ U x) (μ.restrict D))
  {M} (hM : IsMultiplicationOperator hD (fun x => Real.sqrt (F x)) M)
include hΓ cf sf hU hSU F0 Fm hI hM in
theorem hs_right (T : PiLp 2 (fun _ : P => (LC (∅ : Set (Subgroup H)) hD).E) →L[ℂ] PiLp 2 (fun _ : P => (LC (∅ : Set (Subgroup H)) hD).E))
    (hT : ∀ c p, T c p = ∑ q, Op (LC (∅ : Set (Subgroup H)) hD) μ (f p q) (c q)) :
    HilbertSchmidtNormSqLe (T.comp (cwL P M)) ((∑ p, ∑ q, (eLpNorm (adj (f q p)) 2 μ).toReal ^ 2) * ∫ x in D, F x * ConjugateCount Γ U x ∂μ) := by
  refine hs_adj _ _ ?_
  have hM' : ContinuousLinearMap.adjoint M = M := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact star_M hM
  rw [ContinuousLinearMap.adjoint_comp, adjoint_componentwise_of_selfAdjoint hM']
  refine hs_left hΓ (f := fun p q => adj (f q p)) (fun p q => adj_cont (cf q p)) (fun p q => adj_supp (sf q p)) hU
    (fun p q => hSU q p) F0 Fm hI hM _ fun c p => ?_
  rw [adj_blocks T _ hT]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Op_adj _ ((cf q p).integrable_of_hasCompactSupport (sf q p)), ContinuousLinearMap.star_eq_adjoint]
end TwistedTraceFormula.HilbertSchmidtConvolution
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.HilbertSchmidtConvolution
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel SimpleTraceFormula.TensorTestFunction TwistedTraceFormula.ProductIntegratedOperator
section sc
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ]
attribute [local instance] locallyCompactGroup_pi unimodularHaar_pi₂
theorem prod_cont {I : Type} [Fintype I] {g : I → G → ℂ} (cg : ∀ i, Continuous (g i)) :
    Continuous fun x : I → G => ∏ i, g i (x i) :=
  continuous_finsetProd _ fun i _ => (cg i).comp (continuous_apply i)
theorem prod_cs {I : Type} [Fintype I] {g : I → G → ℂ} (sg : ∀ i, HasCompactSupport (g i)) :
    HasCompactSupport fun x : I → G => ∏ i, g i (x i) := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun i => sg i) fun x hx => ?_
  obtain ⟨i, hi⟩ : ∃ i, x i ∉ tsupport (g i) := by
    by_contra h
    push Not at h
    exact hx fun i _ => h i
  exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)
theorem op_sc {I : Type} [Fintype I] [DecidableEq I] (l : List I) (hl : l.Nodup) (hm : ∀ i, i ∈ l)
    [m : MeasurableSpace (I → G)] [bm : BorelSpace (I → G)] (ν : Measure (I → G)) [IsTwoSidedHaarMeasure ν] (π : UnitaryContinuousRep (I → G)) :
    ∃ s : NNReal, ∀ g : I → G → ℂ, (∀ i, Continuous (g i)) → (∀ i, HasCompactSupport (g i)) →
      (l.map fun i => Op (π.comp (MonoidHom.mulSingle (fun _ => G) i) (cS i)) μ (g i)).prod =
        Op π ν (fun x => ((s : ℝ) : ℂ) * ∏ i, g i (x i)) := by
  obtain rfl : m = MeasurableSpace.pi := bm.measurable_eq.trans (Pi.borelSpace (X := fun _ : I => G)).measurable_eq.symm
  have e0 := Measure.isMulLeftInvariant_eq_smul (Measure.pi fun _ : I => μ) ν
  refine ⟨Measure.haarScalarFactor (Measure.pi fun _ : I => μ) ν, fun g cg sg => ?_⟩
  set s := Measure.haarScalarFactor (Measure.pi fun _ : I => μ) ν
  have ig : ∀ i, Integrable (g i) μ := fun i => (cg i).integrable_of_hasCompactSupport (sg i)
  rw [← op_list μ l hl hm (Measure.pi fun _ : I => μ) (fun s hs => Measure.pi_pi _ _) π g ig]
  have c1 := prod_cont cg
  have c2 := prod_cs sg
  have i1 : Integrable (fun x : I → G => ∏ i, g i (x i)) (Measure.pi fun _ : I => μ) :=
    c1.integrable_of_hasCompactSupport c2
  have i2 : Integrable (fun x : I → G => ∏ i, g i (x i)) ν := c1.integrable_of_hasCompactSupport c2
  ext v
  rw [Op_eq π i1, Op_eq π (i2.const_mul _), e0, integral_smul_nnreal_measure]
  simp only [mul_smul]
  rw [integral_smul]
  rfl
end sc
end TwistedTraceFormula.HilbertSchmidtConvolution
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel SimpleTraceFormula.TensorTestFunction TwistedTraceFormula.ProductIntegratedOperator TwistedTraceFormula.HilbertSchmidtConvolution
namespace HilbertSchmidtConvolution
theorem lgC (N : ℕ) : SimpleTraceFormula.LG (GC N) :=
  { toIsTopologicalGroup := inferInstance, toLocallyCompactSpace := inferInstance, toT2Space := inferInstance,
    toSecondCountableTopology := LocalHarmonicAnalysis.NumberFieldFlath.val_emb.secondCountableTopology, toBorelSpace := ⟨rfl⟩ }
attribute [local instance] lgC
theorem uhC {N : ℕ} (μ : Measure (GC N)) [μ.IsHaarMeasure] : SimpleTraceFormula.IsTwoSidedHaarMeasure μ :=
  have := BumpSmoothing.gc_right μ
  { toIsHaarMeasure := inferInstance, toIsMulRightInvariant := inferInstance, toIsInvInvariant := SymplecticTransfer.haar_inv_of_right μ }
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
theorem hj1 (d : LatticeDatumChoices E n) : Continuous d.g.j1 :=
  d.g.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
abbrev P1 (d : LatticeDatumChoices E n) : UnitaryContinuousRep (A0 E n).ArchimedeanGLProduct := (L2A d).comp d.g.j1 (hj1 d)
def PlaceConvolutionOperator (d : LatticeDatumChoices E n) (μ : Measure (GC (n + 1))) (i : (A0 E n).I) (g : GC (n + 1) → ℂ) : (L2A d).E →L[ℂ] (L2A d).E :=
  Op ((P1 d).comp (MonoidHom.mulSingle (fun _ => GC (n + 1)) i) (cS i)) μ g
theorem ent (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (μ : Measure (GC (n + 1)))
    (i : (A0 E n).I) (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hi : ∀ a b, Integrable (fun x => B x a b) μ)
    (c : GlobalCochainSpace d δ) (p : IxC E n δ) :
    placeKernelOperator d μ i B c p = ∑ t, PlaceConvolutionOperator d μ i (fun x => B x (p i) t) (c (Function.update p i t)) := by
  show ∫ x, ∑ q : CochainIndex (n + 1) (δ i), B x (p i) q • (L2A d).ρ (jP d i x) (c (Function.update p i q)) ∂μ = _
  rw [integral_finsetSum (f := fun (q : CochainIndex (n + 1) (δ i)) x => B x (p i) q • (L2A d).ρ (jP d i x) (c (Function.update p i q))) _
    fun q _ => ((P1 d).comp (MonoidHom.mulSingle (fun _ => GC (n + 1)) i) (cS i)).op_int (hi _ _) _]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (TwistedTraceFormula.ProductIntegratedOperator.Op_comp (P1 d) (MonoidHom.mulSingle (fun _ => GC (n + 1)) i) (cS i) (hi _ _) _).symm
def ArchimedeanConvolution (d : LatticeDatumChoices E n) [SimpleTraceFormula.LG (A0 E n).ArchimedeanGLProduct] (h : (A0 E n).ArchimedeanGLProduct → ℂ) : (L2A d).E →L[ℂ] (L2A d).E := Op (P1 d) d.μG h
def FiniteConvolution (d : LatticeDatumChoices E n) (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) : (L2A d).E →L[ℂ] (L2A d).E := Op (L2f d) d.μf φ
abbrev sortedPlaces (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) : List (A0 E n).I := Finset.univ.sort (· ≤ ·)
theorem mem_sortedPlaces (i) : i ∈ sortedPlaces E n := (Finset.mem_sort _).2 (Finset.mem_univ _)
theorem nodup_sortedPlaces : (sortedPlaces E n).Nodup := Finset.sort_nodup _ _
variable (d : LatticeDatumChoices E n) (μ : Measure (GC (n + 1))) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)]
    [∀ i, DecidableEq (δ i)]
theorem fold_eq (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hi : ∀ i a b, Integrable (fun x => B i x a b) μ)
    (y : GlobalCochainSpace d δ) (p : IxC E n δ) :
    ((sortedPlaces E n).foldr (fun i y => placeKernelOperator d μ i (B i) y) y) p =
      ∑ q : IxC E n δ, ((sortedPlaces E n).map fun i => PlaceConvolutionOperator d μ i fun x => B i x (p i) (q i)).prod (y q) := by
  have := fold_ent (I := (A0 E n).I) (D := fun i => CochainIndex (n + 1) (δ i)) (V := (L2A d).E) (X := GlobalCochainSpace d δ)
    (fun i y => placeKernelOperator d μ i (B i) y) (fun c p => c p)
    (fun i a b => PlaceConvolutionOperator d μ i fun x => B i x a b)
    (fun i c p => ent d μ i (B i) (hi i) c p) y (sortedPlaces E n) nodup_sortedPlaces p
  refine this.trans (Finset.sum_congr rfl fun q _ => ?_)
  exact if_pos fun j hj => absurd (mem_sortedPlaces j) hj
theorem list_eq [SimpleTraceFormula.LG (A0 E n).ArchimedeanGLProduct] (hμ : μ.IsHaarMeasure) : ∃ s : NNReal, ∀ g : (A0 E n).I → GC (n + 1) → ℂ, (∀ i, Continuous (g i)) →
    (∀ i, HasCompactSupport (g i)) → ((sortedPlaces E n).map fun i => PlaceConvolutionOperator d μ i (g i)).prod =
      ArchimedeanConvolution d (fun x => ((s : ℝ) : ℂ) * ∏ i, g i (x i)) := by
  have := uhC μ
  have := d.hG
  exact op_sc μ (sortedPlaces E n) nodup_sortedPlaces mem_sortedPlaces d.μG (P1 d)
theorem archimedeanConvolution_finiteConvolution [SimpleTraceFormula.LG (A0 E n).ArchimedeanGLProduct] [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] (h : (A0 E n).ArchimedeanGLProduct → ℂ) (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (ih : Integrable h d.μG) (iφ : Integrable φ d.μf)
    (v : (L2A d).E) : ArchimedeanConvolution d h (FiniteConvolution d φ v) = Op (L2A d) d.g.μ (tp d.g.e h φ) v := by
  have := d.hG
  have := d.hf
  rw [integratedOperator_tensorTestFunction d.g.e d.g.prod (L2A d) ih iφ]
  rfl
theorem opFin_apply (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (c : GlobalCochainSpace d δ) (q : IxC E n δ) :
    opFin d δ φ c q = FiniteConvolution d φ (c q) := rfl
theorem ent_q [SimpleTraceFormula.LG (A0 E n).ArchimedeanGLProduct] [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] (L : (L2A d).E →L[ℂ] (L2A d).E) (h : (A0 E n).ArchimedeanGLProduct → ℂ)
    (hL : L = ArchimedeanConvolution d h) (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (ih : Integrable h d.μG) (iφ : Integrable φ d.μf) (c : GlobalCochainSpace d δ) (q : IxC E n δ) :
    L (opFin d δ φ c q) = Op (L2A d) d.g.μ (tp d.g.e h φ) (c q) := by
  subst hL
  exact archimedeanConvolution_finiteConvolution d h φ ih iφ (c q)
set_option maxHeartbeats 1600000 in
theorem blocks (hμ : μ.IsHaarMeasure) (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i))
    (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (hk : ∀ i, Ker (w i) (B i)) (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) :
    ∃ f : IxC E n δ → IxC E n δ → d.g.H → ℂ, (∀ p q, Continuous (f p q)) ∧ (∀ p q, HasCompactSupport (f p q)) ∧
      ∀ A, opB d μ B φ A → ∀ c p, A c p = ∑ q, Op (L2A d) d.g.μ (f p q) (c q) := by
  have := uhC μ
  have := d.lgH
  have := d.lgF
  have := d.hG
  have := d.hf
  obtain ⟨s, hs⟩ := list_eq d μ hμ
  have cφ : Continuous φ := hφ.1.continuous
  have iφ : Integrable φ d.μf := cφ.integrable_of_hasCompactSupport hφ.2
  obtain ⟨h, hh⟩ : ∃ h : IxC E n δ → IxC E n δ → (A0 E n).ArchimedeanGLProduct → ℂ, ∀ p q, h p q = fun x => ((s : ℝ) : ℂ) * ∏ i, B i (x i) (p i) (q i) :=
    ⟨_, fun _ _ => rfl⟩
  have cg : ∀ (p q : IxC E n δ) i, Continuous fun x => B i x (p i) (q i) := fun p q i => BumpSmoothing.ker_cont (hk i) _ _
  have sg : ∀ (p q : IxC E n δ) i, HasCompactSupport fun x => B i x (p i) (q i) := fun p q i =>
    (hk i).cs.comp_left (g := fun M : CochainMatrix (n + 1) (δ i) => M (p i) (q i)) rfl
  have ch : ∀ p q, Continuous (h p q) := fun p q => by
    rw [hh]; exact continuous_const.mul (prod_cont (cg p q))
  have sh : ∀ p q, HasCompactSupport (h p q) := fun p q => by
    rw [hh]; exact (prod_cs (sg p q)).mul_left
  refine ⟨fun p q => tp d.g.e (h p q) φ, fun p q => continuous_tensorTestFunction _ (ch p q) cφ, fun p q => hasCompactSupport_tensorTestFunction _ (sh p q) hφ.2,
    fun A hA c p => ?_⟩
  rw [hA c]
  refine (fold_eq d μ B (fun i => BumpSmoothing.ker_int μ (hk i)) (opFin d δ φ c) p).trans (Finset.sum_congr rfl fun q _ => ?_)
  refine ent_q d _ (h p q) ?_ φ ((ch p q).integrable_of_hasCompactSupport (sh p q)) iφ c q
  rw [hh]
  exact hs (fun i x => B i x (p i) (q i)) (cg p q) (sg p q)
end HilbertSchmidtConvolution
end TwistedTraceFormula
end
end
