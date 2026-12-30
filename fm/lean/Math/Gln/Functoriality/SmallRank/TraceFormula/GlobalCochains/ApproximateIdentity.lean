import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralBoundHypotheses
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.GelfandWords
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
namespace ApproximateIdentityCommutant

variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
section ai
variable (μ : Measure (GC N)) [μ.IsHaarMeasure] (π : UnitaryContinuousRep (GC N))
theorem ai (v₁ v₂ : π.E) {ε : ℝ} (hε : 0 < ε) : ∃ f : GC N → ℂ, Integrable f μ ∧
    ‖SimpleTraceFormula.Op π μ f v₁ - v₁‖ ≤ ε ∧ ‖SimpleTraceFormula.Op π μ f v₂ - v₂‖ ≤ ε := by
  have hc : ∀ v : π.E, Continuous fun x : GC N => ‖π.ρ x v - v‖ := fun v =>
    ((π.cont v).sub continuous_const).norm
  have hW : IsOpen {x : GC N | ‖π.ρ x v₁ - v₁‖ < ε ∧ ‖π.ρ x v₂ - v₂‖ < ε} :=
    (isOpen_lt (hc v₁) continuous_const).inter (isOpen_lt (hc v₂) continuous_const)
  have h1 : (1 : GC N) ∈ {x : GC N | ‖π.ρ x v₁ - v₁‖ < ε ∧ ‖π.ρ x v₂ - v₂‖ < ε} := by
    simp [hε]
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds (hW.mem_nhds h1)
  have hUo : IsOpen (interior K) := isOpen_interior
  have hU1 : (1 : GC N) ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  have hpos : 0 < μ (interior K) := hUo.measure_pos μ ⟨1, hU1⟩
  have hfin : μ (interior K) < ⊤ := (measure_mono interior_subset).trans_lt hKc.measure_lt_top
  have hm : MeasurableSet (interior K) := hUo.measurableSet
  have hr : 0 < μ.real (interior K) := ENNReal.toReal_pos hpos.ne' hfin.ne
  set c : ℝ := (μ.real (interior K))⁻¹ with hcdef
  have hc0 : 0 ≤ c := (inv_pos.2 hr).le
  let g : GC N → ℝ := (interior K).indicator fun _ => c
  let f : GC N → ℂ := fun x => (g x : ℂ)
  have hgi : Integrable g μ := (integrable_indicator_iff hm).2 (integrableOn_const hfin.ne)
  have hfi : Integrable f μ := hgi.ofReal
  have hg1 : ∫ x, g x ∂μ = 1 := by
    rw [integral_indicator_const _ hm]
    simp [hcdef, hr.ne']
  have key : ∀ v : π.E, (∀ x ∈ interior K, ‖π.ρ x v - v‖ < ε) → ‖SimpleTraceFormula.Op π μ f v - v‖ ≤ ε := by
    intro v hv
    have e1 : SimpleTraceFormula.Op π μ f v - v = ∫ x, f x • (π.ρ x v - v) ∂μ := by
      have i1 := π.op_int hfi v
      have i2 : Integrable (fun x => f x • v) μ := hfi.smul_const v
      have e2 : ∫ x, f x • v ∂μ = v := by
        have e3 : ∫ x, f x ∂μ = 1 := by
          show ∫ x, ((g x : ℝ) : ℂ) ∂μ = 1
          rw [integral_complex_ofReal, hg1]; simp
        rw [integral_smul_const, e3, one_smul]
      simp only [smul_sub]
      rw [integral_sub i1 i2, e2, CochainOperators.op_ap π μ hfi]
    rw [e1]
    have hb : ∀ x, ‖f x • (π.ρ x v - v)‖ ≤ g x * ε := by
      intro x
      by_cases hx : x ∈ interior K
      · have : g x = c := by simp [g, hx]
        simp only [f, this, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_left (hv x hx).le hc0
      · have : g x = 0 := by simp [g, hx]
        simp [f, this]
    have := norm_integral_le_of_norm_le (hgi.mul_const ε) (.of_forall hb)
    rwa [integral_mul_const, hg1, one_mul] at this
  exact ⟨f, hfi, key v₁ fun x hx => (hKW (interior_subset hx)).1, key v₂ fun x hx => (hKW (interior_subset hx)).2⟩
theorem eq_of_forall_integrated_operator_eq {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (S T : π.E →L[ℂ] Y) (v w : π.E)
    (h : ∀ f, Integrable f μ → S (SimpleTraceFormula.Op π μ f v) = T (SimpleTraceFormula.Op π μ f w)) : S v = T w := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have hC : 0 < ‖S‖ + ‖T‖ + 1 := by positivity
  obtain ⟨f, hf, h1, h2⟩ := ai μ π v w (div_pos hε hC)
  have e : S v - T w = S (v - SimpleTraceFormula.Op π μ f v) + T (SimpleTraceFormula.Op π μ f w - w) := by
    rw [map_sub, map_sub, h f hf]; abel
  have b1 : ‖S (v - SimpleTraceFormula.Op π μ f v)‖ ≤ ‖S‖ * (ε / (‖S‖ + ‖T‖ + 1)) :=
    (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) (norm_nonneg _))
  have b2 : ‖T (SimpleTraceFormula.Op π μ f w - w)‖ ≤ ‖T‖ * (ε / (‖S‖ + ‖T‖ + 1)) :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have b3 : (‖S‖ + ‖T‖) * (ε / (‖S‖ + ‖T‖ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hC]
    nlinarith [norm_nonneg S, norm_nonneg T]
  rw [e, zero_add]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add b1 b2
    _ ≤ ε := by rw [← add_mul]; exact b3
end ai
section cw
variable (μ : Measure (GC N)) [μ.IsHaarMeasure] (π : UnitaryContinuousRep (GC N))
def eK (a a' : CochainIndex N δ) (f : GC N → ℂ) : GC N → CochainMatrix N δ :=
  fun x => Matrix.of fun P Q => if P = a ∧ Q = a' then f x else 0
def sg (a : CochainIndex N δ) : π.E →L[ℂ] CH π δ :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : CochainIndex N δ => π.E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : CochainIndex N δ => π.E) a)
theorem single_cochain_apply (a : CochainIndex N δ) (v : π.E) (p : CochainIndex N δ) : sg π a v p = if p = a then v else 0 := by
  by_cases e : p = a
  · subst e; simp [sg]
  · simp [sg, e]
theorem integrable_elementaryKernel {f : GC N → ℂ} (hf : Integrable f μ) (a a' : CochainIndex N δ) (P Q) :
    Integrable (fun x => eK a a' f x P Q) μ := by
  by_cases e : P = a ∧ Q = a'
  · simpa [eK, e] using hf
  · simp [eK, e]
theorem kernelOperator_elementaryKernel {f : GC N → ℂ} (hf : Integrable f μ) (a a' : CochainIndex N δ) (c : CH π δ) :
    opF μ π (eK a a' f) c = sg π a (SimpleTraceFormula.Op π μ f (c a')) := by
  ext1 p
  rw [single_cochain_apply]
  show ∫ x, ∑ q, eK a a' f x p q • π.ρ x (c q) ∂μ = _
  by_cases e : p = a
  · subst e
    simp [eK, CochainOperators.op_ap π μ hf]
  · simp [eK, e]
variable {μ π}
theorem exists_intertwiner_of_commute_kernels [Nonempty (CochainIndex N δ)] (Z : CH π δ →L[ℂ] CH π δ)
    (hZ : ∀ B : GC N → CochainMatrix N δ, (∀ P Q, Integrable (fun x => B x P Q) μ) → ∀ c, Z (opF μ π B c) = opF μ π B (Z c)) :
    ∃ A : π.E →L[ℂ] π.E, (∀ g v, A (π.ρ g v) = π.ρ g (A v)) ∧ ∀ c, Z c = cwL (CochainIndex N δ) A c := by
  let a0 : CochainIndex N δ := Classical.arbitrary _
  let pr : CH π δ →L[ℂ] π.E := (ContinuousLinearMap.proj a0).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : CochainIndex N δ => π.E)).toContinuousLinearMap
  have hpr : ∀ c, pr c = c a0 := fun c => rfl
  let A : π.E →L[ℂ] π.E := pr.comp (Z.comp (sg π a0))
  have hA : ∀ v, A v = Z (sg π a0 v) a0 := fun v => rfl
  have h1 : ∀ (a a' : CochainIndex N δ) (f : GC N → ℂ), Integrable f μ → ∀ v,
      Z (sg π a (SimpleTraceFormula.Op π μ f v)) = sg π a (SimpleTraceFormula.Op π μ f (Z (sg π a' v) a')) := by
    intro a a' f hf v
    have e := hZ (eK a a' f) (integrable_elementaryKernel μ hf a a') (sg π a' v)
    rw [kernelOperator_elementaryKernel μ π hf, kernelOperator_elementaryKernel μ π hf, single_cochain_apply, if_pos rfl] at e
    exact e
  have h2 : ∀ a v, Z (sg π a v) = sg π a (A v) := fun a v =>
    eq_of_forall_integrated_operator_eq μ π (Z.comp (sg π a)) (sg π a) v (A v) fun f hf => h1 a a0 f hf v
  have h3 : ∀ f, Integrable f μ → ∀ v, A (SimpleTraceFormula.Op π μ f v) = SimpleTraceFormula.Op π μ f (A v) := by
    intro f hf v
    rw [hA, h1 a0 a0 f hf v, single_cochain_apply, if_pos rfl]
    rfl
  refine ⟨A, fun g v => ?_, fun c => ?_⟩
  · let Ug : π.E →L[ℂ] π.E := (π.ρ g).toLinearIsometry.toContinuousLinearMap
    have : (A.comp Ug) v = Ug (A v) := by
      refine eq_of_forall_integrated_operator_eq μ π (A.comp Ug) Ug v (A v) fun f hf => ?_
      show A (π.ρ g (SimpleTraceFormula.Op π μ f v)) = π.ρ g (SimpleTraceFormula.Op π μ f (A v))
      rw [CochainOperators.op_lt π μ hf, CochainOperators.op_lt π μ hf, h3 _ (hf.comp_mul_left g⁻¹)]
    exact this
  · have hc : c = ∑ a, sg π a (c a) := by
      ext1 p
      simp [single_cochain_apply]
    have : Z c = ∑ a, sg π a (A (c a)) := by
      conv_lhs => rw [hc]
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => h2 a _
    rw [this]
    ext1 p
    simp [single_cochain_apply, RC.coordinatewise_apply]
theorem componentwise_intertwiner_comm_kernelOperator (B : GC N → CochainMatrix N δ) (hB : ∀ P Q, Integrable (fun x => B x P Q) μ) {A : π.E →L[ℂ] π.E}
    (hA : ∀ g v, A (π.ρ g v) = π.ρ g (A v)) (c : CH π δ) :
    cwL (CochainIndex N δ) A (opF μ π B c) = opF μ π B (cwL (CochainIndex N δ) A c) := by
  ext1 p
  show A (∫ x, ∑ q, B x p q • π.ρ x (c q) ∂μ) = ∫ x, ∑ q, B x p q • π.ρ x (A (c q)) ∂μ
  have hi : Integrable (fun x => ∑ q, B x p q • π.ρ x (c q)) μ :=
    integrable_finsetSum _ fun q _ => π.op_int (hB p q) (c q)
  rw [← A.integral_comp_comm hi]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [map_sum, hA]
end cw
end ApproximateIdentityCommutant
end S
end TwistedTraceFormula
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
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
namespace ApproximateIdentityCommutant

section gen
variable {N : ℕ} {δ₀ : Type} [Fintype δ₀] [DecidableEq δ₀] {μ₀ : Measure (GC N)} {X : Type} [NormedAddCommGroup X]
  [InnerProductSpace ℂ X] [CompleteSpace X] {opX : (GC N → CochainMatrix N δ₀) → X → X}
theorem gen_Y (hμ : μ₀.IsHaarMeasure) {π : UnitaryContinuousRep (GC N)} (e : X ≃ₗᵢ[ℂ] CH π δ₀) {Y : X →L[ℂ] X} {A : π.E →L[ℂ] π.E}
    (hA : ∀ g v, A (π.ρ g v) = π.ρ g (A v)) (hY : ∀ c, e (Y c) = cwL (CochainIndex N δ₀) A (e c))
    (B : GC N → CochainMatrix N δ₀) (hB : ∀ P Q, Integrable (fun x => B x P Q) μ₀) (h1 : ∀ c, e (opX B c) = opF μ₀ π B (e c)) (c : X) :
    Y (opX B c) = opX B (Y c) := by
  have := hμ
  apply e.injective
  rw [hY, h1, h1, hY, componentwise_intertwiner_comm_kernelOperator B hB hA]
theorem gen_comm (hμ : μ₀.IsHaarMeasure) {π : UnitaryContinuousRep (GC N)} (e : X ≃ₗᵢ[ℂ] CH π δ₀) {w₀ : (SymmetricComplexGL N).CoefficientSystem δ₀}
    {R' : CH π δ₀ →L[ℂ] CH π δ₀} (hR' : IsCentralResolvent w₀ μ₀ π R') {R Y : X →L[ℂ] X} (hRe : ∀ c, R c = e.symm (R' (e c)))
    (h1 : ∀ (B : GC N → CochainMatrix N δ₀), (∀ P Q, Integrable (fun x => B x P Q) μ₀) → ∀ c, e (opX B c) = opF μ₀ π B (e c))
    (hYB : ∀ (B : GC N → CochainMatrix N δ₀), (∀ P Q, Integrable (fun x => B x P Q) μ₀) → ∀ c, Y (opX B c) = opX B (Y c))
    (c : X) : R (Y c) = Y (R c) := by
  have := hμ
  rcases isEmpty_or_nonempty (CochainIndex N δ₀) with hE | hE
  · have hs : Subsingleton (CH π δ₀) := ⟨fun a b => by ext1 p; exact (hE.false p).elim⟩
    exact e.injective (Subsingleton.elim _ _)
  let Z : CH π δ₀ →L[ℂ] CH π δ₀ := cjE e.symm Y
  have hZa : ∀ y, Z y = e (Y (e.symm y)) := fun y => rfl
  have hZ : ∀ B : GC N → CochainMatrix N δ₀, (∀ P Q, Integrable (fun x => B x P Q) μ₀) → ∀ y,
      Z (opF μ₀ π B y) = opF μ₀ π B (Z y) := by
    intro B hB y
    have e1 : e.symm (opF μ₀ π B y) = opX B (e.symm y) := by
      apply e.injective
      rw [h1 B hB]
      simp
    rw [hZa, hZa, e1, hYB B hB, h1 B hB]
  obtain ⟨A', hA', hZA⟩ := exists_intertwiner_of_commute_kernels (μ := μ₀) Z hZ
  have hc := DFunLike.congr_fun (resComm N δ₀ w₀ μ₀ hμ π R' hR' A' hA') (e c)
  simp only [ContinuousLinearMap.comp_apply] at hc
  have f2 : ∀ x, e (Y x) = cwL (CochainIndex N δ₀) A' (e x) := fun x => by
    rw [← hZA, hZa]; simp
  apply e.injective
  rw [hRe, f2]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  rw [f2, hRe]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact hc
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem gen_sa {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (e : X ≃ₗᵢ[ℂ] Y)
    {R' : Y →L[ℂ] Y} (hs : IsSelfAdjoint R') {R : X →L[ℂ] X} (hRe : ∀ c, R c = e.symm (R' (e c))) : IsSelfAdjoint R := by
  have : R = cjE e R' := by ext1 c; exact hRe c
  rw [this]
  exact hs.map (cjE e)
end gen
section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {d : LatticeDatumChoices E n} {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {μ : Measure (GC (n + 1))}
theorem resolvent_commute_intertwinerLift (hμ : μ.IsHaarMeasure) {i : (A0 E n).I} {R : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hR : IsGlobalResolventAtPlace d w μ i R)
    {Y : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hY : CwG d δ i Y) (c : GlobalCochainSpace d δ) : R (Y c) = Y (R c) := by
  obtain ⟨π, e, R', h1, h2, hR', hRe⟩ := hR
  obtain ⟨A, hA, hYA⟩ := hY
  exact gen_comm (opX := placeKernelOperator d μ i) hμ e hR' hRe h1
    (fun B hB c => gen_Y (μ₀ := μ) (opX := placeKernelOperator d μ i) hμ (eP d δ i) hA hYA B hB (fun c => c1 d δ i μ B hB c) c) c
theorem resolvent_kInvariantAtPlace {i : (A0 E n).I} {R : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hR : IsGlobalResolventAtPlace d w μ i R) {c : GlobalCochainSpace d δ}
    (h : IsKInvariantAtPlace d w i c) : IsKInvariantAtPlace d w i (R c) := by
  obtain ⟨π, e, R', h1, h2, hR', hRe⟩ := hR
  refine (h2 _).2 ?_
  rw [hRe]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact hR'.inv _ ((h2 c).1 h)
theorem resolvent_isSelfAdjoint {i : (A0 E n).I} {R : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hR : IsGlobalResolventAtPlace d w μ i R) : IsSelfAdjoint R := by
  obtain ⟨π, e, R', h1, h2, hR', hRe⟩ := hR
  exact gen_sa e hR'.sa hRe
theorem intertwinerLift_of_resolvent_of_ne (hμ : μ.IsHaarMeasure) {i j : (A0 E n).I} (hij : j ≠ i) {R : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ}
    (hR : IsGlobalResolventAtPlace d w μ j R) : CwG d δ i R := by
  rcases isEmpty_or_nonempty (CochainIndex (n + 1) (δ i)) with h | h
  · exact ⟨0, fun g v => by simp, fun c => by ext1 a; exact (h.false a).elim⟩
  · refine PI.isCoordinatewiseIntertwiner_of_comm _ (fun a a' c => resolvent_commute_intertwinerLift hμ hR (CwG_Bop_of_comm d hij.symm ?_) c) (fun g c => resolvent_commute_intertwinerLift hμ hR (CwG_Bop_of_comm d hij.symm ?_) c)
    · intro P Q g v
      by_cases e : P = a ∧ Q = a'
      · simp [PI.PlaceMatrixUnit, e]
      · simp [PI.PlaceMatrixUnit, e]
    · intro P Q g' v
      by_cases e : P = Q
      · simp only [PI.DiagonalGroupAction, e, if_true]
        exact CochainOperators.rho_comm (L2A d) (jP_comm_of_ne d hij.symm g g') v
      · simp [PI.DiagonalGroupAction, e]
theorem resolvent_comm_of_ne (hμ : μ.IsHaarMeasure) {i j : (A0 E n).I} {R R₂ : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hR : IsGlobalResolventAtPlace d w μ i R)
    (hR₂ : IsGlobalResolventAtPlace d w μ j R₂) (hne : j ≠ i) (c : GlobalCochainSpace d δ) : R (R₂ c) = R₂ (R c) :=
  resolvent_commute_intertwinerLift hμ hR (intertwinerLift_of_resolvent_of_ne hμ hne hR₂) c
end
end ApproximateIdentityCommutant
end S
end TwistedTraceFormula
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
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
namespace ApproximateIdentityCommutant

section gen
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (𝒞 : Submodule ℂ H)
  [𝒞.HasOrthogonalProjection]
theorem starProjection_eq_self_of_mem {c : H} (hc : c ∈ 𝒞) : 𝒞.starProjection c = c := Submodule.starProjection_eq_self_iff.2 hc
theorem proj_mem₂ (x : H) : 𝒞.starProjection x ∈ 𝒞 := Submodule.starProjection_apply_mem _ _
theorem starProjection_comm_of_invariant {S : H →L[ℂ] H} (h1 : ∀ c ∈ 𝒞, S c ∈ 𝒞) (h2 : ∀ c ∈ 𝒞, star S c ∈ 𝒞) (x : H) :
    𝒞.starProjection (S x) = S (𝒞.starProjection x) := by
  have hy : x - 𝒞.starProjection x ∈ 𝒞ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hS : S (x - 𝒞.starProjection x) ∈ 𝒞ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun c hc => ?_
    have := (Submodule.mem_orthogonal _ _).1 hy _ (h2 c hc)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at this
    exact this
  have e0 : 𝒞.starProjection (S (x - 𝒞.starProjection x)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 hS
  rw [map_sub, map_sub, starProjection_eq_self_of_mem 𝒞 (h1 _ (proj_mem₂ 𝒞 x))] at e0
  exact sub_eq_zero.1 e0
end gen
def PseudoJointSpectrum : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ι : Type) [Fintype ι] (𝒞 : Submodule ℂ H) (K : ι → H →L[ℂ] H), IsClosed (𝒞 : Set H) →
  (∀ i j, ∀ c ∈ 𝒞, K i (K j c) = K j (K i c) ∧ K i (star (K j) c) = star (K j) (K i c)) →
  (∀ i, ∀ c ∈ 𝒞, K i c ∈ 𝒞) → (∀ i, ∀ c ∈ 𝒞, star (K i) c ∈ 𝒞) →
  ∀ u ∈ 𝒞, ‖u‖ = 1 → ∀ x : ι → ℂ, ∃ y : ι → ℂ,
    (∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ i, ‖K i v - y i • v‖ < ε) ∧ ∀ i, ‖y i - x i‖ ≤ ∑ j, ‖K j u - x j • u‖
theorem pseudoJointSpectrum_of_pseudoEigenvector (hP : JointSpectrumPseudoEigenvector) : PseudoJointSpectrum := by
  intro H _ _ _ ι _ 𝒞 K hcl hcn h1 h2 u hu hn x
  have : CompleteSpace 𝒞 := hcl.completeSpace_coe
  let P : H →L[ℂ] H := 𝒞.starProjection
  have hPa : ∀ z, P z = 𝒞.starProjection z := fun _ => rfl
  have hPs : star P = P := (isSelfAdjoint_starProjection 𝒞).star_eq
  let K' : ι → H →L[ℂ] H := fun i => K i * P
  have hK : ∀ i, ∀ c ∈ 𝒞, K' i c = K i c := fun i c hc => by
    show K i (P c) = _
    rw [hPa, starProjection_eq_self_of_mem 𝒞 hc]
  have hS : ∀ i z, star (K' i) z = star (K i) (P z) := fun i z => by
    show (star (K i * P)) z = _
    rw [star_mul, hPs]
    show P (star (K i) z) = _
    rw [hPa, starProjection_comm_of_invariant 𝒞 (h2 i) (by simpa using h1 i)]
  have hP' : ∀ z, P z ∈ 𝒞 := fun z => proj_mem₂ 𝒞 z
  have hcn' : ∀ i j, K' i * K' j = K' j * K' i ∧ K' i * star (K' j) = star (K' j) * K' i := by
    intro i j
    constructor
    · ext z
      show K' i (K' j z) = K' j (K' i z)
      have a1 : K' j z = K j (P z) := rfl
      have a2 : K' i z = K i (P z) := rfl
      rw [a1, a2, hK i _ (h1 j _ (hP' z)), hK j _ (h1 i _ (hP' z))]
      exact (hcn i j _ (hP' z)).1
    · ext z
      show K' i (star (K' j) z) = star (K' j) (K' i z)
      have a2 : K' i z = K i (P z) := rfl
      rw [hS, hK i _ (h2 j _ (hP' z)), a2, hS, hPa (K i (P z)), starProjection_eq_self_of_mem 𝒞 (h1 i _ (hP' z))]
      exact (hcn i j _ (hP' z)).2
  have hi1 : ∀ i, ∀ c ∈ 𝒞, K' i c ∈ 𝒞 := fun i c hc => by rw [hK i c hc]; exact h1 i c hc
  have hi2 : ∀ i, ∀ c ∈ 𝒞, star (K' i) c ∈ 𝒞 := fun i c hc => by rw [hS]; exact h2 i _ (hP' c)
  obtain ⟨y, hy, hd⟩ := hP H ι 𝒞 K' hcl hcn' hi1 hi2 u hu hn x
  refine ⟨y, fun ε hε => ?_, fun i => ?_⟩
  · obtain ⟨v, hv, hv1, hlt⟩ := hy ε hε
    refine ⟨v, hv, hv1, ?_⟩
    simpa only [hK _ v hv] using hlt
  · simpa only [hK _ u hu] using hd i
def InvSubC : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ (R : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
    (∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i)) →
  ∃ 𝒞 : Submodule ℂ (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
    (∀ u, u ∈ 𝒞 ↔ u ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∧ u ∈ LevelInvariantGlobalCochains d _ J ∧ u ∈ (cuspidalCochains d _)ᗮ) ∧
    IsClosed (𝒞 : Set (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))) ∧
    (∀ i j, ∀ c ∈ 𝒞, Fam d l J V R i (Fam d l J V R j c) = Fam d l J V R j (Fam d l J V R i c) ∧
      Fam d l J V R i (star (Fam d l J V R j) c) = star (Fam d l J V R j) (Fam d l J V R i c)) ∧
    (∀ i, ∀ c ∈ 𝒞, Fam d l J V R i c ∈ 𝒞) ∧ (∀ i, ∀ c ∈ 𝒞, star (Fam d l J V R i) c ∈ 𝒞)
section fam
variable {H I P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {C : Set H}
  {R : I → H →L[ℂ] H} {T : P → H →L[ℂ] H}
theorem fam_gen (hsa : ∀ i, IsSelfAdjoint (R i)) (hRR : ∀ i j c, R i (R j c) = R j (R i c))
    (hRT : ∀ i p c, R i (T p c) = T p (R i c) ∧ R i (star (T p) c) = star (T p) (R i c))
    (hTT : ∀ p q, ∀ c ∈ C, T p (T q c) = T q (T p c) ∧ T p (star (T q) c) = star (T q) (T p c)) :
    ∀ i j, ∀ c ∈ C, Sum.elim R T i (Sum.elim R T j c) = Sum.elim R T j (Sum.elim R T i c) ∧
      Sum.elim R T i (star (Sum.elim R T j) c) = star (Sum.elim R T j) (Sum.elim R T i c) := by
  rintro (i | p) (j | q) c hc
  · simp only [Sum.elim_inl, (hsa j).star_eq]
    exact ⟨hRR i j c, hRR i j c⟩
  · exact hRT i q c
  · simp only [Sum.elim_inl, Sum.elim_inr, (hsa j).star_eq]
    exact ⟨(hRT j p c).1.symm, (hRT j p c).1.symm⟩
  · exact hTT p q c hc
end fam
theorem invSubC (hHN : HeckeN) : InvSubC := by
  intro E _ _ n d l μ hμ hU J hJ V hV hVJ R hR
  have hsa : ∀ i, IsSelfAdjoint (R i) := fun i => resolvent_isSelfAdjoint (hR i)
  have hRR : ∀ i j c, R i (R j c) = R j (R i c) := by
    intro i j c
    by_cases e : j = i
    · subst e; rfl
    · exact resolvent_comm_of_ne hμ (hR i) (hR j) e c
  have hRT : ∀ i p c, R i (Th d l J V p c) = Th d l J V p (R i c) ∧
      R i (star (Th d l J V p) c) = star (Th d l J V p) (R i c) := fun i p c =>
    ⟨resolvent_commute_intertwinerLift hμ (hR i) (Y := Th d l J V p) (cwG_opFin d _ i) c, resolvent_commute_intertwinerLift hμ (hR i) (Y := star (Th d l J V p)) (cwG_star_opFin d _ i) c⟩
  have hcc : ∀ i, ∀ x ∈ NoncuspidalInvariantCochains d l J, R i x ∈ NoncuspidalInvariantCochains d l J := fun i x hx =>
    cc_pres d (fun Y hY c => resolvent_commute_intertwinerLift hμ (hR i) hY c) (fun c hc => resolvent_kInvariantAtPlace (hR i) hc) hx
  have hN := hHN E n d l hU J hJ V hV hVJ
  refine ⟨NoncuspidalCochainSubmodule d l J, fun u => ?_, isClosed_noncuspidalCochainSubmodule d l J, ?_, ?_, ?_⟩
  · exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  · exact fam_gen (C := NoncuspidalInvariantCochains d l J) hsa hRR hRT fun p q c hc => (hN p q c hc).2.2
  · rintro (i | p) c hc
    · exact hcc i c hc
    · exact (hN p p c hc).1
  · rintro (i | p) c hc
    · show star (R i) c ∈ NoncuspidalCochainSubmodule d l J
      rw [(hsa i).star_eq]
      exact hcc i c hc
    · exact (hN p p c hc).2.1
end ApproximateIdentityCommutant
end S
end TwistedTraceFormula
end
end
section
noncomputable section
namespace TwistedTraceFormula
namespace S
theorem invSubC (hHN : HeckeN) : ApproximateIdentityCommutant.InvSubC := ApproximateIdentityCommutant.invSubC hHN
theorem commutant_pseudoJointSpectrum_of_pseudoEigenvector (hP : JointSpectrumPseudoEigenvector) : ApproximateIdentityCommutant.PseudoJointSpectrum := ApproximateIdentityCommutant.pseudoJointSpectrum_of_pseudoEigenvector hP
end S
end TwistedTraceFormula
end
end
