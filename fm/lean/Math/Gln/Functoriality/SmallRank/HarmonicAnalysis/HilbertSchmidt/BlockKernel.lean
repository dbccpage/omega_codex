import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.Involution
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.WeightedKernels
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.HilbertSpace
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace WeightedCountingBound
open HilbertSchmidtConvolution S S.E4 S.E5 S.E6 S.PeriodicExtensionCongruence S.E8 S.RightTranslationOnDomain S.LevelIntegrals S.VectorValuedFunctions EisensteinContinuation.N SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel LocalHarmonicAnalysis WhittakerL2Bounds TwistedTraceFormula.ProductIntegratedOperator
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ)
  {ι : Type} [Fintype ι] {r : ℕ} (e : ι ≃ Fin r)
def fm (f : ι → ι → H → ℂ) (x : H) (k l : Fin r) : ℂ := f (e.symm k) (e.symm l) x
def MatrixUnitOperator₂ (k l : Fin r) : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
  (EuclideanSpace.proj l : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ).smulRight (EuclideanSpace.single k (1 : ℂ))
def KernelMatrixOperator (f : ι → ι → H → ℂ) (x : H) : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
  ∑ k, ∑ l, fm e f x k l • MatrixUnitOperator₂ k l
theorem Am_apply (f : ι → ι → H → ℂ) (x : H) (v : EuclideanSpace ℂ (Fin r)) (p : Fin r) :
    KernelMatrixOperator e f x v p = ∑ q, fm e f x p q * v q := by
  show (EuclideanSpace.proj p : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ) (KernelMatrixOperator e f x v) = _
  simp only [KernelMatrixOperator, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul, MatrixUnitOperator₂,
    ContinuousLinearMap.smulRight_apply]
  simp [EuclideanSpace.single_apply]
theorem sum_ae {s : Finset ι} (u : ι → HS hσ) :
    ((∑ q ∈ s, u q : HS hσ).1 : H → ℂ) =ᵐ[μ.restrict D] fun y => ∑ q ∈ s, ((u q).1 : H → ℂ) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have e1 : ((u a + ∑ q ∈ s, u q : HS hσ)).1 = (u a).1 + (∑ q ∈ s, u q : HS hσ).1 := rfl
    rw [e1]
    filter_upwards [Lp.coeFn_add (u a).1 (∑ q ∈ s, u q : HS hσ).1, ih] with y h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]
variable (hD : IsFundamentalDomain Γ D μ) [IsFiniteMeasure (μ.restrict D)]
include hD
theorem op_pt {a : H → ℂ} (ca : Continuous a) (sa : HasCompactSupport a) (v : HS hσ) :
    ((SimpleTraceFormula.Op (lTwoClosureRep hσ hD) μ a v : HS hσ).1 : H → ℂ) =ᵐ[μ.restrict D]
      fun y => ∫ x, a x * per Γ D (v.1 : H → ℂ) (y * x) ∂μ := by
  have ia := ca.integrable_of_hasCompactSupport sa (μ := μ)
  rw [CochainOperators.op_ap (lTwoClosureRep hσ hD) μ ia v]
  have hc : Continuous fun x => a x • (lTwoClosureRep hσ hD).ρ x v := ca.smul ((lTwoClosureRep hσ hD).cont v)
  exact int_pt hσ hD v measurable_id ia (hc.integrable_of_hasCompactSupport sa.smul_right)
theorem K0_ex (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (f : ι → ι → H → ℂ) (cf : ∀ p q, Continuous (f p q))
    (sf : ∀ p q, HasCompactSupport (f p q))
    (A : PiLp 2 (fun _ : ι => HS hσ) →L[ℂ] PiLp 2 (fun _ : ι => HS hσ))
    (hA : ∀ c p, A c p = ∑ q, SimpleTraceFormula.Op (lTwoClosureRep hσ hD) μ (f p q) (c q)) :
    ∃ K0 : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r, HasKer K0 (a0 Γ (fm e f)) ∧
      (∀ c, K0 (Phi hσ e c) = Phi hσ e (A c)) ∧
      ∀ u, (K0 u : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] TranslationIntegralOperator μ id (KernelMatrixOperator e f) (per Γ D u) := by
  set Sf : Set H := ⋃ z : ι × ι, tsupport (f z.1 z.2) with hSf
  have hS : IsCompact Sf := isCompact_iUnion fun z => (sf z.1 z.2)
  have hf0 : ∀ x, x ∉ Sf → fm e f x = 0 := fun x hx => by
    funext k l
    show f (e.symm k) (e.symm l) x = 0
    exact image_eq_zero_of_notMem_tsupport fun h => hx (Set.mem_iUnion.2 ⟨(e.symm k, e.symm l), h⟩)
  have hU : IsCompact (Sf * Sf⁻¹) := hS.mul hS.inv
  have cA : Continuous (KernelMatrixOperator e f) := continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun l _ =>
    (cf _ _).smul continuous_const
  have sA : HasCompactSupport (KernelMatrixOperator e f) := HasCompactSupport.intro hS fun x hx => by
    have h0 : ∀ k l, fm e f x k l = 0 := fun k l => congrFun (congrFun (hf0 x hx) k) l
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    rw [h0]
    exact zero_smul ℂ (MatrixUnitOperator₂ k l)
  have iA := cA.integrable_of_hasCompactSupport sA (μ := μ)
  have h : IntegralOperatorBounds μ id (KernelMatrixOperator e f) (fun x => ‖KernelMatrixOperator e f x‖ₑ) 1 (fun _ => (1 : ℝ)) :=
    ⟨measurable_id, cA.stronglyMeasurable, cA.measurable.enorm, fun _ => le_rfl, iA.2.ne, fun x _ y => by simp⟩
  have hw : ∀ y : H, (0 : ℝ) < (fun _ => (1 : ℝ)) y := fun _ => one_pos
  have hwm : Measurable fun _ : H => (1 : ℝ) := measurable_const
  have hwp : ∀ γ ∈ Γ, ∀ a, (fun _ : H => (1 : ℝ)) (γ * a) = (fun _ : H => (1 : ℝ)) a := fun _ _ _ => rfl
  obtain ⟨B, hB⟩ := exists_B hD h hw hwm hwp
  refine ⟨B, hasKer_of_ae_eq_TO hD hΓ hU le_rfl hf0 (Am_apply e f) h B hB, fun c => ?_, fun u => ?_⟩
  rotate_left
  · filter_upwards [hB u] with y hy
    rw [hy, one_smul]
    have : gu Γ D (fun _ => (1 : ℝ)) (u : H → EuclideanSpace ℂ (Fin r)) = per Γ D u := by
      funext a
      simp [gu]
    rw [this]
  set u := Phi hσ e c with hu
  set G := gu Γ D (fun _ => (1 : ℝ)) (u : H → EuclideanSpace ℂ (Fin r)) with hGd
  have hG : AEStronglyMeasurable G μ := aestronglyMeasurable_gu hD hw hwm hwp (Lp.aestronglyMeasurable u)
  have hp : ∀ γ ∈ Γ, ∀ a, G (γ * a) = G a := gu_mul_left_of_mem hD hw hwm hwp _
  have hfin : ∫⁻ y in D, ‖(fun _ : H => (1 : ℝ)) y • G y‖ₑ ^ 2 ∂μ ≠ ⊤ := by
    rw [lintegral_smul_gu_eq_eLpNorm_sq hD hw hwm hwp u]
    exact ENNReal.pow_ne_top (Lp.memLp u).eLpNorm_ne_top
  have hint := to_int hD h hw hwm hwp hG hp hfin
  have e1 : ∀ᵐ a ∂μ, ∀ l : Fin r, G a l = per Γ D (((c.ofLp (e.symm l)).1 : H → ℂ)) a := by
    filter_upwards [ae_per (F := EuclideanSpace ℂ (Fin r)) hD (Phi_ae hσ e c), ae_one hD] with a ⟨γ, hγ, hq, hf⟩ ⟨γ', hγ', hu'⟩ l
    have : γ = γ' := hu' γ hγ
    subst this
    rw [per_of hγ hu']
    have hq' : u ((γ : H) * a) = vf hσ e c ((γ : H) * a) := hq
    simp only [hGd, gu, inv_one, one_smul, hf, hq']
    rfl
  have e2 : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, ∀ l : Fin r, G (y * x) l = per Γ D (((c.ofLp (e.symm l)).1 : H → ℂ)) (y * x) :=
    Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_mul_measurable (l := μ) measurable_id).ae e1)
  have e3 : ∀ p q, ∀ᵐ y ∂μ.restrict D, ((SimpleTraceFormula.Op (lTwoClosureRep hσ hD) μ (f p q) (c q) : HS hσ).1 : H → ℂ) y =
      ∫ x, f p q x * per Γ D ((c q).1 : H → ℂ) (y * x) ∂μ := fun p q => op_pt hσ hD (cf p q) (sf p q) (c q)
  have e4 : ∀ p q, ∀ᵐ y ∂μ.restrict D, Integrable (fun x => f p q x * per Γ D ((c q).1 : H → ℂ) (y * x)) μ := fun p q =>
    (int_J hD (Lp.memLp (c q).1) measurable_id
      ((cf p q).integrable_of_hasCompactSupport (sf p q))).prod_right_ae
  have e5 : ∀ p, ∀ᵐ y ∂μ.restrict D, ((A c p : HS hσ).1 : H → ℂ) y =
      ∑ q, ((SimpleTraceFormula.Op (lTwoClosureRep hσ hD) μ (f p q) (c q) : HS hσ).1 : H → ℂ) y := fun p => by
    rw [hA c p]
    exact sum_ae hσ _
  refine Lp.ext ?_
  have a3 := ae_all_iff.2 fun p => ae_all_iff.2 fun q => e3 p q
  have a4 := ae_all_iff.2 fun p => ae_all_iff.2 fun q => e4 p q
  have a5 := ae_all_iff.2 e5
  filter_upwards [hB u, hint, ae_restrict_of_ae e2, a3, a4, a5, Phi_ae hσ e (A c)] with y h1 h2 h3 h4 h5 h6 h7
  rw [h1, h7, one_smul]
  ext k
  have h2' : Integrable (fun x => KernelMatrixOperator e f x (G (y * x))) μ := h2
  have t1 : (∫ x, KernelMatrixOperator e f x (G (y * x)) ∂μ) k = ∫ x, KernelMatrixOperator e f x (G (y * x)) k ∂μ :=
    ((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ).integral_comp_comm h2').symm
  have t2 : ∫ x, KernelMatrixOperator e f x (G (y * x)) k ∂μ =
      ∑ l, ∫ x, f (e.symm k) (e.symm l) x * per Γ D ((c (e.symm l)).1 : H → ℂ) (y * x) ∂μ := by
    rw [← integral_finset_sum _ fun l _ => h5 (e.symm k) (e.symm l)]
    refine integral_congr_ae ?_
    filter_upwards [h3] with x hx
    rw [Am_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [hx l]; rfl
  have t3 : vf hσ e (A c) y k =
      ∑ l, ∫ x, f (e.symm k) (e.symm l) x * per Γ D ((c (e.symm l)).1 : H → ℂ) (y * x) ∂μ := by
    have g : vf hσ e (A c) y k = ∑ q, ((SimpleTraceFormula.Op (lTwoClosureRep hσ hD) μ (f (e.symm k) q) (c q) : HS hσ).1 : H → ℂ) y :=
      h6 (e.symm k)
    rw [g, ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun l _ => h4 _ _
  exact (show TranslationIntegralOperator μ id (KernelMatrixOperator e f) G y k = _ from t1).trans (t2.trans t3.symm)
theorem K0_full (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (f : ι → ι → H → ℂ) (cf : ∀ p q, Continuous (f p q))
    (sf : ∀ p q, HasCompactSupport (f p q))
    (A : PiLp 2 (fun _ : ι => HS hσ) →L[ℂ] PiLp 2 (fun _ : ι => HS hσ))
    (hA : ∀ c p, A c p = ∑ q, SimpleTraceFormula.Op (lTwoClosureRep hσ hD) μ (f p q) (c q))
    {w : H → ℝ} (hw : ∀ y, 0 < w y) (hwm : Measurable w) (hwp : ∀ γ ∈ Γ, ∀ a, w (γ * a) = w a) {Cw : ℝ≥0}
    (hwr : ∀ z ∈ (⋃ t : ι × ι, tsupport (f t.1 t.2)), ∀ y, w y ≤ Cw * w (y * z)) :
    ∃ (K0 : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r)
      (T₀ : (H → EuclideanSpace ℂ (Fin r)) → H → EuclideanSpace ℂ (Fin r)),
      HasKer K0 (a0 Γ (fm e f)) ∧ (∀ c, K0 (Phi hσ e c) = Phi hσ e (A c)) ∧
      (∀ G G', G =ᵐ[μ] G' → T₀ G =ᵐ[μ.restrict D] T₀ G') ∧
      (∀ c, (Phi hσ e (A c) : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] T₀ (per Γ D (Phi hσ e c))) ∧
      ∃ B : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r, ∀ u,
        (B u : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] fun y => w y • T₀ (gu Γ D w u) y := by
  obtain ⟨K0, h1, h2, h3⟩ := K0_ex hσ e hD hΓ f cf sf A hA
  refine ⟨K0, TranslationIntegralOperator μ id (KernelMatrixOperator e f), h1, h2, fun G G' h => ae_restrict_of_ae (to_congr measurable_id h), fun c => ?_, ?_⟩
  · rw [← h2 c]
    exact h3 _
  have hS : IsCompact (⋃ t : ι × ι, tsupport (f t.1 t.2)) := isCompact_iUnion fun t => sf t.1 t.2
  have h0 : ∀ x, x ∉ (⋃ t : ι × ι, tsupport (f t.1 t.2)) → KernelMatrixOperator e f x = 0 := fun x hx => by
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    have : f (e.symm k) (e.symm l) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (Set.mem_iUnion.2 ⟨(e.symm k, e.symm l), h⟩)
    show f (e.symm k) (e.symm l) x • MatrixUnitOperator₂ k l = 0
    rw [this]
    exact zero_smul ℂ (MatrixUnitOperator₂ k l)
  have cA : Continuous (KernelMatrixOperator e f) := continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun l _ =>
    (cf _ _).smul continuous_const
  have sA : HasCompactSupport (KernelMatrixOperator e f) := HasCompactSupport.intro hS h0
  have iA := cA.integrable_of_hasCompactSupport sA (μ := μ)
  have h : IntegralOperatorBounds μ id (KernelMatrixOperator e f) (fun x => ‖KernelMatrixOperator e f x‖ₑ) Cw w :=
    ⟨measurable_id, cA.stronglyMeasurable, cA.measurable.enorm, fun _ => le_rfl, iA.2.ne, fun x hx y =>
      hwr x (by_contra fun hn => hx (h0 x hn)) y⟩
  exact exists_B hD h hw hwm hwp
end WeightedCountingBound
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.HermitianKernelProducts
variable {ι : Type} [Fintype ι] {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
def mS (B : ι → ι → ℂ) : PiLp 2 (fun _ : ι => L) →L[ℂ] PiLp 2 (fun _ : ι => L) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => L)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun p => ∑ q, B p q • (ContinuousLinearMap.proj q : (ι → L) →L[ℂ] L)).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => L)).toContinuousLinearMap)
theorem mS_apply (B : ι → ι → ℂ) (c : PiLp 2 (fun _ : ι => L)) (p : ι) : mS B c p = ∑ q, B p q • c q := by
  simp [mS]
theorem cwL_apply₃ (A : L →L[ℂ] L) (c : PiLp 2 (fun _ : ι => L)) (p : ι) : cwL ι A c p = A (c p) := rfl
theorem inner_mS_of_hermitian {B : ι → ι → ℂ} (hB : ∀ p q, (starRingEnd ℂ) (B p q) = B q p) (x y : PiLp 2 (fun _ : ι => L)) :
    ⟪mS B x, y⟫_ℂ = ⟪x, mS B y⟫_ℂ := by
  simp only [PiLp.inner_apply, mS_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hB]
  exact Finset.sum_comm
theorem mS_mS_of_mul_self_eq_one [DecidableEq ι] {B : ι → ι → ℂ} (hI : ∀ p r, ∑ q, B p q * B q r = if p = r then 1 else 0)
    (x : PiLp 2 (fun _ : ι => L)) : mS B (mS B x) = x := by
  ext p
  simp only [mS_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hI]
  simp
theorem mS_cwL_comm (B : ι → ι → ℂ) (M : L →L[ℂ] L) (x : PiLp 2 (fun _ : ι => L)) :
    mS B (cwL ι M x) = cwL ι M (mS B x) := by
  ext p
  simp only [mS_apply, cwL_apply₃, map_sum, map_smul]
theorem inner_cwL_of_symmetric {M : L →L[ℂ] L} (h : ∀ u v, ⟪M u, v⟫_ℂ = ⟪u, M v⟫_ℂ) (x y : PiLp 2 (fun _ : ι => L)) :
    ⟪cwL ι M x, y⟫_ℂ = ⟪x, cwL ι M y⟫_ℂ := by
  simp only [PiLp.inner_apply, cwL_apply₃, h]
theorem core [DecidableEq ι] {B : ι → ι → ℂ} (hB : ∀ p q, (starRingEnd ℂ) (B p q) = B q p)
    (hI : ∀ p r, ∑ q, B p q * B q r = if p = r then 1 else 0) (U : L ≃ₗᵢ[ℂ] L) :
    ∃ G Q : PiLp 2 (fun _ : ι => L) →L[ℂ] PiLp 2 (fun _ : ι => L),
      (∀ x, G x = mS B (cwL ι U.toContinuousLinearEquiv.toContinuousLinearMap x)) ∧
      (∀ x y, ⟪Q x, Q y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ (∀ x y, ⟪G x, y⟫_ℂ = ⟪x, Q y⟫_ℂ) ∧
      ∀ M : L →L[ℂ] L, (∀ v, M (U v) = U (M v)) → (∀ u v, ⟪M u, v⟫_ℂ = ⟪u, M v⟫_ℂ) →
        ∀ x y, ⟪cwL ι M (G x), y⟫_ℂ = ⟪x, cwL ι M (Q y)⟫_ℂ := by
  set u : L →L[ℂ] L := U.toContinuousLinearEquiv.toContinuousLinearMap with hu
  set v : L →L[ℂ] L := U.symm.toContinuousLinearEquiv.toContinuousLinearMap with hv
  have huv : ∀ a b : L, ⟪u a, b⟫_ℂ = ⟪a, v b⟫_ℂ := fun a b => U.inner_map_eq_flip a b
  have hvv : ∀ a b : L, ⟪v a, v b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b => U.symm.inner_map_map a b
  have hGQ : ∀ x y : PiLp 2 (fun _ : ι => L), ⟪(mS B).comp (cwL ι u) x, y⟫_ℂ = ⟪x, (cwL ι v).comp (mS B) y⟫_ℂ := by
    intro x y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inner_mS_of_hermitian hB]
    simp only [PiLp.inner_apply, cwL_apply₃, huv]
  refine ⟨(mS B).comp (cwL ι u), (cwL ι v).comp (mS B), fun x => rfl, fun x y => ?_, hGQ, fun M hMU hM x y => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have : ⟪cwL ι v (mS B x), cwL ι v (mS B y)⟫_ℂ = ⟪mS B x, mS B y⟫_ℂ := by
      simp only [PiLp.inner_apply, cwL_apply₃, hvv]
    rw [this, inner_mS_of_hermitian hB, mS_mS_of_mul_self_eq_one hI]
  · have hMv : ∀ a, M (v a) = v (M a) := fun a => by
      have h1 := hMU (v a)
      have h2 : U (v a) = a := U.apply_symm_apply a
      rw [h2] at h1
      have h3 : v (U (M (v a))) = M (v a) := U.symm_apply_apply _
      rw [← h3, ← h1]
    rw [inner_cwL_of_symmetric hM, hGQ]
    congr 1
    ext p
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← mS_cwL_comm]
    simp only [cwL_apply₃, mS_apply, map_sum, map_smul, hMv]
theorem prod_herm {I : Type} [Fintype I] {J : I → Type} (s : ∀ i, Matrix (J i) (J i) ℂ)
    (h : ∀ i, (s i).conjTranspose = s i) (p q : ∀ i, J i) :
    (starRingEnd ℂ) (∏ i, s i (p i) (q i)) = ∏ i, s i (q i) (p i) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← h i]
  rfl
theorem prod_inv {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [inst : Fintype (∀ i, J i)]
    (s : ∀ i, Matrix (J i) (J i) ℂ) (h : ∀ i, s i * s i = 1) (p r : ∀ i, J i) [Decidable (p = r)] :
    ∑ q : ∀ i, J i, (∏ i, s i (p i) (q i)) * (∏ i, s i (q i) (r i)) = if p = r then 1 else 0 := by
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  simp only [← Finset.prod_mul_distrib]
  have e := Finset.prod_univ_sum (fun i => (Finset.univ : Finset (J i))) (fun i j => s i (p i) j * s i j (r i))
  rw [Fintype.piFinset_univ] at e
  rw [← e]
  have f : ∀ i, ∑ j, s i (p i) j * s i j (r i) = (1 : Matrix (J i) (J i) ℂ) (p i) (r i) := fun i => by
    rw [← h i, Matrix.mul_apply]
  simp only [f]
  by_cases hpr : p = r
  · subst hpr
    simp
  · rw [if_neg hpr]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hpr
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
end TwistedTraceFormula.S.HermitianKernelProducts
end
end
