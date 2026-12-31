import Mathlib
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.LoweringOperator
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralLemmas
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.UnitaryReduction
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
section
open scoped Classical
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.TensorFunctionIntegrals
section pi
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
theorem cons_cont {n : ℕ} {Φ : (Fin (n + 1) → X) → ℂ} (h : Continuous Φ) :
    Continuous fun p : X × (Fin n → X) => Φ (Fin.cons p.1 p.2) :=
  h.comp (continuous_pi fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using continuous_fst
    · simpa [Function.comp_def] using (continuous_apply i).comp continuous_snd)
theorem pi_fin (x₀ : X) (n : ℕ) : ∀ (m : Fin n → Measure X) [∀ i, SigmaFinite (m i)] (a : Fin n → X → ℂ)
    (c : Fin n → ℂ) (Φ : (Fin n → X) → ℂ) (C : ℝ), (∀ i, Integrable (a i) (m i)) → Continuous Φ →
    (∀ u, ‖Φ u‖ ≤ C) → (∀ i g, ∫ h, a i h * Φ (Function.update g i h) ∂m i = c i * Φ (Function.update g i x₀)) →
    ∫ u, (∏ i, a i (u i)) * Φ u ∂Measure.pi m = (∏ i, c i) * Φ fun _ => x₀ := by
  induction n with
  | zero =>
    intro m _ a c Φ C ha hc hC hy
    have e : Measure.pi m = Measure.dirac (fun _ => x₀) := Measure.pi_of_empty m _
    rw [e]
    simp [Subsingleton.elim _ (fun _ => x₀)]
  | succ n ih =>
    intro m _ a c Φ C ha hc hC hy
    have e1 : ∫ u, (∏ i, a i (u i)) * Φ u ∂Measure.pi m =
        ∫ p : X × (Fin n → X), (a 0 p.1 * ∏ i : Fin n, a i.succ (p.2 i)) * Φ (Fin.cons p.1 p.2)
          ∂((m 0).prod (Measure.pi fun i => m i.succ)) := by
      rw [← ((measurePreserving_piFinSuccAbove m 0).symm).integral_comp']
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
        Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    have J : Integrable (fun v : Fin n → X => ∏ i : Fin n, a i.succ (v i)) (Measure.pi fun i => m i.succ) :=
      Integrable.fintype_prod (f := fun i : Fin n => a i.succ) fun i => ha i.succ
    have I : Integrable (fun p : X × (Fin n → X) => a 0 p.1 * ∏ i : Fin n, a i.succ (p.2 i))
        ((m 0).prod (Measure.pi fun i => m i.succ)) := Integrable.mul_prod (f := a 0) (ha 0) J
    have I2 : Integrable (fun p : X × (Fin n → X) => (a 0 p.1 * ∏ i : Fin n, a i.succ (p.2 i)) * Φ (Fin.cons p.1 p.2))
        ((m 0).prod (Measure.pi fun i => m i.succ)) :=
      (I.norm.mul_const C).mono' (I.1.mul (cons_cont hc).aestronglyMeasurable) (.of_forall fun p => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    rw [e1, integral_prod_symm _ I2]
    have e2 : ∀ v : Fin n → X, ∫ x, (a 0 x * ∏ i : Fin n, a i.succ (v i)) * Φ (Fin.cons x v) ∂m 0 =
        c 0 * ((∏ i : Fin n, a i.succ (v i)) * Φ (Fin.cons x₀ v)) := fun v => by
      have := hy 0 (Fin.cons x₀ v)
      simp only [Fin.update_cons_zero] at this
      calc _ = ∫ x, (∏ i : Fin n, a i.succ (v i)) * (a 0 x * Φ (Fin.cons x v)) ∂m 0 :=
            integral_congr_ae (.of_forall fun x => by ring)
        _ = _ := by rw [integral_const_mul, this]; ring
    simp only [e2]
    rw [integral_const_mul, ih (fun i => m i.succ) (fun i => a i.succ) (fun i => c i.succ)
      (fun v => Φ (Fin.cons x₀ v)) C (fun i => ha i.succ)
      (hc.comp (continuous_pi fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using continuous_const
        · simpa using continuous_apply i)) (fun u => hC _) (fun i g => by
        have := hy i.succ (Fin.cons x₀ g)
        simpa only [Fin.cons_update] using this), Fin.prod_univ_succ]
    have : (Fin.cons x₀ fun _ => x₀ : Fin (n + 1) → X) = fun _ => x₀ := funext fun i => by
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [this]; ring
theorem pi_all (x₀ : X) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → Measure X) [∀ i, SigmaFinite (m i)] (a : ι → X → ℂ)
    (c : ι → ℂ) (Φ : (ι → X) → ℂ) (C : ℝ) (ha : ∀ i, Integrable (a i) (m i)) (hc : Continuous Φ)
    (hC : ∀ u, ‖Φ u‖ ≤ C) (hy : ∀ i g, ∫ h, a i h * Φ (Function.update g i h) ∂m i = c i * Φ (Function.update g i x₀)) :
    ∫ u, (∏ i, a i (u i)) * Φ u ∂Measure.pi m = (∏ i, c i) * Φ fun _ => x₀ := by
  let e := (Fintype.equivFin ι).symm
  have pe : ∀ v : Fin (Fintype.card ι) → X, (Equiv.piCongrLeft (fun _ => X) e) v = fun i => v (e.symm i) := fun v =>
    funext fun i => by
      have := Equiv.piCongrLeft_apply_apply (fun _ => X) e v (e.symm i)
      simpa using this
  rw [← (measurePreserving_piCongrLeft m e).integral_comp']
  simp_rw [MeasurableEquiv.coe_piCongrLeft, pe, ← e.prod_comp c, ← e.prod_comp fun i => _]
  simp only [Equiv.symm_apply_apply]
  have := pi_fin x₀ (Fintype.card ι) (fun b => m (e b)) (fun b => a (e b)) (fun b => c (e b))
    (fun v => Φ fun i => v (e.symm i)) C (fun b => ha _)
    (hc.comp (continuous_pi fun i => continuous_apply _)) (fun u => hC _) (fun b v => by
      have h1 := hy (e b) fun i => v (e.symm i)
      have h2 : ∀ h, (fun i => Function.update v b h (e.symm i)) = Function.update (fun i => v (e.symm i)) (e b) h := fun h =>
        Function.update_comp_equiv v e.symm b h
      simpa only [h2] using h1)
  exact this
end pi
section coset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
theorem coset_sum (m : Measure G) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m] (K : Subgroup G)
    (hK : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (f : G → ℂ) (hf : HasCompactSupport f)
    (hfK : ∀ k ∈ K, ∀ g, f (g * k) = f g) :
    ∃ s : Finset G, ∀ B : G → ℂ, (∀ k ∈ K, ∀ g, B (g * k) = B g) →
      ∫ h, f h * B h ∂m = m.real K * ∑ h ∈ s, f h * B h := by
  have op : ∀ h : G, IsOpen ((fun x => h⁻¹ * x) ⁻¹' (K : Set G)) := fun h => hK.preimage (continuous_mul_left _)
  have mem : ∀ (c : G ⧸ K) x, c.out⁻¹ * x ∈ K ↔ (x : G ⧸ K) = c := fun c x => by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
  obtain ⟨t, ht⟩ := hf.isCompact.elim_finite_subcover (fun h : G => (fun x => h⁻¹ * x) ⁻¹' (K : Set G)) op
    fun x _ => Set.mem_iUnion.2 ⟨x, by simp [K.one_mem]⟩
  let q : Finset (G ⧸ K) := t.image (QuotientGroup.mk : G → G ⧸ K)
  refine ⟨q.image Quotient.out, fun B hB => ?_⟩
  let A : G ⧸ K → Set G := fun c => (fun x => c.out⁻¹ * x) ⁻¹' (K : Set G)
  have cons : ∀ c, ∀ x ∈ A c, f x * B x = f c.out * B c.out := fun c x hx => by
    have e : x = c.out * (c.out⁻¹ * x) := by group
    rw [e, hfK _ hx, hB _ hx]
  have vol : ∀ c, m.real (A c) = m.real K := fun c => by
    simp only [A, Measure.real, measure_preimage_mul]
  have fin : ∀ c, m (A c) < ⊤ := fun c => by
    rw [measure_preimage_mul]; exact hc.measure_lt_top
  have out0 : ∀ x, x ∉ ⋃ c ∈ q, A c → f x * B x = 0 := fun x hx => by
    have : x ∉ tsupport f := fun hs => hx (by
      obtain ⟨h, hh, hx'⟩ := Set.mem_iUnion₂.1 (ht hs)
      have h1 : ((x : G ⧸ K)) = h := ((QuotientGroup.eq (a := h) (b := x)).2 hx').symm
      exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hh, (mem _ _).2 h1⟩)
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero out0, integral_biUnion_finset q
    (fun c _ => (op _).measurableSet) (fun c _ c' _ n => Set.disjoint_left.2 fun x h h' =>
      n (((mem _ _).1 h).symm.trans ((mem _ _).1 h')))
    (fun c _ => (integrableOn_const (fin c).ne).congr_fun (fun x hx => (cons c x hx).symm) (op _).measurableSet),
    Finset.sum_image fun c _ c' _ e => Quotient.out_injective e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [setIntegral_congr_fun (op _).measurableSet (cons c), setIntegral_const, vol]
  exact Complex.real_smul
end coset
end QuaternionJacquetLanglands.TensorFunctionIntegrals
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.TensorFunctionIntegrals
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N SimpleTraceFormula
section act
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} (hD : IsFundamentalDomain Γ D μ)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
def cj (ν : Measure G) (j : G →* H) (a : G → ℂ) (f : H → ℂ) (y : H) : ℂ := ∫ g, a g * f (y * j g) ∂ν
include hD in
theorem inner_eq_setIntegral_mul_conj (e : Lp ℂ 2 (μ.restrict D)) (f : C2S Γ μ D 𝒩) :
    ⟪e, (jH (cuspidalL2Space_closed_invariant hD) f).1⟫_ℂ = ∫ y in D, f.1 y * conj (e y) ∂μ :=
  (L2.inner_def e (jH (cuspidalL2Space_closed_invariant hD) f).1).trans (integral_congr_ae ((jH_ae_eq_restrict (cuspidalL2Space_closed_invariant hD) f).mono fun y hy => by
    show inner ℂ (e y) _ = _
    rw [hy]; simp))
include hD in
theorem operator_cuspidal_eq_convolutionAlongHom (j : G →* H) (hj : Continuous j) {a : G → ℂ} (ha : Integrable a ν) (f : C2S Γ μ D 𝒩)
    (h : cj ν j a f.1 ∈ C2S Γ μ D 𝒩) :
    Op ((LC 𝒩 hD).comp j hj) ν a (jH (cuspidalL2Space_closed_invariant hD) f) = jH (cuspidalL2Space_closed_invariant hD) ⟨_, h⟩ := by
  have mr := WhittakerL2Bounds.measurable_uncurry_mul_right (j := j) hj.measurable f.2.1
  have hB := fun x (_ : a x ≠ 0) => (WhittakerL2Bounds.eLpNorm_mul_right_restrict hD f.2.2.1 (j x)).le
  refine Subtype.ext (ext_inner_left ℂ fun e => ?_)
  let l : (LC 𝒩 hD).E →L[ℂ] ℂ := innerSL ℂ e ∘L (LinearMap.range (closedInvariantToLp (cuspidalL2Space_closed_invariant hD))).topologicalClosure.subtypeL
  have hl : ∀ f : C2S Γ μ D 𝒩, l (jH _ f) = ∫ y in D, f.1 y * conj (e y) ∂μ := fun f => inner_eq_setIntegral_mul_conj hD e f
  show l (Op ((LC 𝒩 hD).comp j hj) ν a (jH (cuspidalL2Space_closed_invariant hD) f)) = l (jH (cuspidalL2Space_closed_invariant hD) ⟨_, h⟩)
  rw [hl ⟨_, h⟩, SimpleTraceFormulaKernel.Op_eq _ ha]
  refine ((l.integral_comp_comm (((LC 𝒩 hD).comp j hj).op_int ha _)).symm).trans ?_
  refine Eq.trans ?_ (WhittakerL2Bounds.pair ha mr (MemLp.eLpNorm_ne_top f.2.2.2.1) hB (Lp.memLp e).star).symm
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_smul, smul_eq_mul]
  exact congrArg _ ((congrArg l (π0_j _ hD (j x) f)).trans (hl _))
include hD in
theorem conv_mem (hf : μ D < ⊤) (j : G →* H) (hj : Continuous j) {a : G → ℂ} (ha : Integrable a ν)
    (f : C2S Γ μ D 𝒩) {C : ℝ} (hC : ∀ x, ‖f.1 x‖ ≤ C) :
    cj ν j a f.1 ∈ C2S Γ μ D 𝒩 ∧ ∀ y, ‖cj ν j a f.1 y‖ ≤ (∫ g, ‖a g‖ ∂ν) * C := by
  have bd : ∀ y, ‖cj ν j a f.1 y‖ ≤ (∫ g, ‖a g‖ ∂ν) * C := fun y => by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (ha.norm.mul_const C) (.of_forall fun g => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have cont : Continuous (cj ν j a f.1) := continuous_of_dominated
    (fun y => ha.1.mul (f.2.1.comp (continuous_const.mul hj)).aestronglyMeasurable)
    (fun y => .of_forall fun g => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    (ha.norm.mul_const C)
    (.of_forall fun g => continuous_const.mul (f.2.1.comp (continuous_id.mul continuous_const)))
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  refine ⟨⟨cont, fun γ hγ y => ?_, MemLp.of_bound cont.aestronglyMeasurable _ (.of_forall bd), ?_⟩, bd⟩
  · simp only [cj, mul_assoc, f.2.2.1 γ hγ]
  · intro U hU ν' E q g₀
    have q1 := q.1
    have fin : IsFiniteMeasure (ν'.restrict E) := ⟨by rw [Measure.restrict_apply_univ, q.2.2.1]; simp⟩
    have hint : Integrable (Function.uncurry fun (u : U) g => a g * f.1 (u.1 * g₀ * j g))
        ((ν'.restrict E).prod ν) := by
      refine ((integrable_const (1 : ℝ)).mul_prod (ha.norm.mul_const C)).mono' ?_ (.of_forall fun p => ?_)
      · exact ha.1.comp_snd.mul (f.2.1.comp (((continuous_subtype_val.comp continuous_fst).mul
          continuous_const).mul (hj.comp continuous_snd))).aestronglyMeasurable
      · simp only [Function.uncurry, one_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    simp only [cj]
    rw [integral_integral_swap hint]
    refine (integral_congr_ae (.of_forall fun g => ?_)).trans (integral_zero _ _)
    simp only [integral_const_mul, mul_assoc, f.2.2.2.2 U hU ν' E q, mul_zero]
end act
section ops
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {a : H → ℂ}
theorem Op_smul (π : UnitaryContinuousRep H) (ha : Integrable a μ) (c : ℂ) : Op π μ (fun x => c * a x) = c • Op π μ a := by
  ext v
  rw [ContinuousLinearMap.smul_apply, SimpleTraceFormulaKernel.Op_eq π (ha.const_mul c), SimpleTraceFormulaKernel.Op_eq π ha, ← integral_smul]
  simp only [mul_smul]
theorem adjoint_convolution (a b : H → ℂ) : adj (cv μ a b) = cv μ (adj b) (adj a) := funext fun x => by
  simp only [adj, cv]
  rw [← integral_conj]
  conv_rhs => rw [← integral_mul_left_eq_self _ x]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [mul_inv_rev, mul_assoc, mul_comm]
theorem op_comm (π : UnitaryContinuousRep H) (ha : Integrable a μ) {z : H} (hz : ∀ g, z * g = g * z) (v) :
    Op π μ a (π.ρ z v) = π.ρ z (Op π μ a v) := by
  have e : (fun x => a (z⁻¹ * x)) = fun x => a (x * z⁻¹) := funext fun x => by
    rw [show z⁻¹ * x = x * z⁻¹ by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_inv_cancel_right]]
  have h := (SimpleTraceFormulaKernel.Op_left π ha z).symm.trans ((congrArg _ e).trans (SimpleTraceFormulaKernel.Op_right π ha z))
  exact (DFunLike.congr_fun h v).symm
end ops
theorem invariantProjection_comm {H' : Type} [Group H'] [TopologicalSpace H'] {π : UnitaryContinuousRep H'} {Z : Set H'} {P B : π.E →L[ℂ] π.E}
    (hP : IsFixedVectorProjection π Z P) (hB : ∀ z ∈ Z, ∀ v, B (π.ρ z v) = π.ρ z (B v))
    (hB' : ∀ z ∈ Z, ∀ v, star B (π.ρ z v) = π.ρ z (star B v)) : P * B = B * P := by
  have fix : ∀ v, (∀ z ∈ Z, π.ρ z v = v) → ∀ C : π.E →L[ℂ] π.E, (∀ z ∈ Z, ∀ v, C (π.ρ z v) = π.ρ z (C v)) →
      ∀ z ∈ Z, π.ρ z (C v) = C v := fun v hv C hC z hz => by rw [← hC z hz, hv z hz]
  have sa : ∀ u v, ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ := fun u v => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hP.1.star_eq]
  ext v
  simp only [ContinuousLinearMap.mul_apply]
  have h1 : P (B (P v)) = B (P v) := hP.2.2 _ (fix _ (hP.2.1 v) B hB)
  have h2 : P (B (v - P v)) = 0 := by
    have hu : ∀ z ∈ Z, π.ρ z (P (B (v - P v))) = P (B (v - P v)) := hP.2.1 _
    generalize hg : P (B (v - P v)) = u at hu
    have hs : P (star B u) = star B u := hP.2.2 _ (fix _ hu _ hB')
    have e0 : ⟪u, u⟫_ℂ = 0 := by
      calc ⟪u, u⟫_ℂ = ⟪B (v - P v), P u⟫_ℂ := by rw [← sa, hg]
        _ = ⟪B (v - P v), u⟫_ℂ := by rw [hP.2.2 u hu]
        _ = ⟪v - P v, star B u⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        _ = 0 := by rw [inner_sub_left, sa, hs, sub_self]
    exact inner_self_eq_zero.1 e0
  calc P (B v) = P (B (P v)) + P (B (v - P v)) := by rw [← map_add, ← map_add, add_sub_cancel]
    _ = B (P v) := by rw [h1, h2, add_zero]
theorem P_idem {H' : Type} [Group H'] [TopologicalSpace H'] {π : UnitaryContinuousRep H'} {Z : Set H'} {P : π.E →L[ℂ] π.E}
    (hP : IsFixedVectorProjection π Z P) (v) : P (P v) = P v := hP.2.2 _ (hP.2.1 v)
end QuaternionJacquetLanglands.TensorFunctionIntegrals
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField Topology
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG AdelicUnipotentRadicals Op LC IsLocallyConstantCompactSupport₂)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.TensorFunctionIntegrals
section cal
theorem differentiableAt_mul_exp_of_smooth {Φ : RealGL2 → ℂ} (h : AutomorphicRepresentationsGL.SmoothG Φ) (X) (g : RealGL2) :
    DifferentiableAt ℝ (fun t : ℝ => Φ (g * AutomorphicRepresentationsGL.matrixExpGL X t)) 0 := by
  have := (QuaternionJacquetLanglands.LoweringOperator.hasDerivAt_mul_expG_mul h X g 1 0).differentiableAt
  simpa using this
theorem smoothG_add {A B : RealGL2 → ℂ} (a : AutomorphicRepresentationsGL.SmoothG A) (b : AutomorphicRepresentationsGL.SmoothG B) : AutomorphicRepresentationsGL.SmoothG fun g => A g + B g := by
  obtain ⟨F, hF, e⟩ := a
  obtain ⟨F', hF', e'⟩ := b
  exact ⟨fun x => F x + F' x, hF.add hF', fun g => congrArg₂ (· + ·) (e g) (e' g)⟩
theorem smoothG_const_mul {A : RealGL2 → ℂ} (c : ℂ) (a : AutomorphicRepresentationsGL.SmoothG A) : AutomorphicRepresentationsGL.SmoothG fun g => c * A g := by
  obtain ⟨F, hF, e⟩ := a
  exact ⟨fun x => c * F x, contDiffOn_const.mul hF, fun g => congrArg (c * ·) (e g)⟩
theorem smoothG_zero : AutomorphicRepresentationsGL.SmoothG (fun _ : RealGL2 => (0 : ℂ)) := ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩
variable [LG RealGL2]
theorem dS_integral_right_translate (hC : ConvolutionDerivative) {μ : Measure RealGL2} (hμ : μ.IsHaarMeasure) {f ψ : RealGL2 → ℂ} (sf : AutomorphicRepresentationsGL.SmoothG f)
    (cf : HasCompactSupport f) (cψ : Continuous ψ) (c : ℂ) (x : RealGL2) :
    dS (MonoidHom.id _) c (fun x => ∫ g, f g * ψ (x * g) ∂μ) x = ∫ g, dL c f g * ψ (x * g) ∂μ := by
  have h := hC μ hμ f ψ sf cf cψ
  have i : ∀ X, Integrable (fun g => leftLieDerivative X f g * ψ (x * g)) μ := fun X => by
    have cc := (h.2 X x).1
    exact (cc.1.mul (cψ.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport cc.2.mul_right
  simp only [dS, (h.2 _ x).2.2, dL]
  have e : ∀ g, (leftLieDerivative !![1, 0; 0, -1] f g + c * I * leftLieDerivative !![0, 1; 1, 0] f g) / 2 * ψ (x * g) =
      (leftLieDerivative !![1, 0; 0, -1] f g * ψ (x * g) + c * I * (leftLieDerivative !![0, 1; 1, 0] f g * ψ (x * g))) / 2 := fun g => by ring
  simp only [e]
  rw [integral_div, integral_add (i _) ((i _).const_mul _), integral_const_mul]
end cal
section hol
variable {F : Type} [Field F] [NumberField F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)]
theorem dS_id_comp_mul_jR (φ : AdelicGL2₂ F → ℂ) (w : RP F) (c : ℂ) (y : AdelicGL2₂ F) (x : RealGL2) :
    dS (MonoidHom.id _) c (fun h => φ (y * jR w h)) x = dS (jR w) c φ (y * jR w x) := by
  simp only [dS, AutomorphicRepresentationsGL.lieDerivativeAlong, map_mul, mul_assoc, MonoidHom.id_apply]
theorem realPlaceEmbedding_mul_finiteEmbedding_comm (w : RP F) (h : RealGL2) (k : FiniteAdelicGL2 F) : jR w h * iF F k = iF F k * jR w h := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [jR, iF]
theorem realCenter_mul_comm (s : RP F → ℝ) (g : AdelicGL2₂ F) : zI s * g = g * zI s := by
  refine Prod.ext (Prod.ext (funext fun w => (QuaternionJacquetLanglands.LoweringOperator.scalar_dg_central _ _).symm) ?_) ?_ <;> simp [zI]
theorem jR_dg_eq_zI (w : RP F) (s : ℝ) : jR w (dg s 0) = zI (fun w' => if w' = w then s else 0) := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) ?_) ?_
  · by_cases h : w' = w
    · subst h; simp [jR, zI]
    · simp [jR, zI, h, QuaternionJacquetLanglands.LoweringOperator.diagonal_dg_zero_zero]
  · simp [jR, zI]
  · simp [jR, zI]
variable {φ φ' : AdelicGL2₂ F → ℂ}
theorem _root_.QuaternionJacquetLanglands.Hol.dif (h : Hol φ) (w : RP F) (X) (g : AdelicGL2₂ F) :
    DifferentiableAt ℝ (fun t : ℝ => φ (g * jR w (AutomorphicRepresentationsGL.matrixExpGL X t))) 0 := by
  simpa using differentiableAt_mul_exp_of_smooth (h.sm w g) X 1
theorem weightShiftOperator_add (a : Hol φ) (b : Hol φ') (w : RP F) (c : ℂ) (g : AdelicGL2₂ F) :
    dS (jR w) c (fun x => φ x + φ' x) g = dS (jR w) c φ g + dS (jR w) c φ' g := by
  simp only [dS, AutomorphicRepresentationsGL.lieDerivativeAlong]
  rw [deriv_fun_add (a.dif w _ g) (b.dif w _ g), deriv_fun_add (a.dif w _ g) (b.dif w _ g)]
  ring
theorem weightShiftOperator_const_mul (z : ℂ) (w : RP F) (c : ℂ) (g : AdelicGL2₂ F) :
    dS (jR w) c (fun x => z * φ x) g = z * dS (jR w) c φ g := by
  simp only [dS, AutomorphicRepresentationsGL.lieDerivativeAlong, deriv_const_mul_field']
  ring
theorem _root_.QuaternionJacquetLanglands.Hol.add (h : Hol φ) (h' : Hol φ') : Hol fun x => φ x + φ' x where
  cont := h.cont.add h'.cont
  inv γ g := by simp only [h.inv, h'.inv]
  cen s g := by simp only [h.cen, h'.cen]
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    obtain ⟨C', hC'⟩ := h'.bdd
    exact ⟨C + C', fun g => (norm_add_le _ _).trans (add_le_add (hC g) (hC' g))⟩
  cusp U hU ν E q g := by
    rw [integral_add (LocalHarmonicAnalysis.q_int q h.cont g) (LocalHarmonicAnalysis.q_int q h'.cont g), h.cusp U hU ν E q g, h'.cusp U hU ν E q g, add_zero]
  wt w g θ := by simp only [h.wt w g θ, h'.wt w g θ, mul_add]
  sm w g := smoothG_add (h.sm w g) (h'.sm w g)
  hol w := funext fun g => by
    rw [weightShiftOperator_add h h', congrFun (h.hol w) g, congrFun (h'.hol w) g]; simp
theorem _root_.QuaternionJacquetLanglands.Hol.mul (z : ℂ) (h : Hol φ) : Hol fun x => z * φ x where
  cont := continuous_const.mul h.cont
  inv γ g := by simp only [h.inv]
  cen s g := by simp only [h.cen]
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨‖z‖ * C, fun g => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)⟩
  cusp U hU ν E q g := by rw [integral_const_mul, h.cusp U hU ν E q g, mul_zero]
  wt w g θ := by simp only [h.wt w g θ]; ring
  sm w g := smoothG_const_mul z (h.sm w g)
  hol w := funext fun g => by rw [weightShiftOperator_const_mul, congrFun (h.hol w) g]; simp
theorem hol_zero : Hol (fun _ : AdelicGL2₂ F => (0 : ℂ)) where
  cont := continuous_const
  inv _ _ := rfl
  cen _ _ := rfl
  bdd := ⟨0, fun _ => by simp⟩
  cusp U hU ν E q g := by simp
  wt w g θ := by simp
  sm w g := smoothG_zero
  hol w := funext fun g => by simp [dS, AutomorphicRepresentationsGL.lieDerivativeAlong]
variable (F) in
def HolomorphicFormSubmodule : Submodule ℂ (AdelicGL2₂ F → ℂ) where
  carrier := {φ | Hol φ}
  add_mem' a b := a.add b
  zero_mem' := hol_zero
  smul_mem' c _ a := a.mul c
theorem _root_.QuaternionJacquetLanglands.Hol.rt (h : Hol φ) (k : FiniteAdelicGL2 F) : Hol (SymplecticTransfer.rt (iF F k) φ) where
  cont := h.cont.comp (continuous_id.mul continuous_const)
  inv γ g := by simp only [SymplecticTransfer.rt, mul_assoc, h.inv]
  cen s g := by simp only [SymplecticTransfer.rt, mul_assoc, h.cen]
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun g => hC _⟩
  cusp U hU ν E q g := by simpa only [SymplecticTransfer.rt, mul_assoc] using h.cusp U hU ν E q (g * iF F k)
  wt w g θ := by
    show φ (g * jR w (rot θ) * iF F k) = _ * φ (g * iF F k)
    rw [mul_assoc, realPlaceEmbedding_mul_finiteEmbedding_comm, ← mul_assoc, h.wt w]
  sm w g := by
    simpa only [SymplecticTransfer.rt, mul_assoc, realPlaceEmbedding_mul_finiteEmbedding_comm] using h.sm w (g * iF F k)
  hol w := funext fun g => by
    have e : ∀ X, AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X (SymplecticTransfer.rt (iF F k) φ) g = AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X φ (g * iF F k) := fun X => by
      simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, SymplecticTransfer.rt, mul_assoc, realPlaceEmbedding_mul_finiteEmbedding_comm]
    have := congrFun (h.hol w) (g * iF F k)
    simp only [dS, e] at this ⊢
    simpa using this
theorem hol_place [LG RealGL2] (hH : WeightTwoKilledByLowering) (h : Hol φ) (w : RP F) (y : AdelicGL2₂ F) {μ : Measure RealGL2} {κ : ℝ} (hμ : μ.IsHaarMeasure)
    (hp : Pol μ κ) {f : Bool → RealGL2 → ℂ} (hf : IsPair f) :
    ∫ g, f true g * φ (y * jR w g) ∂μ = κ / (2 * Real.pi) * (∫ s, mass (f false) s) * φ y := by
  have wt : Wt (MonoidHom.id _) 2 (fun g => φ (y * jR w g)) := fun g θ => by
    have := h.wt w (y * jR w g) θ
    simpa only [MonoidHom.id_apply, map_mul, mul_assoc] using this
  have cen : ∀ s g, (fun g => φ (y * jR w g)) (dg s 0 * g) = (fun g => φ (y * jR w g)) g := fun s g => by
    simp only [map_mul, jR_dg_eq_zI, ← mul_assoc]
    rw [← realCenter_mul_comm, mul_assoc, h.cen]
  have ho : ∀ g : RealGL2, 0 < g.val.det → dS (MonoidHom.id _) (-1) (fun g => φ (y * jR w g)) g = 0 := fun g _ => by
    rw [dS_id_comp_mul_jR, congrFun (h.hol w)]; rfl
  have := (hH _ (h.sm w y) wt cen ho).1 μ κ hμ hp f hf
  simpa using this
end hol
end QuaternionJacquetLanglands.TensorFunctionIntegrals
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.CuspidalHolomorphicConstituents
open LocalHarmonicAnalysis SimpleTraceFormula
section dec
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem orb_lc (π : UnitaryContinuousRep G) {u : π.E} (h : ∀ᶠ g in 𝓝 (1 : G), π.ρ g u = u) : IsLocallyConstant fun g => π.ρ g u :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have t : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by simpa using (continuous_const_mul x⁻¹).tendsto x
    filter_upwards [t.eventually h] with y hy
    rw [← mul_inv_cancel_left x y, π.mul, hy]
theorem dec (π : UnitaryContinuousRep G) (W V : Submodule ℂ π.E) [FiniteDimensional ℂ V] (K : Subgroup G) (hK : IsCompact (K : Set G))
    (st : ∀ g, ∀ x ∈ W, π.ρ g x ∈ W) (sm : ∀ x ∈ W, ∀ᶠ g in 𝓝 (1 : G), π.ρ g x = x)
    (fd : ∀ x ∈ W, (∀ k ∈ K, π.ρ k x = x) → x ∈ V) (y : π.E) (hy : ∀ k ∈ K, π.ρ k y = y) :
    ∃ w ∈ W, y - w ∈ Wᗮ := by
  let U : Submodule ℂ π.E :=
    { carrier := {x | x ∈ W ∧ ∀ k ∈ K, π.ρ k x = x}
      add_mem' := fun a b => ⟨W.add_mem a.1 b.1, fun k h => by rw [map_add, a.2 k h, b.2 k h]⟩
      zero_mem' := ⟨W.zero_mem, fun k _ => map_zero _⟩
      smul_mem' := fun c x a => ⟨W.smul_mem c a.1, fun k h => by rw [map_smul, a.2 k h]⟩ }
  have fU : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le (S₂ := V) fun x h => fd x h.1 h.2
  have mw : U.starProjection y ∈ U := U.starProjection_apply_mem y
  refine ⟨U.starProjection y, mw.1, (Submodule.mem_orthogonal _ _).2 fun u hu => ?_⟩
  have oy : y - U.starProjection y ∈ Uᗮ := U.sub_starProjection_mem_orthogonal y
  set y' := y - U.starProjection y
  have fy : ∀ k ∈ K, π.ρ k y' = y' := fun k h => by simp only [y', map_sub, hy k h, mw.2 k h]
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let O : Submodule ℂ π.E := Submodule.span ℂ (Set.range fun k : K => π.ρ k u)
  have fO : FiniteDimensional ℂ O := FiniteDimensional.span_of_finite _
    ((orb_lc π (sm u hu)).comp_continuous continuous_subtype_val).range_finite
  have ci : (π.comp K.subtype continuous_subtype_val).IsClosedInvariant O := ⟨O.closed_of_finiteDimensional, fun k =>
    (Submodule.span_le (p := O.comap (π.L k).toLinearMap)).2 (by
      rintro _ ⟨k', rfl⟩
      show π.ρ k (π.ρ k' u) ∈ O
      rw [← π.mul]; exact Submodule.subset_span ⟨k * k', rfl⟩)⟩
  have le : O ≤ W := Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact st _ _ hu)
  have mv : O.starProjection y' ∈ O := O.starProjection_apply_mem y'
  have vU : O.starProjection y' ∈ U := ⟨le mv, fun k h => by
    have := ci.proj ⟨k, h⟩ y'
    exact this.symm.trans (congrArg _ (fy k h))⟩
  have o2 := O.sub_starProjection_mem_orthogonal y'
  have v0 : O.starProjection y' = 0 := by
    have a := (Submodule.mem_orthogonal _ _).1 o2 _ mv
    rw [inner_sub_right, (Submodule.mem_orthogonal _ _).1 oy _ vU, zero_sub, neg_eq_zero] at a
    exact inner_self_eq_zero.1 a
  rw [v0, sub_zero] at o2
  exact (Submodule.mem_orthogonal _ _).1 o2 u (Submodule.subset_span ⟨1, π.one u⟩)
theorem gen (π : UnitaryContinuousRep G) (W : Submodule ℂ π.E) : ∃ Z, π.IsClosedInvariant Z ∧ W ≤ Z ∧ (∀ Z', π.IsClosedInvariant Z' → W ≤ Z' → Z ≤ Z') ∧
    ∀ y ∈ Z, (∀ g, ∀ x ∈ W, ⟪y, π.ρ g x⟫_ℂ = 0) → y = 0 := by
  let Z : Submodule ℂ π.E := sInf {Z | π.IsClosedInvariant Z ∧ W ≤ Z}
  have mn : ∀ Z', π.IsClosedInvariant Z' → W ≤ Z' → Z ≤ Z' := fun Z' a b => sInf_le ⟨a, b⟩
  refine ⟨Z, ⟨?_, fun g x hx => Submodule.mem_sInf.2 fun p hp => hp.1.2 g x (Submodule.mem_sInf.1 hx p hp)⟩,
    le_sInf fun p hp => hp.2, mn, fun y hy h => ?_⟩
  · rw [Submodule.coe_sInf]; exact isClosed_biInter fun p hp => hp.1.1
  · have le : W ≤ (π.cyc y)ᗮ := fun x hx => by
      rw [UnitaryContinuousRep.cyc, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
      refine fun u hu => (Submodule.span_le (p := LinearMap.ker (innerSL ℂ x).toLinearMap)).2 ?_ hu
      rintro _ ⟨g, rfl⟩
      exact inner_eq_zero_symm.1 ((π.adj g y x).trans (h _ x hx))
    exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 (mn _ (π.cyc_ci y).orth le hy) y (π.mem_cyc y))
theorem exists_isFixedVectorProjection (π : UnitaryContinuousRep G) (Z : Set G) : ∃ P, IsFixedVectorProjection π Z P := by
  let U : Submodule ℂ π.E :=
    { carrier := {x | ∀ k ∈ Z, π.ρ k x = x}
      add_mem' := fun a b k h => by rw [map_add, a k h, b k h]
      zero_mem' := fun k _ => map_zero _
      smul_mem' := fun c x a k h => by rw [map_smul, a k h] }
  have cl : IsClosed (U : Set π.E) := by
    have : (U : Set π.E) = ⋂ k ∈ Z, {x | π.ρ k x = x} := by ext; simp [U]
    rw [this]; exact isClosed_biInter fun k _ => isClosed_eq (π.ρ k).continuous continuous_id
  have := cl.completeSpace_coe
  exact ⟨U.starProjection, isSelfAdjoint_starProjection U, fun x => U.starProjection_apply_mem x,
    fun x h => Submodule.starProjection_eq_self_iff.2 h⟩
end dec
section one
variable [LG RealGL2]
theorem eta_rot (θ : ℝ) : eta * rot θ = rot (-θ) * eta := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eta, rot, Matrix.mul_apply, Fin.sum_univ_two])
theorem eta_eta : eta * eta = 1 := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eta, Matrix.mul_apply, Fin.sum_univ_two])
theorem eta_det : eta.val.det = -1 := by simp [eta, Matrix.det_fin_two]
theorem rot_inv (θ : ℝ) : (rot θ)⁻¹ = rot (-θ) :=
  inv_eq_of_mul_eq_one_right (by rw [← LoweringOperator.rot_add, add_neg_cancel, LoweringOperator.rot_zero])
theorem coef_op (π : UnitaryContinuousRep RealGL2) {μ : Measure RealGL2} [IsTwoSidedHaarMeasure μ] {e : RealGL2 → ℂ} (he : Integrable e μ) (x y : π.E) (h : RealGL2) :
    ⟪y, π.ρ h (Op π μ e x)⟫_ℂ = ∫ g, e g * ⟪y, π.ρ (h * g) x⟫_ℂ ∂μ := by
  rw [SimpleTraceFormulaKernel.Op_eq π he]
  refine ((innerSL ℂ y ∘L π.L h).integral_comp_comm (π.op_int he x)).symm.trans
    (integral_congr_ae (.of_forall fun g => ?_))
  simp only [map_smul, smul_eq_mul, π.mul]; rfl
theorem matrixCoeff_eq_zero_of_holomorphic_of_orthogonal (hH : WeightTwoKilledByLowering) (hC : ConvolutionDerivative) (π : UnitaryContinuousRep RealGL2) {μ : Measure RealGL2} [IsTwoSidedHaarMeasure μ] {e : RealGL2 → ℂ} (se : AutomorphicRepresentationsGL.SmoothG e) (ce : IsContinuousCompactSupport₈ e)
    {x : π.E} {c : ℂ} (c0 : c ≠ 0) (h1 : Op π μ e x = c • x) (h2 : Op π μ (dL (-1) e) x = 0)
    (wx : ∀ θ, π.ρ (rot θ) x = cexp (2 * θ * I) • x) (cx : ∀ s, π.ρ (dg s 0) x = x) {y : π.E}
    (wy : ∀ θ, π.ρ (rot θ) y = cexp (2 * θ * I) • y) (h0 : ⟪y, x⟫_ℂ = 0) (h : RealGL2) : ⟪y, π.ρ h x⟫_ℂ = 0 := by
  have hμ : μ.IsHaarMeasure := inferInstance
  have ie : Integrable e μ := ce.1.integrable_of_hasCompactSupport ce.2
  have key : ∀ (y : π.E) (m : ℤ), (∀ θ g, ⟪y, π.ρ (rot θ * g) x⟫_ℂ = cexp (m * θ * I) * ⟪y, π.ρ g x⟫_ℂ) →
      (m = 2 → ⟪y, x⟫_ℂ = 0 → ∀ g : RealGL2, 0 < g.val.det → ⟪y, π.ρ g x⟫_ℂ = 0) ∧
      (m = -2 → ∀ g : RealGL2, 0 < g.val.det → ⟪y, π.ρ g x⟫_ℂ = 0) := fun y m hm => by
    have cψ : Continuous fun g => ⟪y, π.ρ g x⟫_ℂ := continuous_const.inner (π.cont x)
    have id : Integrable (dL (-1) e) μ := by
      have i : ∀ X, Integrable (leftLieDerivative X e) μ := fun X =>
        have cc := ((hC μ hμ e _ se ce.2 cψ).2 X 1).1
        cc.1.integrable_of_hasCompactSupport cc.2
      exact ((i _).add ((i _).const_mul _)).div_const 2
    let Φ : RealGL2 → ℂ := fun h => ∫ g, e g * ⟪y, π.ρ (h * g) x⟫_ℂ ∂μ
    have eΦ : ∀ h, Φ h = c * ⟪y, π.ρ h x⟫_ℂ := fun h => by
      simp only [Φ]; rw [← coef_op π ie, h1, map_smul, inner_smul_right]
    have := (hH Φ (hC μ hμ e _ se ce.2 cψ).1 (fun g θ => by
        simp only [eΦ, MonoidHom.id_apply, π.mul, wx, map_smul, inner_smul_right]; push_cast; ring)
      (fun s g => by rw [eΦ, eΦ, ← LoweringOperator.scalar_dg_central, π.mul, cx])
      (fun g _ => by
        rw [TensorFunctionIntegrals.dS_integral_right_translate hC hμ se ce.2 cψ, ← coef_op π id, h2, map_zero, inner_zero_right])).2 m
      (fun θ g => by rw [eΦ, eΦ, hm]; ring)
    simp only [eΦ, mul_eq_zero, or_iff_right c0, π.one] at this
    exact this
  have cj : ∀ θ : ℝ, conj (cexp (2 * (-θ : ℝ) * I)) = cexp (2 * θ * I) := fun θ => by
    rw [← Complex.exp_conj]; congr 1; simp [map_ofNat]
  rcases lt_trichotomy h.val.det 0 with n | n | n
  · have := (key (π.ρ eta y) (-2) fun θ g => by
      rw [π.adj, π.adj, ← π.mul, ← π.mul, inv_eq_of_mul_eq_one_right eta_eta, ← mul_assoc, eta_rot, mul_assoc, π.mul,
        ← inv_inv (rot (-θ)), ← π.adj, rot_inv, wy, inner_smul_left, cj]
      push_cast; ring_nf).2 rfl (eta * h) (by rw [Units.val_mul, Matrix.det_mul, eta_det]; linarith)
    rwa [π.mul, (π.ρ eta).inner_map_map] at this
  · exact absurd n h.det_ne_zero
  · exact (key y 2 fun θ g => by
      rw [π.mul, ← inv_inv (rot θ), ← π.adj, rot_inv, wy, inner_smul_left, cj]; push_cast; rfl).1 rfl h0 h n
end one
end QuaternionJacquetLanglands.CuspidalHolomorphicConstituents
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula InnerProductSpace
open MeasureTheory Filter Matrix Complex NumberField Topology
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG AdelicUnipotentRadicals Op LC IsLocallyConstantCompactSupport₂)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.TensorFunctionIntegrals
theorem hasWeightType_of_isPair₂ (hS : RealGL2BasicProperties) {f : Bool → RealGL2 → ℂ} (h : IsPair f) (b : Bool) : HasWeightType₂ (kw b) (kw b) (f b) := by
  obtain ⟨G, cG, e⟩ := h
  rw [e]; exact hS.2.2.2.1 G cG b
theorem rot_inv (θ : ℝ) : (rot θ)⁻¹ = rot (-θ) :=
  (eq_inv_of_mul_eq_one_left (by rw [← QuaternionJacquetLanglands.LoweringOperator.rot_add, neg_add_cancel, QuaternionJacquetLanglands.LoweringOperator.rot_zero])).symm
theorem HasWeightType.left {m k : ℤ} {f : RealGL2 → ℂ} (h : HasWeightType₂ m k f) (θ : ℝ) (g : RealGL2) :
    f ((rot θ)⁻¹ * g) = cexp (m * θ * I) * f g := by
  have := h.wt (-θ) 0 g
  rw [QuaternionJacquetLanglands.LoweringOperator.rot_zero, mul_one, ← rot_inv] at this
  rw [this]; congr 2; push_cast; ring
section main
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] {m : CompatibleHaarMeasures F} [IsTwoSidedHaarMeasure m.μ]
  {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ) [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)]
  (hc : ∀ w : RP F, Continuous (jR (ι := Fin 2) w))
abbrev J (φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)) : (LC (AdelicUnipotentRadicals F 2) hD).E := EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) φ
abbrev RealPlaceOperator (w : RP F) (a : RealGL2 → ℂ) : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E :=
  Op ((LC (AdelicUnipotentRadicals F 2) hD).comp (jR w) (hc w)) (m.mw w) a
theorem J_inj {φ ψ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} (h : J hD φ = J hD ψ) : φ = ψ :=
  EisensteinContinuation.N.hilbertEmbedding_injective (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) hD h
theorem J_zero {φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} (h : J hD φ = 0) : φ.1 = 0 := by
  have : φ = 0 := J_inj hD (h.trans (map_zero _).symm)
  rw [this]; rfl
theorem rat_mem (γ) : rationalToAdelicGL₄ F (Fin 2) γ ∈ ΓA F := Subgroup.mem_sup_left ⟨γ, rfl⟩
theorem cc_int {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] {ν : Measure G} [IsFiniteMeasureOnCompacts ν] {a : G → ℂ} (h : IsContinuousCompactSupport₈ a) : Integrable a ν :=
  h.1.integrable_of_hasCompactSupport h.2
theorem exists_bounded_realPlaceOperator_eq (hf : m.μ D < ⊤) (w : RP F) {a : RealGL2 → ℂ} (ha : IsContinuousCompactSupport₈ a) (φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)) {C : ℝ}
    (hC : ∀ x, ‖φ.1 x‖ ≤ C) : ∃ Z : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2), Z.1 = cj (m.mw w) (jR w) a φ.1 ∧
      RealPlaceOperator hD hc w a (J hD φ) = J hD Z ∧ ∃ C', ∀ x, ‖Z.1 x‖ ≤ C' := by
  have ia : Integrable a (m.mw w) := cc_int ha
  obtain ⟨h1, h2⟩ := conv_mem hD hf (jR w) (hc w) ia φ hC
  exact ⟨⟨_, h1⟩, rfl, operator_cuspidal_eq_convolutionAlongHom hD (jR w) (hc w) ia φ h1, _, h2⟩
theorem exists_cuspidal_convolution_bounded (hf : m.μ D < ⊤) {a : AdelicGL2₂ F → ℂ} (ha : Integrable a m.μ) (φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)) {C : ℝ}
    (hC : ∀ x, ‖φ.1 x‖ ≤ C) : ∃ Z : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2), Z.1 = cj m.μ (MonoidHom.id _) a φ.1 ∧
      Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ a (J hD φ) = J hD Z ∧ ∃ C', ∀ x, ‖Z.1 x‖ ≤ C' := by
  obtain ⟨h1, h2⟩ := conv_mem hD hf (MonoidHom.id _) continuous_id ha φ hC
  exact ⟨⟨_, h1⟩, rfl, operator_cuspidal_eq_convolutionAlongHom hD (MonoidHom.id _) continuous_id ha φ h1, _, h2⟩
include hc in
theorem zsm (hC : ConvolutionDerivative) (w : RP F) {a : RealGL2 → ℂ} (sa : AutomorphicRepresentationsGL.SmoothG a) (ca : HasCompactSupport a) {φ : AdelicGL2₂ F → ℂ}
    (cφ : Continuous φ) (y : AdelicGL2₂ F) :
    AutomorphicRepresentationsGL.SmoothG (fun x => cj (m.mw w) (jR w) a φ (y * jR w x)) ∧
    ∀ c x, dS (MonoidHom.id _) c (fun x => cj (m.mw w) (jR w) a φ (y * jR w x)) x =
      cj (m.mw w) (jR w) (dL c a) φ (y * jR w x) := by
  have cψ : Continuous fun g => φ (y * jR w g) := cφ.comp (continuous_const.mul (hc w))
  have e : ∀ b : RealGL2 → ℂ, (fun x => cj (m.mw w) (jR w) b φ (y * jR w x)) =
      fun x => ∫ g, b g * (fun g => φ (y * jR w g)) (x * g) ∂m.mw w := fun b => funext fun x => by
    simp only [cj, map_mul, mul_assoc]
  refine ⟨?_, fun c x => ?_⟩
  · rw [e]; exact (hC _ (m.hw w).1 a _ sa ca cψ).1
  · rw [e a, dS_integral_right_translate hC (m.hw w).1 sa ca cψ]
    exact (congrFun (e (dL c a)) x).symm
theorem op_star_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (π : LocalHarmonicAnalysis.UnitaryContinuousRep G) {b b' : G → ℂ} (hb : Integrable b ν)
    (hb' : Integrable b' ν) (h : cv ν (adj b) b = cv ν (adj b') b') (x : π.E) (h0 : Op π ν b x = 0) : Op π ν b' x = 0 := by
  have e : ∀ {b : G → ℂ}, Integrable b ν → ⟪Op π ν b x, Op π ν b x⟫_ℂ = ⟪x, Op π ν (cv ν (adj b) b) x⟫_ℂ := fun hb => by
    rw [SimpleTraceFormula.SimpleTraceFormulaKernel.integratedOperator_convolution π (SimpleTraceFormula.SimpleTraceFormulaKernel.adj_int hb) hb, SimpleTraceFormula.SimpleTraceFormulaKernel.Op_adj π hb, ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  have := e hb'
  rw [← h, ← e hb, h0, inner_zero_left] at this
  exact inner_self_eq_zero.1 this
theorem cc_dLm (hCh : ChainRelation) {e : Bool → RealGL2 → ℂ} (hE : SmP e) : IsContinuousCompactSupport₈ (dL (-1) (e false)) := by
  have ch := hCh e hE
  have cp : IsContinuousCompactSupport₈ (dL 1 (e false)) := ch.1.cc
  have ef : dL (-1) (e false) = dL 1 (e false) ∘ (Homeomorph.mulLeft eta |>.trans (Homeomorph.mulRight eta)) :=
    funext fun g => ch.2.2.2 g
  rw [ef]
  exact ⟨cp.1.comp (Homeomorph.continuous _), cp.2.comp_homeomorph _⟩
theorem convolutionAlongHom_mul_rot {A : RealGL2 → ℂ} {k : ℤ} (tA : HasWeightType₂ 0 k A) (w : RP F) (φ : AdelicGL2₂ F → ℂ) (y : AdelicGL2₂ F) (g : RealGL2) (θ : ℝ) :
    cj (m.mw w) (jR w) A φ (y * jR w (g * rot θ)) = cj (m.mw w) (jR w) A φ (y * jR w g) := by
  simp only [cj]
  rw [← integral_mul_left_eq_self (fun h => A h * φ (y * jR w g * jR w h)) (rot θ)]
  refine integral_congr_ae (.of_forall fun h => ?_)
  have := tA.wt θ 0 h
  rw [QuaternionJacquetLanglands.LoweringOperator.rot_zero, mul_one] at this
  simp only [this, map_mul, mul_assoc]
  simp
theorem cl1 (hS : RealGL2BasicProperties) (hC : ConvolutionDerivative) (hCh : ChainRelation) (hC2 : ChainRelationConvolution) (hI : UnipotentInvariance) (hJ : SL2InvariantCuspFormVanishing) (hf : m.μ D < ⊤)
    {e : Bool → RealGL2 → ℂ} (hE : SmP e) (w : RP F) (φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)) {C : ℝ} (hb : ∀ x, ‖φ.1 x‖ ≤ C)
    (h0 : RealPlaceOperator hD hc w (dL 1 (e false)) (J hD φ) = 0) : RealPlaceOperator hD hc w (e false) (J hD φ) = 0 := by
  have tA : HasWeightType₂ 0 0 (e false) := hasWeightType_of_isPair₂ hS (hS.2.2.2.2.1 e hE).1 false
  have sA : AutomorphicRepresentationsGL.SmoothG (e false) := (hS.2.2.2.2.1 e hE).2 false
  have cp : IsContinuousCompactSupport₈ (dL 1 (e false)) := (hCh e hE).1.cc
  have cm := cc_dLm hCh hE
  obtain ⟨Z, eZ, oZ, -⟩ := exists_bounded_realPlaceOperator_eq hD hc hf w tA.cc φ hb
  obtain ⟨Zp, eZp, oZp, -⟩ := exists_bounded_realPlaceOperator_eq hD hc hf w cp φ hb
  obtain ⟨Zm, eZm, oZm, -⟩ := exists_bounded_realPlaceOperator_eq hD hc hf w cm φ hb
  have zp : Zp.1 = 0 := J_zero hD (oZp.symm.trans h0)
  have hm : RealPlaceOperator hD hc w (dL (-1) (e false)) (J hD φ) = 0 :=
    op_star_eq _ (cc_int cp) (cc_int cm) ((hC2 _ (m.hw w).1 e e hE hE).2) _ h0
  have zm : Zm.1 = 0 := J_zero hD (oZm.symm.trans hm)
  have key : ∀ y (h : RealGL2), h.val.det = 1 → Z.1 (y * jR w h) = Z.1 y := fun y h hh => by
    have s := zsm (m := m) hc hC w sA tA.cc.2 φ.2.1 y
    have wt0 : Wt (MonoidHom.id _) 0 (fun x => Z.1 (y * jR w x)) := fun g θ => by
      show Z.1 (y * jR w (g * rot θ)) = _ * Z.1 (y * jR w g)
      rw [eZ, convolutionAlongHom_mul_rot (m := m) tA]; simp
    have dp : dS (MonoidHom.id _) 1 (fun x => Z.1 (y * jR w x)) = 0 := by
      funext x; rw [eZ, s.2, ← eZp, zp]; rfl
    have dm : dS (MonoidHom.id _) (-1) (fun x => Z.1 (y * jR w x)) = 0 := by
      funext x; rw [eZ, s.2, ← eZm, zm]; rfl
    have := hI (fun x => Z.1 (y * jR w x)) (by rw [eZ]; exact s.1) wt0 dp dm 1 h hh
    simpa using this
  have z0 : Z.1 = 0 := hJ F Z.1 w Z.2.1 (fun γ g => Z.2.2.1 _ (rat_mem γ) g) Z.2.2.2.2 key
  have : Z = 0 := Subtype.ext z0
  rw [oZ, this]; exact map_zero _
end main
end QuaternionJacquetLanglands.TensorFunctionIntegrals
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula InnerProductSpace
open MeasureTheory Filter Matrix Complex NumberField Topology
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG AdelicUnipotentRadicals Op LC IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.TensorFunctionIntegrals
theorem dS_const_mul {H : Type} [Group H] (j : RealGL2 →* H) (z c : ℂ) (φ : H → ℂ) (g : H) :
    dS j c (fun x => z * φ x) g = z * dS j c φ g := by
  simp only [dS, AutomorphicRepresentationsGL.lieDerivativeAlong, deriv_const_mul_field']
  ring
section ek
variable {F : Type} [Field F] [NumberField F] [LG (FiniteAdelicGL2 F)] {mf : Measure (FiniteAdelicGL2 F)} {K : Subgroup (FiniteAdelicGL2 F)}
theorem doubleCosetIndicator_one₂ (x : FiniteAdelicGL2 F) : doubleCosetIndicator₄ K 1 x = if x ∈ K then 1 else 0 := by
  have : (∃ a ∈ K, ∃ b ∈ K, x = a * 1 * b) ↔ x ∈ K :=
    ⟨fun ⟨a, ha, b, hb, e⟩ => by rw [e, mul_one]; exact K.mul_mem ha hb,
      fun h => ⟨1, K.one_mem, x, h, by simp⟩⟩
  simp only [doubleCosetIndicator₄, this]
theorem normalizedIndicator_locallyConstant_compactSupport (hK : IsCompactOpenSubgroup K) : IsLocallyConstantCompactSupport₂ (eK mf K) := by
  have cl : IsClosed (K : Set (FiniteAdelicGL2 F)) := hK.2.isClosed
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ?_, HasCompactSupport.intro' hK.2 cl fun x hx => ?_⟩
  · by_cases h : x ∈ K
    · exact ⟨K, hK.1, h, fun y hy => by
        simp only [eK, doubleCosetIndicator_one₂, if_pos (show y ∈ K from hy), if_pos h]⟩
    · exact ⟨(K : Set (FiniteAdelicGL2 F))ᶜ, cl.isOpen_compl, h, fun y hy => by
        simp only [eK, doubleCosetIndicator_one₂, if_neg (show y ∉ K from hy), if_neg h]⟩
  · simp [eK, doubleCosetIndicator_one₂, show x ∉ K from hx]
theorem continuousCompactSupport_of_locallyConstant {f : FiniteAdelicGL2 F → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : IsContinuousCompactSupport₈ f := ⟨h.1.continuous, h.2⟩
theorem eK_mul_left_of_mem {k : FiniteAdelicGL2 F} (hk : k ∈ K) (g : FiniteAdelicGL2 F) : eK mf K (k * g) = eK mf K g := by
  simp only [eK, doubleCosetIndicator_one₂, K.mul_mem_cancel_left hk]
end ek
section main
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] {m : CompatibleHaarMeasures F} [IsTwoSidedHaarMeasure m.μ]
  {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ) [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)]
  (hc : ∀ w : RP F, Continuous (jR (ι := Fin 2) w))
theorem rho_eq {φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} {g : AdelicGL2₂ F} {c : ℂ}
    (h : (LC (AdelicUnipotentRadicals F 2) hD).ρ g (J hD φ) = c • J hD φ) (y : AdelicGL2₂ F) : φ.1 (y * g) = c * φ.1 y := by
  have e : J hD (EisensteinContinuation.N.rtL (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) g φ) = J hD (c • φ) := by
    exact (EisensteinContinuation.N.π0_j (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) hD g φ).symm.trans (h.trans (map_smul _ _ _).symm)
  exact congrFun (congrArg Subtype.val (J_inj hD e)) y
theorem rep_eig {T : AdelicGL2₂ F → ℂ} (hT : SimpleTraceFormula.IsSmoothingFunction (AdelicUnipotentRadicals F 2) hD T) {P : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E}
    (hP : IsFixedVectorProjection (LC (AdelicUnipotentRadicals F 2) hD) (Set.range zI) P) {l : ℂ} (hl : l ≠ 0) {x : (LC (AdelicUnipotentRadicals F 2) hD).E}
    (hx : (P * Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ T) x = l • x) :
    P x = x ∧ Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ T x = l • x ∧
      ∃ φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2), J hD φ = x ∧ ∃ C, ∀ y, ‖φ.1 y‖ ≤ C := by
  have comm : P * Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ T = Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ T * P := invariantProjection_comm hP
    (by rintro _ ⟨s, rfl⟩ v; exact op_comm _ hT.1 (realCenter_mul_comm s) v)
    (by rintro _ ⟨s, rfl⟩ v
        rw [← SimpleTraceFormula.SimpleTraceFormulaKernel.Op_adj _ hT.1]; exact op_comm _ (SimpleTraceFormula.SimpleTraceFormulaKernel.adj_int hT.1) (realCenter_mul_comm s) v)
  have h1 : P x = x := by
    have e : P (l • x) = l • x := by rw [← hx]; exact P_idem hP _
    rw [map_smul] at e
    exact smul_right_injective _ hl e
  have h2 : Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ T x = l • x := by
    rw [← hx, comm, ContinuousLinearMap.mul_apply, h1]
  obtain ⟨f, hf, C, hC⟩ := hT.2 x
  refine ⟨h1, h2, l⁻¹ • f, ?_, ‖l⁻¹‖ * C, fun y => ?_⟩
  · show EisensteinContinuation.N.jH _ (l⁻¹ • f) = x
    rw [map_smul, hf, h2, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · show ‖l⁻¹ * f.1 y‖ ≤ _
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)
omit hc in
theorem continuousCompactSupport_update {a : RP F → RealGL2 → ℂ} (ha : ∀ w, IsContinuousCompactSupport₈ (a w)) (w : RP F) {b : RealGL2 → ℂ} (hb : IsContinuousCompactSupport₈ b) (w' : RP F) :
    IsContinuousCompactSupport₈ (Function.update a w b w') := by
  by_cases h : w' = w
  · subst h; simpa using hb
  · simpa [h] using ha w'
include hc in
theorem tensorOperator_update_mul_realPlaceOperator (hPR : TensorFunctionCalculus) {a : RP F → RealGL2 → ℂ} {f : FiniteAdelicGL2 F → ℂ} (ha : ∀ w, IsContinuousCompactSupport₈ (a w)) (hf : IsContinuousCompactSupport₈ f) (w : RP F)
    {b e : RealGL2 → ℂ} (hb : IsContinuousCompactSupport₈ b) (he : IsContinuousCompactSupport₈ e) :
    RealPlaceOperator hD hc w e * Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (Function.update a w b) f) =
      Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (Function.update a w (cv (m.mw w) e b)) f) ∧
    Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (Function.update a w b) f) * RealPlaceOperator hD hc w e =
      Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (Function.update a w (cv (m.mw w) b e)) f) := by
  have := (hPR F m (Function.update a w b) f (continuousCompactSupport_update ha w hb) hf).2.2.2 (LC (AdelicUnipotentRadicals F 2) hD) hc w e he
  simpa only [Function.update_self, Function.update_idem] using And.intro this.1 this.2.1
end main
end QuaternionJacquetLanglands.TensorFunctionIntegrals
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula InnerProductSpace
open MeasureTheory Filter Matrix Complex NumberField Topology
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG AdelicUnipotentRadicals Op LC IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.TensorFunctionIntegrals
theorem continuousCompactSupport_of_smoothPair (hS : RealGL2BasicProperties) {e : Bool → RealGL2 → ℂ} (hE : SmP e) (b : Bool) : IsContinuousCompactSupport₈ (e b) :=
  (hasWeightType_of_isPair₂ hS (hS.2.2.2.2.1 e hE).1 b).cc
theorem sq_cc (hS : RealGL2BasicProperties) {μ : Measure RealGL2} (hμ : μ.IsHaarMeasure) {e : Bool → RealGL2 → ℂ} (hE : SmP e) (b : Bool) :
    IsContinuousCompactSupport₈ (sq μ e b) :=
  (hS.2.2.2.2.2.2.2.2.2 μ hμ _ _ _ _ _ (hasWeightType_of_isPair₂ hS (hS.2.2.2.2.1 e hE).1 b)
    (hasWeightType_of_isPair₂ hS (hS.2.2.2.2.1 e hE).1 b)).cc
section main
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] {m : CompatibleHaarMeasures F} [IsTwoSidedHaarMeasure m.μ]
  {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ) [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)]
  (hc : ∀ w : RP F, Continuous (jR (ι := Fin 2) w)) [LG (FiniteAdelicGL2 F)]
theorem tn_left_invariant (a : RP F → RealGL2 → ℂ) {f : FiniteAdelicGL2 F → ℂ} {k : FiniteAdelicGL2 F} (hk : ∀ g, f (k⁻¹ * g) = f g) :
    (fun x : AdelicGL2₂ F => tn a f ((iF F k)⁻¹ * x)) = tn a f := funext fun x => by
  simp [tn, iF, hk]
theorem weight_two_and_smooth_and_weightShift_eq_zero (hS : RealGL2BasicProperties) (hC : ConvolutionDerivative) (hCh : ChainRelation) (hC2 : ChainRelationConvolution) (hPR : TensorFunctionCalculus) (hf : m.μ D < ⊤)
    {ε : RP F → Bool → RealGL2 → ℂ} (hE : Eps ε) {E : FiniteAdelicGL2 F → ℂ} (hEc : IsContinuousCompactSupport₈ E) {l : ℂ} (hl : l ≠ 0)
    {φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} {C : ℝ} (hb : ∀ y, ‖φ.1 y‖ ≤ C)
    (h2 : Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => sq (m.mw w) (ε w) true) E) (J hD φ) = l • J hD φ)
    (w : RP F) (hst : star (RealPlaceOperator hD hc w (dL 1 (ε w false))) (J hD φ) = 0) :
    (∀ g θ, φ.1 (g * jR w (rot θ)) = cexp (((2 : ℤ) : ℂ) * θ * I) * φ.1 g) ∧
    (∀ g, AutomorphicRepresentationsGL.SmoothG fun h => φ.1 (g * jR w h)) ∧ dS (jR w) (-1) φ.1 = 0 := by
  have hSm := (hE w).1
  have tA2 : HasWeightType₂ 2 2 (ε w true) := hasWeightType_of_isPair₂ hS (hS.2.2.2.2.1 _ hSm).1 true
  have sA2 : AutomorphicRepresentationsGL.SmoothG (ε w true) := (hS.2.2.2.2.1 _ hSm).2 true
  have c2 : IsContinuousCompactSupport₈ (ε w true) := tA2.cc
  have c0 : IsContinuousCompactSupport₈ (ε w false) := continuousCompactSupport_of_smoothPair hS hSm false
  have hca : ∀ w, IsContinuousCompactSupport₈ (sq (m.mw w) (ε w) true) := fun w => sq_cc hS (m.hw w).1 (hE w).1 true
  have cp : IsContinuousCompactSupport₈ (dL 1 (ε w false)) := (hCh _ hSm).1.cc
  have cQ : IsContinuousCompactSupport₈ (adj (dL 1 (ε w false))) := ((hS.2.2.2.2.2.2.2.2.1 _ _ _ (hCh _ hSm).1).1).cc
  have upd : Function.update (fun w => sq (m.mw w) (ε w) true) w (cv (m.mw w) (ε w true) (ε w true)) =
      fun w => sq (m.mw w) (ε w) true := Function.update_eq_self w _
  have y0 : RealPlaceOperator hD hc w (ε w true) (Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ
      (tn (Function.update (fun w => sq (m.mw w) (ε w) true) w (ε w true)) E) (J hD φ)) = l • J hD φ := by
    rw [← ContinuousLinearMap.mul_apply, (tensorOperator_update_mul_realPlaceOperator hD hc hPR hca hEc w c2 c2).1, upd]; exact h2
  have ia : Integrable (tn (Function.update (fun w => sq (m.mw w) (ε w) true) w (ε w true)) E) m.μ :=
    cc_int (hPR F m _ E (continuousCompactSupport_update hca w c2) hEc).1
  obtain ⟨Y, eY, oY, C', hY⟩ := exists_cuspidal_convolution_bounded hD hf ia φ hb
  obtain ⟨W, eW, oW, -⟩ := exists_bounded_realPlaceOperator_eq hD hc hf w c2 Y hY
  have hW : W = l • φ := J_inj hD (by
    rw [← oW, ← oY, y0]; exact (map_smul _ _ _).symm)
  have φe : ∀ y, φ.1 y = l⁻¹ * cj (m.mw w) (jR w) (ε w true) Y.1 y := fun y => by
    have : W.1 y = l * φ.1 y := congrFun (congrArg Subtype.val hW) y
    rw [← eW, this, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
  have sAll := fun y => zsm (m := m) hc hC w sA2 c2.2 Y.2.1 y
  have stq : RealPlaceOperator hD hc w (adj (dL 1 (ε w false))) (J hD φ) = 0 := by
    rw [RealPlaceOperator, SimpleTraceFormula.SimpleTraceFormulaKernel.Op_adj _ (cc_int cp)]; exact hst
  have comm : cv (m.mw w) (adj (dL 1 (ε w false))) (ε w true) =
      cv (m.mw w) (ε w false) (adj (dL 1 (ε w false))) := by
    have := congrArg adj (hC2 _ (m.hw w).1 (ε w) (ε w) hSm hSm).1
    rwa [adjoint_convolution, adjoint_convolution, (hE w).2.1 true, (hE w).2.1 false] at this
  have yq : RealPlaceOperator hD hc w (adj (dL 1 (ε w false))) (J hD Y) = 0 := by
    rw [← oY, ← ContinuousLinearMap.mul_apply, (tensorOperator_update_mul_realPlaceOperator hD hc hPR hca hEc w c2 cQ).1, comm,
      ← (tensorOperator_update_mul_realPlaceOperator hD hc hPR hca hEc w c0 cQ).2, ContinuousLinearMap.mul_apply, stq, map_zero]
  obtain ⟨Zq, eZq, oZq, -⟩ := exists_bounded_realPlaceOperator_eq hD hc hf w cQ Y hY
  have zq : ∀ y, cj (m.mw w) (jR w) (adj (dL 1 (ε w false))) Y.1 y = 0 := fun y => by
    rw [← eZq, J_zero hD (oZq.symm.trans yq)]; rfl
  have qe : ∀ g, dL (-1) (ε w true) g = -adj (dL 1 (ε w false)) g := fun g => by
    have := congrFun (hCh _ hSm).2.2.1 g
    rw [(hE w).2.1 true] at this
    rw [this]; simp
  have z1 : ∀ y, cj (m.mw w) (jR w) (dL (-1) (ε w true)) Y.1 y = 0 := fun y => by
    have := zq y
    simp only [cj] at this ⊢
    simp only [qe, neg_mul, integral_neg, this, neg_zero]
  refine ⟨fun g θ => ?_, fun g => ?_, funext fun g => ?_⟩
  · have L := SimpleTraceFormula.SimpleTraceFormulaKernel.Op_left ((LC (AdelicUnipotentRadicals F 2) hD).comp (jR w) (hc w)) (μ := m.mw w) (cc_int c2) (rot θ)
    have e : (fun x => ε w true ((rot θ)⁻¹ * x)) = fun x => cexp (((2 : ℤ) : ℂ) * θ * I) * ε w true x :=
      funext (HasWeightType.left tA2 θ)
    rw [e, Op_smul _ (cc_int c2)] at L
    have L1 := DFunLike.congr_fun L (Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ
      (tn (Function.update (fun w => sq (m.mw w) (ε w) true) w (ε w true)) E) (J hD φ))
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply] at L1
    have L2 : cexp (((2 : ℤ) : ℂ) * θ * I) • (l • J hD φ) = (LC (AdelicUnipotentRadicals F 2) hD).ρ (jR w (rot θ)) (l • J hD φ) := by
      rw [← y0]; exact L1
    rw [map_smul, smul_comm] at L2
    exact rho_eq hD (smul_right_injective _ hl L2).symm g
  · have : (fun h => φ.1 (g * jR w h)) = fun h => l⁻¹ * cj (m.mw w) (jR w) (ε w true) Y.1 (g * jR w h) :=
      funext fun h => φe _
    rw [this]; exact smoothG_const_mul _ (sAll g).1
  · have e1 := dS_id_comp_mul_jR φ.1 w (-1) g 1
    rw [map_one, mul_one] at e1
    have : (fun h => φ.1 (g * jR w h)) = fun h => l⁻¹ * cj (m.mw w) (jR w) (ε w true) Y.1 (g * jR w h) :=
      funext fun h => φe _
    rw [← e1, this, dS_const_mul, (sAll g).2, z1]; simp
theorem cl2 (hS : RealGL2BasicProperties) (hC : ConvolutionDerivative) (hCh : ChainRelation) (hC2 : ChainRelationConvolution) (hPR : TensorFunctionCalculus) (hf : m.μ D < ⊤)
    {ε : RP F → Bool → RealGL2 → ℂ} (hE : Eps ε) {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K)
    {P : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E} (hP : IsFixedVectorProjection (LC (AdelicUnipotentRadicals F 2) hD) (Set.range zI) P)
    (hsm : SimpleTraceFormula.IsSmoothingFunction (AdelicUnipotentRadicals F 2) hD (tn (fun w => sq (m.mw w) (ε w) true) (eK m.mf K))) {l : ℂ} (hl : l ≠ 0)
    {x : (LC (AdelicUnipotentRadicals F 2) hD).E}
    (hx : (P * Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => sq (m.mw w) (ε w) true) (eK m.mf K))) x = l • x)
    (hst : ∀ w, star (RealPlaceOperator hD hc w (dL 1 (ε w false))) x = 0) :
    ∃ φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2), φ.1 ∈ HolomorphicFormsOfLevel K ∧ x = J hD φ := by
  obtain ⟨h1, h2, φ, rfl, C, hb⟩ := rep_eig hD hsm hP hl hx
  have hw := fun w => weight_two_and_smooth_and_weightShift_eq_zero hD hc hS hC hCh hC2 hPR hf hE (continuousCompactSupport_of_locallyConstant (normalizedIndicator_locallyConstant_compactSupport (mf := m.mf) hK)) hl hb h2 w (hst w)
  have cen : ∀ s g, φ.1 (zI s * g) = φ.1 g := fun s g => by
    have e : (LC (AdelicUnipotentRadicals F 2) hD).ρ (zI s) (J hD φ) = (1 : ℂ) • J hD φ := by
      rw [one_smul]
      have := hP.2.1 (J hD φ) (zI s) ⟨s, rfl⟩
      rwa [h1] at this
    rw [realCenter_mul_comm, rho_eq hD e g, one_mul]
  have kin : ∀ k ∈ K, ∀ g, φ.1 (g * iF F k) = φ.1 g := fun k hk g => by
    have hT := hsm.1
    have L := SimpleTraceFormula.SimpleTraceFormulaKernel.Op_left (LC (AdelicUnipotentRadicals F 2) hD) hT (iF F k)
    rw [tn_left_invariant _ fun g => eK_mul_left_of_mem (K.inv_mem hk) g] at L
    have L1 := DFunLike.congr_fun L (J hD φ)
    simp only [ContinuousLinearMap.mul_apply, h2] at L1
    have L2 : l • J hD φ = l • (LC (AdelicUnipotentRadicals F 2) hD).ρ (iF F k) (J hD φ) :=
      L1.trans (map_smul ((LC (AdelicUnipotentRadicals F 2) hD).ρ (iF F k)) l (J hD φ))
    have e := smul_right_injective _ hl L2
    have e' : (LC (AdelicUnipotentRadicals F 2) hD).ρ (iF F k) (J hD φ) = (1 : ℂ) • J hD φ := by rw [one_smul]; exact e.symm
    rw [rho_eq hD e' g, one_mul]
  refine ⟨φ, Submodule.subset_span ⟨⟨φ.2.1, fun γ g => φ.2.2.1 _ (rat_mem γ) g, cen, ⟨C, hb⟩, φ.2.2.2.2,
    fun w g θ => (hw w).1 g θ, fun w g => (hw w).2.1 g, fun w => (hw w).2.2⟩, kin⟩, rfl⟩
end main
end QuaternionJacquetLanglands.TensorFunctionIntegrals
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula InnerProductSpace
open MeasureTheory Filter Matrix Complex NumberField Topology
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG AdelicUnipotentRadicals Op LC IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.TensorFunctionIntegrals
section main
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] {m : CompatibleHaarMeasures F} [IsTwoSidedHaarMeasure m.μ]
  {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ) [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)]
  (hc : ∀ w : RP F, Continuous (jR (ι := Fin 2) w))
theorem subsingleton_complexPlaces_GL2 : Subsingleton (CP F → GL (Fin 2) ℂ) := by
  have : IsEmpty (CP F) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)⟩
  infer_instance
theorem scalar_eq_realCenter_const (t : ℝ) : AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) = (zI (fun _ => 2 * t) : AdelicGL2₂ F) := by
  have := subsingleton_complexPlaces_GL2 (F := F)
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (Subsingleton.elim _ _)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, zI, dg]
  · simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, zI]
variable {φ : AdelicGL2₂ F → ℂ}
theorem hol_gam (h : Hol φ) : ∀ γ ∈ ΓA F, ∀ g, φ (γ * g) = φ g := by
  let S : Subgroup (AdelicGL2₂ F) :=
    { carrier := {γ | ∀ g, φ (γ * g) = φ g}
      mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
      one_mem' := fun g => by rw [one_mul]
      inv_mem' := fun {a} ha g => by rw [← ha, mul_inv_cancel_left] }
  have : ΓA F ≤ S := sup_le (by rintro _ ⟨γ, rfl⟩; exact h.inv γ) (Subgroup.zpowers_le.2 fun g => by
    rw [scalar_eq_realCenter_const]; exact h.cen _ g)
  exact fun γ hγ => this hγ
theorem hol_mem (h : Hol φ) (hf : m.μ D < ⊤) : φ ∈ LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) := by
  obtain ⟨C, hC⟩ := h.bdd
  have : IsFiniteMeasure (m.μ.restrict D) := ⟨by simpa using hf⟩
  exact ⟨h.cont, hol_gam h, MemLp.of_bound h.cont.aestronglyMeasurable C (.of_forall hC), h.cusp⟩
theorem cl3 (hf : m.μ D < ⊤) {K : Subgroup (FiniteAdelicGL2 F)} (h : φ ∈ HolomorphicFormsOfLevel K) :
    Hol φ ∧ (∀ k ∈ K, ∀ g, φ (g * iF F k) = φ g) ∧ φ ∈ LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) := by
  have h1 : Hol φ := (Submodule.span_le.2 (fun φ h => h.1) : HolomorphicFormsOfLevel K ≤ HolomorphicFormSubmodule F) h
  refine ⟨h1, ?_, hol_mem h1 hf⟩
  clear h1
  induction h using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => intro k _ g; rfl
  | add x y _ _ hx hy =>
    intro k hk g
    simp only [Pi.add_apply, hx k hk g, hy k hk g]
  | smul c x _ hx =>
    intro k hk g
    simp only [Pi.smul_apply, hx k hk g]
theorem centerFixedProjection_apply_of_holomorphic {P : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E} (hP : IsFixedVectorProjection (LC (AdelicUnipotentRadicals F 2) hD) (Set.range zI) P)
    {φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} (hh : Hol φ.1) : P (J hD φ) = J hD φ := by
  refine hP.2.2 _ ?_
  rintro _ ⟨s, rfl⟩
  refine (EisensteinContinuation.N.π0_j (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) hD (zI s) φ).trans (congrArg (J hD) (Subtype.ext (funext fun g => ?_)))
  show φ.1 (g * zI s) = φ.1 g
  rw [← realCenter_mul_comm, hh.cen]
theorem star_realPlaceOperator_apply_holomorphic_eq_zero (hS : RealGL2BasicProperties) (hC : ConvolutionDerivative) (hCh : ChainRelation) (hH : WeightTwoKilledByLowering) (hf : m.μ D < ⊤) {e : Bool → RealGL2 → ℂ} (hE : SmP e)
    (hadj : adj (e true) = e true) (w : RP F) {φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} (hh : Hol φ.1) :
    star (RealPlaceOperator hD hc w (dL 1 (e false))) (J hD φ) = 0 := by
  obtain ⟨C, hb⟩ := hh.bdd
  have cp : IsContinuousCompactSupport₈ (dL 1 (e false)) := (hCh _ hE).1.cc
  have cQ : IsContinuousCompactSupport₈ (adj (dL 1 (e false))) := ((hS.2.2.2.2.2.2.2.2.1 _ _ _ (hCh _ hE).1).1).cc
  have t2 : HasWeightType₂ 2 2 (e true) := hasWeightType_of_isPair₂ hS (hS.2.2.2.2.1 _ hE).1 true
  have s2 : AutomorphicRepresentationsGL.SmoothG (e true) := (hS.2.2.2.2.1 _ hE).2 true
  rw [RealPlaceOperator, ← SimpleTraceFormula.SimpleTraceFormulaKernel.Op_adj _ (cc_int cp)]
  obtain ⟨Z, eZ, oZ, -⟩ := exists_bounded_realPlaceOperator_eq hD hc hf w cQ φ hb
  refine oZ.trans ?_
  have qe : ∀ g, adj (dL 1 (e false)) g = -dL (-1) (e true) g := fun g => by
    have := congrFun (hCh _ hE).2.2.1 g
    rw [hadj] at this
    rw [this]; rfl
  have z0 : ∀ y, cj (m.mw w) (jR w) (dL (-1) (e true)) φ.1 y = 0 := fun y => by
    have s := (zsm (m := m) hc hC w s2 t2.cc.2 φ.2.1 y).2 (-1) 1
    have e1 : (fun x => cj (m.mw w) (jR w) (e true) φ.1 (y * jR w x)) =
        fun x => (m.κ w / (2 * Real.pi) * ∫ s, mass (e false) s) * φ.1 (y * jR w x) := funext fun x =>
      hol_place hH hh w _ (m.hw w).1 (m.hw w).2.2 (hS.2.2.2.2.1 _ hE).1
    rw [e1, dS_const_mul, dS_id_comp_mul_jR, map_one, mul_one, congrFun (hh.hol w) y] at s
    simpa using s.symm
  have : Z.1 = 0 := funext fun y => by
    rw [eZ]
    have := z0 y
    simp only [cj] at this ⊢
    simp only [qe, neg_mul, integral_neg, this, neg_zero]
    rfl
  have : Z = 0 := Subtype.ext this
  rw [this]; exact map_zero _
end main
end QuaternionJacquetLanglands.TensorFunctionIntegrals
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula InnerProductSpace
open MeasureTheory Filter Matrix Complex NumberField Topology
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG AdelicUnipotentRadicals Op LC IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.TensorFunctionIntegrals
section main
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] {m : CompatibleHaarMeasures F} [IsTwoSidedHaarMeasure m.μ]
  {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ) [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] [LG (FiniteAdelicGL2 F)]
set_option maxHeartbeats 800000 in
theorem fubini_integral_tensor_mul_holomorphic (hH : WeightTwoKilledByLowering) (hS : RealGL2BasicProperties) {φ : AdelicGL2₂ F → ℂ} (h : Hol φ) {t : RP F → Bool → RealGL2 → ℂ} (ht : ∀ w, IsPair (t w))
    {f : FiniteAdelicGL2 F → ℂ} (hfc : IsContinuousCompactSupport₈ f) (y : AdelicGL2₂ F) :
    ∫ g, tn (fun w => t w true) f g * φ (y * g) ∂m.μ =
      (∏ w, ∫ s, mt (m.κ w) (t w) s) * ∫ k, f k * φ (y * iF F k) ∂m.mf := by
  have hf' := m.hf
  have scF : SecondCountableTopology (FiniteAdelicGL2 F) := (inferInstance : LG (FiniteAdelicGL2 F)).toSecondCountableTopology
  have bF : BorelSpace (FiniteAdelicGL2 F) := (inferInstance : LG (FiniteAdelicGL2 F)).toBorelSpace
  have scR : SecondCountableTopology RealGL2 := (inferInstance : LG RealGL2).toSecondCountableTopology
  have bR : BorelSpace RealGL2 := (inferInstance : LG RealGL2).toBorelSpace
  have bP : BorelSpace (RP F → RealGL2) := Pi.borelSpace
  have scE : SecondCountableTopologyEither (RP F → RealGL2) (FiniteAdelicGL2 F) := ⟨Or.inr scF⟩
  have scE' : SecondCountableTopologyEither ((RP F → RealGL2) × FiniteAdelicGL2 F) ℂ := ⟨Or.inr inferInstance⟩
  have bQ : BorelSpace ((RP F → RealGL2) × FiniteAdelicGL2 F) := Prod.borelSpace
  have oQ : OpensMeasurableSpace ((RP F → RealGL2) × FiniteAdelicGL2 F) := BorelSpace.opensMeasurable
  have bH : BorelSpace (AdelicGL2₂ F) := (inferInstance : LG (AdelicGL2₂ F)).toBorelSpace
  have oH : OpensMeasurableSpace (AdelicGL2₂ F) := BorelSpace.opensMeasurable
  have sc : SigmaCompactSpace (FiniteAdelicGL2 F) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have sf : SigmaFinite m.mf := Measure.IsHaarMeasure.sigmaFinite m.mf
  have sf' : SFinite m.mf := instSFiniteOfSigmaFinite
  have sw : ∀ w, SigmaFinite (m.mw w) := fun w => inferInstance
  have sp : SFinite (Measure.pi m.mw) := instSFiniteOfSigmaFinite
  obtain ⟨C, hC⟩ := h.bdd
  have cp := subsingleton_complexPlaces_GL2 (F := F)
  let ι : (RP F → RealGL2) × FiniteAdelicGL2 F → AdelicGL2₂ F := fun q => ((q.1, 1), q.2)
  have cι : Continuous ι := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hi : ∀ g : AdelicGL2₂ F, ι (g.1.1, g.2) = g := fun g => Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl
  let G : (RP F → RealGL2) × FiniteAdelicGL2 F → ℂ := fun q => ((∏ w, t w true (q.1 w)) * f q.2) * φ (y * ι q)
  have ca : ∀ w, IsContinuousCompactSupport₈ (t w true) := fun w => (hasWeightType_of_isPair₂ hS (ht w) true).cc
  have cA : Continuous fun q : (RP F → RealGL2) × FiniteAdelicGL2 F => (∏ w, t w true (q.1 w)) * f q.2 :=
    (continuous_finset_prod _ fun w _ => (ca w).1.comp ((continuous_apply w).comp continuous_fst)).mul
      (hfc.1.comp continuous_snd)
  have cG : Continuous G := cA.mul (h.cont.comp (continuous_const.mul cι))
  have mp : Measurable (fun g : AdelicGL2₂ F => (g.1.1, g.2)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).measurable
  have e1 : ∫ g, tn (fun w => t w true) f g * φ (y * g) ∂m.μ = ∫ q, G q ∂((Measure.pi m.mw).prod m.mf) := by
    rw [← m.pr, integral_map mp.aemeasurable cG.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [G, tn, hi]
  have I : Integrable (fun q : (RP F → RealGL2) × FiniteAdelicGL2 F => (∏ w, t w true (q.1 w)) * f q.2)
      ((Measure.pi m.mw).prod m.mf) :=
    Integrable.mul_prod (f := fun u : RP F → RealGL2 => ∏ w, t w true (u w))
      (Integrable.fintype_prod (f := fun w => t w true) fun w => cc_int (ca w)) (cc_int hfc)
  have I2 : Integrable G ((Measure.pi m.mw).prod m.mf) :=
    (I.norm.mul_const C).mono' cG.aestronglyMeasurable (.of_forall fun q => by
      simp only [G]; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  rw [e1, integral_prod_symm _ I2]
  have hy : ∀ (k : FiniteAdelicGL2 F) (w : RP F) (g : RP F → RealGL2), ∫ x, t w true x * φ (y * ι (Function.update g w x, k)) ∂m.mw w =
      (∫ s, mt (m.κ w) (t w) s) * φ (y * ι (Function.update g w 1, k)) := fun k w g => by
    have e : ∀ x : RealGL2, ι (Function.update g w x, k) = ι (Function.update g w 1, k) * jR w x := fun x => by
      refine Prod.ext (Prod.ext (funext fun w' => ?_) ?_) ?_
      · by_cases hw : w' = w
        · subst hw; simp [ι, jR]
        · simp [ι, jR, hw]
      · simp [ι, jR]
      · simp [ι, jR]
    calc _ = ∫ x, t w true x * φ ((y * ι (Function.update g w 1, k)) * jR w x) ∂m.mw w :=
          integral_congr_ae (.of_forall fun x => by simp only [mul_assoc, ← e])
      _ = _ := by
        rw [hol_place hH h w _ (m.hw w).1 (m.hw w).2.2 (ht w)]
        simp only [mt]
        rw [integral_const_mul]
  have e2 : ∀ k : FiniteAdelicGL2 F, ∫ u, G (u, k) ∂Measure.pi m.mw =
      (∏ w, ∫ s, mt (m.κ w) (t w) s) * (f k * φ (y * iF F k)) := fun k => by
    have := pi_all (1 : RealGL2) m.mw (fun w => t w true) (fun w => ∫ s, mt (m.κ w) (t w) s)
      (fun u => φ (y * ι (u, k))) C (fun w => cc_int (ca w))
      (h.cont.comp (continuous_const.mul (cι.comp (continuous_id.prodMk continuous_const))))
      (fun u => hC _) (hy k)
    calc _ = ∫ u, f k * ((∏ w, t w true (u w)) * φ (y * ι (u, k))) ∂Measure.pi m.mw :=
          integral_congr_ae (.of_forall fun u => by simp only [G]; ring)
      _ = f k * ∫ u, (∏ w, t w true (u w)) * φ (y * ι (u, k)) ∂Measure.pi m.mw := integral_const_mul _ _
      _ = _ := by
        rw [this]
        have : ι (fun _ => 1, k) = iF F k := rfl
        rw [this]; ring
  simp only [e2]
  rw [integral_const_mul]
theorem tensorOperator_apply_eq_prod_integral_smul (hH : WeightTwoKilledByLowering) (hS : RealGL2BasicProperties) (hPR : TensorFunctionCalculus) (hf : m.μ D < ⊤) {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K)
    {φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} (hh : Hol φ.1) (hk : ∀ k ∈ K, ∀ g, φ.1 (g * iF F k) = φ.1 g)
    {t : RP F → Bool → RealGL2 → ℂ} {f : FiniteAdelicGL2 F → ℂ} (ht : ∀ w, IsPair (t w)) (hfl : IsLocallyConstantCompactSupport₂ f) (hfb : BiInv K f) :
    ∃ ψ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2), ψ.1 ∈ HolomorphicFormsOfLevel K ∧ (∀ y, ψ.1 y = ∫ h, f h * φ.1 (y * iF F h) ∂m.mf) ∧
      Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => t w true) f) (J hD φ) =
        (∏ w, ∫ s, mt (m.κ w) (t w) s) • J hD ψ := by
  have hf' := m.hf
  obtain ⟨sK, hs⟩ := coset_sum m.mf K hK.1 hK.2 f hfl.2 (fun k hk g => (hfb k hk g).2)
  have e0 : (fun y => ∫ h, f h * φ.1 (y * iF F h) ∂m.mf) =
      ((m.mf.real K : ℝ) : ℂ) • ∑ h ∈ sK, f h • SymplecticTransfer.rt (iF F h) φ.1 := funext fun y => by
    rw [hs (fun h => φ.1 (y * iF F h)) fun k hk' g => by rw [map_mul, ← mul_assoc, hk k hk']]
    simp [Finset.sum_apply, SymplecticTransfer.rt]
  have hol : Hol fun y => ∫ h, f h * φ.1 (y * iF F h) ∂m.mf := by
    rw [e0]
    exact (HolomorphicFormSubmodule F).smul_mem _ ((HolomorphicFormSubmodule F).sum_mem fun h _ => (HolomorphicFormSubmodule F).smul_mem _ (hh.rt h))
  have kin : ∀ k ∈ K, ∀ g, (fun y => ∫ h, f h * φ.1 (y * iF F h) ∂m.mf) (g * iF F k) =
      (fun y => ∫ h, f h * φ.1 (y * iF F h) ∂m.mf) g := fun k hk' g => by
    show ∫ h, f h * φ.1 (g * iF F k * iF F h) ∂m.mf = ∫ h, f h * φ.1 (g * iF F h) ∂m.mf
    rw [← integral_mul_left_eq_self (fun h => f h * φ.1 (g * iF F h)) k]
    refine integral_congr_ae (.of_forall fun h => ?_)
    simp only [map_mul, mul_assoc, (hfb k hk' h).1]
  have mem := hol_mem (m := m) (D := D) hol hf
  have ca : ∀ w, IsContinuousCompactSupport₈ (t w true) := fun w => (hasWeightType_of_isPair₂ hS (ht w) true).cc
  have hc2 := (hPR F m (fun w => t w true) f ca (continuousCompactSupport_of_locallyConstant hfl)).1
  obtain ⟨C, hb⟩ := hh.bdd
  obtain ⟨Z, eZ, oZ, -⟩ := exists_cuspidal_convolution_bounded hD hf (cc_int hc2) φ hb
  have hZ : Z = (∏ w, ∫ s, mt (m.κ w) (t w) s) • ⟨_, mem⟩ := Subtype.ext (funext fun y => by
    rw [eZ]; exact fubini_integral_tensor_mul_holomorphic hH hS hh ht (continuousCompactSupport_of_locallyConstant hfl) y)
  exact ⟨⟨_, mem⟩, Submodule.subset_span ⟨hol, kin⟩, fun _ => rfl, by rw [oZ, hZ]; exact map_smul _ _ _⟩
end main
end QuaternionJacquetLanglands.TensorFunctionIntegrals
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula InnerProductSpace
open MeasureTheory Filter Matrix Complex NumberField Topology
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG AdelicUnipotentRadicals Op LC IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.TensorFunctionIntegrals
theorem hvec (hT : SimpleTraceFormula.AdelicGroupProperties) (hS : RealGL2BasicProperties) (hPR : TensorFunctionCalculus) (hSM : TensorSmoothing) (hJ : SL2InvariantCuspFormVanishing) (hH : WeightTwoKilledByLowering) (hCh : ChainRelation)
    (hC2 : ChainRelationConvolution) (hC : ConvolutionDerivative) (hI : UnipotentInvariance) : CuspidalHolomorphicVectors := by
  intro F _ _ _ _ _ m _ D hD _ _ hc ε K P hE hK hP π S e
  have sf := hT F 2
  have hf : m.μ D < ⊤ := (sf.fd (by norm_num) _ (Real.log_pos (by norm_num)) m.μ m.hμ).2 D hD
  have : LG (FiniteAdelicGL2 F) := sf.lgF
  have hsm : ∀ b : RP F → Bool, SimpleTraceFormula.IsSmoothingFunction (AdelicUnipotentRadicals F 2) hD (tn (fun w => sq (m.mw w) (ε w) (b w)) (eK m.mf K)) := fun b =>
    hSM F m D hD (fun w => ε w (b w)) (fun w => ε w (b w)) _ (fun w =>
      ⟨(hS.2.2.2.2.1 _ (hE w).1).2 (b w), (continuousCompactSupport_of_smoothPair hS (hE w).1 _).2, continuousCompactSupport_of_smoothPair hS (hE w).1 _⟩) (normalizedIndicator_locallyConstant_compactSupport hK)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b w l x hb hl hx h0
    have hx' : (P * Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => sq (m.mw w) (ε w) (b w)) (eK m.mf K))) x = l • x := hx
    obtain ⟨h1, h2, φ, rfl, C, hbd⟩ := rep_eig hD (hsm b) hP hl hx'
    have z := cl1 hD hc hS hC hCh hC2 hI hJ hf (hE w).1 w φ hbd h0
    have hca : ∀ w, IsContinuousCompactSupport₈ (sq (m.mw w) (ε w) (b w)) := fun w => sq_cc hS (m.hw w).1 (hE w).1 _
    have c0 := continuousCompactSupport_of_smoothPair hS (hE w).1 false
    have p := (tensorOperator_update_mul_realPlaceOperator hD hc hPR hca (continuousCompactSupport_of_locallyConstant (normalizedIndicator_locallyConstant_compactSupport (mf := m.mf) hK)) w c0 c0).2
    have upd : Function.update (fun w => sq (m.mw w) (ε w) (b w)) w (cv (m.mw w) (ε w false) (ε w false)) =
        fun w => sq (m.mw w) (ε w) (b w) := by
      have : sq (m.mw w) (ε w) (b w) = cv (m.mw w) (ε w false) (ε w false) := by rw [hb]; rfl
      rw [← this]; exact Function.update_eq_self w _
    rw [upd] at p
    have e0 : l • J hD φ = 0 := by
      rw [← h2, ← p, ContinuousLinearMap.mul_apply, z, map_zero]
    exact (smul_eq_zero.1 e0).resolve_left hl
  · intro l x hl hx hst
    exact cl2 hD hc hS hC hCh hC2 hPR hf hE hK hP (hsm _) hl hx hst
  · intro φ h
    exact cl3 (m := m) (D := D) hf h
  · intro φ h x
    obtain ⟨hh, hk, -⟩ := cl3 (m := m) (D := D) hf h
    exact ⟨centerFixedProjection_apply_of_holomorphic hD hP hh, fun w => star_realPlaceOperator_apply_holomorphic_eq_zero hD hc hS hC hCh hH hf (hE w).1 ((hE w).2.1 true) w hh,
      fun t f ht hfl hfb => tensorOperator_apply_eq_prod_integral_smul hD hH hS hPR hf hK hh hk ht hfl hfb⟩
end QuaternionJacquetLanglands.TensorFunctionIntegrals
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Complex NumberField
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG AdelicUnipotentRadicals Op LC IsLocallyConstantCompactSupport₂ BiInv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR Cusp)
open LocalHarmonicAnalysis (C2S cuspidalL2Space_closed_invariant back fwd)
open EisensteinContinuation.N (jH rtL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.CuspidalHolomorphicConstituents
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] (m : CompatibleHaarMeasures F) [IsTwoSidedHaarMeasure m.μ]
  {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ) [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf]
abbrev LL : LocalHarmonicAnalysis.UnitaryContinuousRep (AdelicGL2₂ F) := LC (AdelicUnipotentRadicals F 2) hD
abbrev CuspFormInclusion : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) →ₗ[ℂ] (LL m hD).E := jH (cuspidalL2Space_closed_invariant hD)
theorem continuous_realPlaceEmbedding₄ (w : RP F) : Continuous (jR (K := F) (ι := Fin 2) w) := by
  have e : ⇑(jR (K := F) (ι := Fin 2) w) =
      fun g : RealGL2 => ((Pi.mulSingle (M := fun _ : RP F => RealGL2) w g, (1 : CP F → GL (Fin 2) ℂ)), (1 : GL (Fin 2) (FiniteAdeles₄ F))) := by
    funext g; simp [jR]
  rw [e]
  exact ((continuous_mulSingle (A := fun _ : RP F => RealGL2) w).prodMk continuous_const).prodMk continuous_const
theorem rho_j (g) (φ) : (LL m hD).ρ g (CuspFormInclusion m hD φ) = CuspFormInclusion m hD (rtL (cuspidalL2Space_closed_invariant hD) g φ) := EisensteinContinuation.N.π0_j _ hD g φ
theorem rho_eig {g} {φ : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} {c : ℂ} (h : ∀ x, φ.1 (x * g) = c * φ.1 x) :
    (LL m hD).ρ g (CuspFormInclusion m hD φ) = c • CuspFormInclusion m hD φ := by
  rw [rho_j, ← map_smul]; exact congrArg _ (Subtype.ext (funext h))
theorem rho_fix {g} {φ : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} :
    (LL m hD).ρ g (CuspFormInclusion m hD φ) = CuspFormInclusion m hD φ ↔ SymplecticTransfer.rt g φ.1 = φ.1 := by
  rw [rho_j, (EisensteinContinuation.N.hilbertEmbedding_injective (cuspidalL2Space_closed_invariant hD) hD).eq_iff, Subtype.ext_iff]; rfl
theorem wt_j {φ : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} (h : Hol φ.1) (w : RP F) (θ : ℝ) :
    (LL m hD).ρ (jR w (rot θ)) (CuspFormInclusion m hD φ) = cexp (2 * θ * I) • CuspFormInclusion m hD φ :=
  rho_eig m hD fun x => by simpa using h.wt w x θ
theorem cen_j {φ : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} (h : Hol φ.1) (s) : (LL m hD).ρ (zI s) (CuspFormInclusion m hD φ) = CuspFormInclusion m hD φ :=
  (rho_fix m hD).2 (funext fun x => by rw [SymplecticTransfer.rt, ← TensorFunctionIntegrals.realCenter_mul_comm, h.cen])
theorem place0 (hS : RealGL2BasicProperties) (hH : WeightTwoKilledByLowering) (hC : ConvolutionDerivative) {ε : Bool → RealGL2 → ℂ} (sε : SmP ε) (mε : ∫ s, mass (ε false) s ≠ 0)
    {φ : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} (hφ : Hol φ.1) (w : RP F) {y : (LL m hD).E}
    (wy : ∀ θ, (LL m hD).ρ (jR w (rot θ)) y = cexp (2 * θ * I) • y) (h0 : ⟪y, CuspFormInclusion m hD φ⟫_ℂ = 0) (h : RealGL2) :
    ⟪y, (LL m hD).ρ (jR w h) (CuspFormInclusion m hD φ)⟫_ℂ = 0 := by
  obtain ⟨hμ, κ0, hp⟩ := m.hw w
  obtain ⟨ip, se⟩ := hS.2.2.2.2.1 ε sε
  have ce : IsContinuousCompactSupport₈ (ε true) := by obtain ⟨G, cG, e⟩ := ip; rw [e]; exact (hS.2.2.2.1 G cG true).cc
  set c : ℂ := m.κ w / (2 * Real.pi) * ∫ s, mass (ε false) s
  have c0 : c ≠ 0 := mul_ne_zero (div_ne_zero (by exact_mod_cast κ0.ne') (by simp [Real.pi_ne_zero])) mε
  have e1 : TensorFunctionIntegrals.cj (m.mw w) (jR w) (ε true) φ.1 = (c • φ).1 := funext fun y => TensorFunctionIntegrals.hol_place hH hφ w y hμ hp ip
  have e2 : TensorFunctionIntegrals.cj (m.mw w) (jR w) (dL (-1) (ε true)) φ.1 = (0 : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)).1 := funext fun y => by
    have := TensorFunctionIntegrals.dS_integral_right_translate hC hμ (se true) ce.2 (ψ := fun h => φ.1 (y * jR w h))
      (hφ.cont.comp (continuous_const.mul (continuous_realPlaceEmbedding₄ w))) (-1) 1
    simp only [one_mul] at this
    refine this.symm.trans ?_
    have e : (fun x : RealGL2 => ∫ g, ε true g * φ.1 (y * jR w (x * g)) ∂m.mw w) =
        fun x => (fun u => c * φ.1 u) (y * jR w x) := funext fun x => by
      simp only [map_mul, ← mul_assoc]; exact congrFun e1 _
    rw [e, TensorFunctionIntegrals.dS_id_comp_mul_jR (fun u => c * φ.1 u), TensorFunctionIntegrals.weightShiftOperator_const_mul, hφ.hol]; simp
  have id : Integrable (dL (-1) (ε true)) (m.mw w) := by
    have i : ∀ X, Integrable (leftLieDerivative X (ε true)) (m.mw w) := fun X =>
      have cc := ((hC _ hμ _ _ (se true) ce.2 (continuous_const (y := 0))).2 X 1).1
      cc.1.integrable_of_hasCompactSupport cc.2
    exact ((i _).add ((i _).const_mul _)).div_const 2
  refine matrixCoeff_eq_zero_of_holomorphic_of_orthogonal hH hC ((LL m hD).comp (jR w) (continuous_realPlaceEmbedding₄ w)) (μ := m.mw w) (se true) ce c0 ?_ ?_ (wt_j m hD hφ w)
    (fun s => ?_) wy h0 h
  · rw [TensorFunctionIntegrals.operator_cuspidal_eq_convolutionAlongHom hD _ _ (ce.1.integrable_of_hasCompactSupport ce.2) φ (e1 ▸ (c • φ).2), ← map_smul]
    exact congrArg _ (Subtype.ext e1)
  · rw [TensorFunctionIntegrals.operator_cuspidal_eq_convolutionAlongHom hD _ _ id φ (e2 ▸ Submodule.zero_mem _), ← map_zero (CuspFormInclusion m hD)]
    exact congrArg _ (Subtype.ext e2)
  · show (LL m hD).ρ (jR w (dg s 0)) _ = _
    rw [TensorFunctionIntegrals.jR_dg_eq_zI]; exact cen_j m hD hφ _
theorem isEmpty_complexPlaces₂ : IsEmpty (CP F) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal w.1)⟩
theorem inner_eq_zero_adelic_of_finiteAdelic (hS : RealGL2BasicProperties) (hH : WeightTwoKilledByLowering) (hC : ConvolutionDerivative) {ε : Bool → RealGL2 → ℂ} (sε : SmP ε) (mε : ∫ s, mass (ε false) s ≠ 0)
    {φ : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)} (hφ : Hol φ.1) {y : (LL m hD).E}
    (wy : ∀ (w : RP F) θ, (LL m hD).ρ (jR w (rot θ)) y = cexp (2 * θ * I) • y)
    (h0 : ∀ g, ⟪y, (LL m hD).ρ (iF F g) (CuspFormInclusion m hD φ)⟫_ℂ = 0) (h : AdelicGL2₂ F) : ⟪y, (LL m hD).ρ h (CuspFormInclusion m hD φ)⟫_ℂ = 0 := by
  have key : ∀ S : Finset (RP F), ∀ a : RP F → RealGL2, (∀ w ∉ S, a w = 1) →
      ⟪y, (LL m hD).ρ ((a, 1), h.2) (CuspFormInclusion m hD φ)⟫_ℂ = 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => intro a ha; obtain rfl : a = 1 := funext fun w => ha w (by simp); exact h0 h.2
    | insert w S hw ih =>
      intro a ha
      let u : AdelicGL2₂ F := ((Function.update a w 1, 1), h.2)
      have e : (((a, 1), h.2) : AdelicGL2₂ F) = u * jR w (a w) := by
        refine Prod.ext (Prod.ext (funext fun w' => ?_) ?_) ?_
        · by_cases c : w' = w
          · subst c; simp [u, jR]
          · simp [u, jR, c]
        · simp [u, jR]
        · simp [u, jR]
      have cm : ∀ k, jR w k * u⁻¹ = u⁻¹ * jR w k := fun k => by
        refine Prod.ext (Prod.ext (funext fun w' => ?_) ?_) ?_
        · by_cases c : w' = w
          · subst c; simp [u, jR]
          · simp [u, jR, c]
        · simp [u, jR]
        · simp [u, jR]
      have ad : ∀ z, ⟪y, (LL m hD).ρ u z⟫_ℂ = ⟪(LL m hD).ρ u⁻¹ y, z⟫_ℂ := fun z => by rw [LocalHarmonicAnalysis.UnitaryContinuousRep.adj, inv_inv]
      rw [e, LocalHarmonicAnalysis.UnitaryContinuousRep.mul, ad]
      refine place0 m hD hS hH hC sε mε hφ w (fun θ => ?_) ?_ _
      · rw [← LocalHarmonicAnalysis.UnitaryContinuousRep.mul, cm, LocalHarmonicAnalysis.UnitaryContinuousRep.mul, wy, map_smul]
      · rw [← ad]
        exact ih _ fun w' hw' => by
          by_cases c : w' = w
          · subst c; simp
          · rw [Function.update_of_ne c]; exact ha w' (by simp [c, hw'])
  have := key Finset.univ h.1.1 (by simp)
  have := isEmpty_complexPlaces₂ (F := F)
  rwa [show h = ((h.1.1, 1), h.2) from Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl]
theorem normalizedIndicator_finiteMeasure_eq_idempotent (K : Subgroup (FiniteAdelicGL2 F)) : eK m.mf K = SimpleTraceFormula.TensorTestFunction.eJ m.mf K := funext fun g => by
  simp [eK, SimpleTraceFormula.TensorTestFunction.eJ, QuaternionSpectralTraces.doubleCosetFunction_one_eq_indicator, div_eq_inv_mul]
theorem biInvariant_normalizedIndicator (K : Subgroup (FiniteAdelicGL2 F)) : BiInv K (eK m.mf K) := fun k hk x => by
  simp only [eK, QuaternionSpectralTraces.doubleCosetFunction_one_eq_indicator, Set.indicator, SetLike.mem_coe, K.mul_mem_cancel_right hk, K.mul_mem_cancel_left hk,
    Pi.one_apply, and_self]
theorem pres (hS : RealGL2BasicProperties) (hV : CuspidalHolomorphicVectors) (hM : AbelMultiplicativity) (hP : PairConvolutionClosed) (hC : ConvolutionDerivative) {ε : Bool → RealGL2 → ℂ} (sε : SmP ε)
    (aε : ∀ b, adj (ε b) = ε b) (mε : ∫ s, mass (ε false) s ≠ 0) {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K)
    (p : (LL m hD).E →L[ℂ] (LL m hD).E) (sa : IsSelfAdjoint p) (hp : ∀ g v, p ((LL m hD).ρ g v) = (LL m hD).ρ g (p v))
    (φ : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)) (hφ : φ.1 ∈ HolomorphicFormsOfLevel K) :
    ∃ ψ : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2), ψ.1 ∈ HolomorphicFormsOfLevel K ∧ p (CuspFormInclusion m hD φ) = CuspFormInclusion m hD ψ := by
  obtain ⟨P, hP'⟩ := exists_isFixedVectorProjection (LL m hD) (Set.range zI)
  obtain ⟨-, v2, v3, v4⟩ := hV F m D hD continuous_realPlaceEmbedding₄ (fun _ => ε) K P (fun _ => ⟨sε, aε, mε⟩) hK hP'
  obtain ⟨ip, se⟩ := hS.2.2.2.2.1 ε sε
  have ty : HasWeightType₂ (kw false) (kw false) (ε false) := by obtain ⟨G, cG, e⟩ := ip; rw [e]; exact hS.2.2.2.1 G cG false
  obtain ⟨-, a2, a3⟩ := v4 φ hφ
  obtain ⟨ψ, -, e1, e2⟩ := a3 (fun w => sq (m.mw w) ε) (eK m.mf K) (fun w => hP _ (m.hw w).1 ε ε ip ip)
    (normalizedIndicator_finiteMeasure_eq_idempotent m K ▸ SimpleTraceFormula.TensorTestFunction.lcc_eJ hK.1 hK.2) (biInvariant_normalizedIndicator m K)
  obtain rfl : ψ = φ := Subtype.ext (funext fun y => by
    have : ∀ h, eK m.mf K h * φ.1 (y * iF F h) = eK m.mf K h * φ.1 y := fun h => by
      by_cases c : eK m.mf K h = 0
      · simp [c]
      · rw [(v3 _ hφ).2.1 h (QuaternionSpectralTraces.mem_of_normalizedIndicator_ne_zero h c)]
    rw [e1]; simp only [this]; rw [integral_mul_const, QuaternionSpectralTraces.integral_normalizedIndicator hK, one_mul])
  have cO : ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (ν : Measure G) [IsTwoSidedHaarMeasure ν]
      (j : G →* AdelicGL2₂ F) (hj : Continuous j) (a : G → ℂ), Commute p (Op ((LL m hD).comp j hj) ν a) := fun ν _ j hj a => by
    by_cases i : Integrable a ν
    · exact SimpleTraceFormula.TensorProductTrace.Op_comm ((LL m hD).comp j hj) i p fun g v => hp _ v
    · rw [Op, dif_neg i]; exact Commute.zero_right _
  refine v2 (∏ w, ∫ s, mt (m.κ w) (sq (m.mw w) ε) s) _ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) ?_ fun w => ?_
  · have k : (m.κ w / (2 * Real.pi) : ℂ) ≠ 0 :=
      div_ne_zero (by exact_mod_cast (m.hw w).2.1.ne') (by simp [Real.pi_ne_zero])
    simp only [mt, sq]
    rw [integral_const_mul, (hM _ (m.hw w).1 _ (m.hw w).2.2 false _ _ ty ty).2.2]
    exact mul_ne_zero k (mul_ne_zero (mul_ne_zero k mε) mε)
  · have c := DFunLike.congr_fun (cO m.μ (MonoidHom.id _) continuous_id
      (tn (fun w => sq (m.mw w) ε true) (eK m.mf K))).eq (CuspFormInclusion m hD ψ)
    refine (congrArg P (c.symm.trans (congrArg p e2))).trans ?_
    rw [map_smul, map_smul, hP'.2.2]
    rintro _ ⟨s, rfl⟩
    rw [← hp, cen_j m hD (v3 _ hφ).1]
  · have c := (cO (m.mw w) (jR w) (continuous_realPlaceEmbedding₄ w) (dL 1 (ε false))).star_star
    rw [sa.star_eq] at c
    exact (DFunLike.congr_fun c.eq (CuspFormInclusion m hD ψ)).symm.trans ((congrArg p (a2 w)).trans (map_zero p))
end QuaternionJacquetLanglands.CuspidalHolomorphicConstituents
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Complex NumberField
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG AdelicUnipotentRadicals Op LC IsLocallyConstantCompactSupport₂ BiInv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR Cusp)
open LocalHarmonicAnalysis (C2S cuspidalL2Space_closed_invariant back fwd)
open EisensteinContinuation.N (jH rtL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.CuspidalHolomorphicConstituents
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] (m : CompatibleHaarMeasures F) [IsTwoSidedHaarMeasure m.μ]
  {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ) [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf]
theorem continuous_finiteEmbedding : Continuous (iF F) := continuous_const.prodMk continuous_id
def HolomorphicLevelDescription (F : Type) [Field F] [NumberField F] : Prop := (∀ φ, φ ∈ SHa F ↔ ∃ K, IsCompactOpenSubgroup K ∧ φ ∈ HolomorphicFormsOfLevel K) ∧
  ∀ (K : Subgroup (FiniteAdelicGL2 F)) φ, IsOpen (K : Set (FiniteAdelicGL2 F)) → (φ ∈ HolomorphicFormsOfLevel K ↔ φ ∈ SHa F ∧ ∀ k ∈ K, SymplecticTransfer.rt (iF F k) φ = φ)
include hD in
theorem holomorphic_and_mem_cuspidalL2_of_mem (hV : CuspidalHolomorphicVectors) (hL : HolomorphicLevelDescription F) {ε : Bool → RealGL2 → ℂ} (sε : SmP ε) (aε : ∀ b, adj (ε b) = ε b)
    (mε : ∫ s, mass (ε false) s ≠ 0) (φ : AdelicGL2₂ F → ℂ) (h : φ ∈ SHa F) : Hol φ ∧ φ ∈ C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) := by
  obtain ⟨K, hK, h⟩ := (hL.1 φ).1 h
  obtain ⟨P, hP'⟩ := exists_isFixedVectorProjection (LL m hD) (Set.range zI)
  have := (hV F m D hD continuous_realPlaceEmbedding₄ (fun _ => ε) K P (fun _ => ⟨sε, aε, mε⟩) hK hP').2.2.1 φ h
  exact ⟨this.1, this.2.2⟩
theorem cyc (hS : RealGL2BasicProperties) (hH : WeightTwoKilledByLowering) (hC : ConvolutionDerivative) (hF : HolomorphicFormsFiniteDimensional) (hL : HolomorphicLevelDescription F) {ε : Bool → RealGL2 → ℂ} (sε : SmP ε)
    (mε : ∫ s, mass (ε false) s ≠ 0) (hm : ∀ φ ∈ SHa F, Hol φ ∧ φ ∈ C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2))
    {W : Submodule ℂ (AdelicGL2₂ F → ℂ)} (le : W ≤ SHa F) (st : Stab W) : ∃ Z, (LL m hD).IsClosedInvariant Z ∧
    back (cuspidalL2Space_closed_invariant hD) Z ⊓ SHa F = W ∧ ∀ Z', (LL m hD).IsClosedInvariant Z' → W ≤ back (cuspidalL2Space_closed_invariant hD) Z' → Z ≤ Z' := by
  let WE : Submodule ℂ (LL m hD).E := (W.comap (C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)).subtype).map (CuspFormInclusion m hD)
  obtain ⟨Z, ci, wz, mn, tot⟩ := gen (LL m hD) WE
  refine ⟨Z, ci, le_antisymm (fun φ hφ => ?_) fun φ hφ => ⟨(LocalHarmonicAnalysis.mem_back _ ⟨φ, (hm φ (le hφ)).2⟩).2 (wz ⟨_, hφ, rfl⟩), le hφ⟩,
    fun Z' c h => mn Z' c (by rintro _ ⟨φ, hφ, rfl⟩; exact (LocalHarmonicAnalysis.mem_back _ φ).1 (h hφ))⟩
  obtain ⟨K, hK, hφK⟩ := (hL.1 φ).1 hφ.2
  have lK : HolomorphicFormsOfLevel K ≤ C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) := fun ψ h => (hm ψ ((hL.1 ψ).2 ⟨K, hK, h⟩)).2
  have := hF F K hK
  have : Module.Finite ℂ ((HolomorphicFormsOfLevel K).comap (C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)).subtype) :=
    Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe lK).symm
  have sW : ∀ g, ∀ x ∈ WE, (LL m hD).ρ (iF F g) x ∈ WE := by
    rintro g _ ⟨ψ, h, rfl⟩
    exact ⟨rtL (cuspidalL2Space_closed_invariant hD) (iF F g) ψ, st g _ h, (rho_j m hD _ _).symm⟩
  let φ' : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) := ⟨φ, lK hφK⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, ho⟩ := dec ((LL m hD).comp (iF F) continuous_finiteEmbedding) WE
    (((HolomorphicFormsOfLevel K).comap (C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)).subtype).map (CuspFormInclusion m hD)) K hK.2 sW (by
      rintro _ ⟨ψ, h, rfl⟩
      obtain ⟨K', hK', h'⟩ := (hL.1 _).1 (le h)
      filter_upwards [hK'.1.mem_nhds K'.one_mem] with k hk
      exact (rho_fix m hD).2 (((hL.2 K' _ hK'.1).1 h').2 k hk)) (by
      rintro _ ⟨ψ, h, rfl⟩ hk
      exact ⟨ψ, (hL.2 K _ hK.1).2 ⟨le h, fun k c => (rho_fix m hD).1 (hk k c)⟩, rfl⟩) (CuspFormInclusion m hD φ')
    fun k c => (rho_fix m hD).2 (((hL.2 K _ hK.1).1 hφK).2 k c)
  have z := tot (CuspFormInclusion m hD φ' - CuspFormInclusion m hD w) (Z.sub_mem ((LocalHarmonicAnalysis.mem_back _ φ').1 hφ.1) (wz ⟨w, hw, rfl⟩)) (by
    rintro g _ ⟨ψ, h, rfl⟩
    refine inner_eq_zero_adelic_of_finiteAdelic m hD hS hH hC sε mε (hm _ (le h)).1 (fun u θ => ?_) (fun k => ?_) g
    · rw [← map_sub]; exact wt_j m hD (hm _ ((SHa F).sub_mem hφ.2 (le hw))).1 u θ
    · exact (Submodule.mem_orthogonal' _ _).1 ho _ (sW k _ ⟨ψ, h, rfl⟩))
  have : φ' = w := EisensteinContinuation.N.hilbertEmbedding_injective (cuspidalL2Space_closed_invariant hD) hD (sub_eq_zero.1 z)
  have e : φ = w.1 := congrArg Subtype.val this
  rw [e]; exact hw
theorem triv_of {π : Cusp F (Fin 2)} {φ} (h : φ ∈ π.1) (h0 : φ ≠ 0) (hφ : Hol φ) : SimpleTraceFormula.Triv (Real.log 2) π := by
  obtain ⟨s, hs⟩ := π.2.1
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  have := isEmpty_complexPlaces₂ (F := F)
  have e : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AdelicGL2₂ F) = zI fun _ => 2 * Real.log 2 := by
    refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (Subsingleton.elim _ _)) (by simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, zI])
    ext i j; fin_cases i <;> fin_cases j <;> simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, zI, dg]
  have := hs φ h (Real.log 2) g
  rw [e, hφ.cen] at this
  exact ⟨s, hs, mul_right_cancel₀ hg (by rw [← this, one_mul])⟩
omit [LG (AdelicGL2₂ F)] [Countable (ΓA F)] [LG RealGL2] [LG (FiniteAdelicGL2 F)] in
theorem holomorphicConstituents_of_localFactors (hS : RealGL2BasicProperties) (hH : WeightTwoKilledByLowering) (hC : ConvolutionDerivative) (hM : AbelMultiplicativity) (hP : PairConvolutionClosed) (hMa : MassConvolution) (hX : CompatibleMeasuresExist) (hV : CuspidalHolomorphicVectors)
    (hSS : HolomorphicFormsSemisimple) (hF : HolomorphicFormsFiniteDimensional) (hG : FlG) (hT : SimpleTraceFormula.AdelicGroupProperties) (hB : SimpleTraceFormula.CuspidalModelComparison) (hLoc : AutomorphicRepresentationsGL.T.LocalComponentsAdmissible) : HolomorphicConstituents := by
  intro F _ _ _
  have T := hT F 2
  have := T.lgA
  have := T.lgF
  have := hS.1
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : Countable (ΓA F) := T.cnt _
  obtain ⟨m, -⟩ := hX F (Measure.haar) inferInstance
  have := T.uhA _ m.hμ
  have := T.uhF _ m.hf
  have := fun w => hS.2.1 _ (m.hw w).1
  obtain ⟨D, hD⟩ := (T.fd two_pos _ l2 _ m.hμ).1
  obtain ⟨s1, s2, s3, -, s5⟩ := hSS F
  have hL : HolomorphicLevelDescription F := ⟨s2, s3⟩
  obtain ⟨ε, sε, aε, mε⟩ : ∃ ε, SmP ε ∧ (∀ b, adj (ε b) = ε b) ∧ ∫ s, mass (ε false) s ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have h := m.hw ⟨w, IsTotallyReal.isReal w⟩
    have z : IsPair (fG 0) := ⟨0, ⟨continuous_const, HasCompactSupport.zero⟩, fun _ => rfl⟩
    exact (hMa _ h.1 _ h.2.2 _ _ z z).2.2.2
  have hm := holomorphic_and_mem_cuspidalL2_of_mem m hD hV hL sε aε mε
  have cy := fun W => cyc m hD hS hH hC hF hL sε mε hm (W := W)
  obtain ⟨b1, -, b3, b4, b5, b6, -⟩ := hB F 2 _ m.μ D hD two_pos l2
  have cr : ∀ π : Cusp F (Fin 2), SimpleTraceFormula.Triv (Real.log 2) π → SymplecticTransfer.ClosedInv (ΓA F) (AdelicUnipotentRadicals F 2) m.μ D π.1 ∧
      back (cuspidalL2Space_closed_invariant hD) (fwd (cuspidalL2Space_closed_invariant hD) π.1) = π.1 := fun π t =>
    have c := ((b1 _).2 ⟨π, rfl, t⟩).1
    ⟨c, LocalHarmonicAnalysis.back_fwd _ c.1 c⟩
  have tr : ∀ π : Cusp F (Fin 2), π.1 ⊓ SHa F ≠ ⊥ → SimpleTraceFormula.Triv (Real.log 2) π := fun π h =>
    let ⟨φ, a, b⟩ := (Submodule.ne_bot_iff _).1 h
    triv_of a.1 b (hm φ a.2).1
  have bb : back (cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals F 2) hD) ⊥ = ⊥ := (Submodule.eq_bot_iff _).2 fun φ h =>
    congrArg Subtype.val (EisensteinContinuation.N.hilbertEmbedding_injective (cuspidalL2Space_closed_invariant hD) hD (((LocalHarmonicAnalysis.mem_back _ ⟨φ, LocalHarmonicAnalysis.back_le _ _ h⟩).1 h).trans (map_zero _).symm))
  have bm : ∀ {Z Z'}, Z ≤ Z' → back (cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals F 2) hD) Z ≤ back (cuspidalL2Space_closed_invariant hD) Z' := fun h =>
    Submodule.map_mono (Submodule.comap_mono h)
  refine ⟨fun τ ⟨t1, t2, t3, t4⟩ => ?_, fun π h => ?_, fun π π' h e => ?_⟩
  · obtain ⟨Z, ci, eZ, mn⟩ := cy τ t1 t3
    obtain ⟨Z', le, ir⟩ := b5 Z ci (by rintro rfl; rw [bb, bot_inf_eq] at eZ; exact t2 eZ.symm)
    obtain ⟨π, t, e⟩ := (b3 Z').1 ir
    have eπ : back (cuspidalL2Space_closed_invariant hD) Z' = π.1 := e ▸ (cr π t).2
    have le' : π.1 ⊓ SHa F ≤ τ := by rw [← eπ, ← eZ]; exact inf_le_inf_right _ (bm le)
    refine ⟨π, ((t4 _ le' fun g φ h => ⟨(cr π t).1.2.1 _ _ h.1, s1 g φ h.2⟩).resolve_left fun z => ir.2.1 ?_).symm⟩
    have := ir.1.hop
    have : Z ≤ Z'ᗮ := mn _ ir.1.orth fun φ hφ => by
      obtain ⟨K, hK, hφK⟩ := (s2 φ).1 (t1 hφ)
      obtain ⟨ψ, a, b⟩ := pres m hD hS hV hM hP hC sε aε mε hK Z'.starProjection (isSelfAdjoint_starProjection _)
        ir.1.proj ⟨φ, (hm φ (t1 hφ)).2⟩ hφK
      have : ψ.1 ∈ π.1 ⊓ SHa F := ⟨eπ ▸ (LocalHarmonicAnalysis.mem_back _ ψ).2 (by
        have := Z'.starProjection_apply_mem (CuspFormInclusion m hD ⟨φ, (hm φ (t1 hφ)).2⟩)
        rwa [b] at this), (s2 _).2 ⟨K, hK, a⟩⟩
      rw [z] at this
      obtain rfl : ψ = 0 := Subtype.ext this
      rw [map_zero] at b
      exact (LocalHarmonicAnalysis.mem_back _ ⟨φ, (hm φ (t1 hφ)).2⟩).2 ((Submodule.starProjection_apply_eq_zero_iff _).1 b)
    exact (Submodule.eq_bot_iff _).2 fun x hx => inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 (this (le hx)) x hx)
  · have t := tr π h
    have ir := (b3 _).2 ⟨π, t, rfl⟩
    have c : ConstH (π.1 ⊓ SHa F) := ⟨inf_le_right, h, fun g φ h => ⟨(cr π t).1.2.1 _ _ h.1, s1 g φ h.2⟩,
      fun W le st => by
        obtain ⟨Z, ci, eZ, mn⟩ := cy W (le.trans inf_le_right) st
        rcases ir.2.2 Z (mn _ ir.1 (by rw [(cr π t).2]; exact le.trans inf_le_left)) ci with z | z
        · left; rw [← eZ, z, bb, bot_inf_eq]
        · right; rw [← eZ, z, (cr π t).2]⟩
    refine ⟨c, fun v => ⟨(hLoc F 2 π v).1.1, ?_⟩⟩
    obtain ⟨ρ, j, ji, jr, je, g, ad⟩ := s5 _ c
    obtain ⟨⟨r, hr, -⟩, -⟩ := hG F ρ g ad
    obtain ⟨gr, i, i0, ie⟩ := hr v
    have n0 : j ∘ₗ i ≠ 0 := fun z => i0 (LinearMap.ext fun y => ji ((DFunLike.congr_fun z y).trans (map_zero j).symm))
    have mj : ∀ y, j y ∈ π.1 ⊓ SHa F := fun y => jr ▸ LinearMap.mem_range_self j y
    obtain ⟨e, he⟩ := AutomorphicRepresentationsGL.Loc.RIso.symm ((hLoc F 2 π v).2.2.1 (r v) ⟨gr, j ∘ₗ i, n0, fun y => (mj _).1, fun g y => by
      simp only [LinearMap.comp_apply, ie, je]; rfl⟩)
    refine ⟨(j ∘ₗ i) ∘ₗ e.toLinearMap, fun z => n0 (LinearMap.ext fun y => ?_), fun y => mj _, fun g y => ?_⟩
    · simpa using DFunLike.congr_fun z (e.symm y)
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, ie, je]; rfl
  · have t := tr π h
    have t' := tr π' (e ▸ h)
    refine b4 π π' t t' (by_contra fun n => ?_)
    have o := b6 _ _ ((b3 _).2 ⟨π, t, rfl⟩) ((b3 _).2 ⟨π', t', rfl⟩) n
    obtain ⟨φ, a, b⟩ := (Submodule.ne_bot_iff _).1 h
    let φ' : C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) := ⟨φ, (hm φ a.2).2⟩
    have x := (LocalHarmonicAnalysis.mem_back _ φ').1 ((cr π t).2.ge a.1)
    have x' := (LocalHarmonicAnalysis.mem_back _ φ').1 ((cr π' t').2.ge (e.le a).1)
    exact b (congrArg Subtype.val (EisensteinContinuation.N.hilbertEmbedding_injective (cuspidalL2Space_closed_invariant hD) hD
      ((inner_self_eq_zero.1 (o.inner_eq x x')).trans (map_zero _).symm)))
end QuaternionJacquetLanglands.CuspidalHolomorphicConstituents
theorem QuaternionJacquetLanglands.holomorphicConstituents_of_semisimple (hS : QuaternionJacquetLanglands.RealGL2BasicProperties) (hH : QuaternionJacquetLanglands.WeightTwoKilledByLowering) (hC : QuaternionJacquetLanglands.ConvolutionDerivative) (hM : QuaternionJacquetLanglands.AbelMultiplicativity) (hP : QuaternionJacquetLanglands.PairConvolutionClosed) (hMa : QuaternionJacquetLanglands.MassConvolution)
    (hX : QuaternionJacquetLanglands.CompatibleMeasuresExist) (hV : QuaternionJacquetLanglands.CuspidalHolomorphicVectors) (hSS : QuaternionJacquetLanglands.HolomorphicFormsSemisimple) (hF : QuaternionJacquetLanglands.HolomorphicFormsFiniteDimensional) (hG : QuaternionJacquetLanglands.FlG) (hT : SimpleTraceFormula.AdelicGroupProperties) (hB : SimpleTraceFormula.CuspidalModelComparison) : QuaternionJacquetLanglands.HolomorphicConstituents :=
  QuaternionJacquetLanglands.CuspidalHolomorphicConstituents.holomorphicConstituents_of_localFactors hS hH hC hM hP hMa hX hV hSS hF hG hT hB (LocalHarmonicAnalysis.StrongMultiplicityOne₂.lF LocalHarmonicAnalysis.flathAll)
end
end
