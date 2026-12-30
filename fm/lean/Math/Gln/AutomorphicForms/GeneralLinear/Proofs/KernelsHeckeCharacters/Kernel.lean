import Gln.AutomorphicForms.GeneralLinear.Proofs.KernelsHeckeCharacters.KernelSumOfSquares
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Kernels.Existence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionKernelProperties
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.ConvolutionKernelExistence

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def at2 (Cm : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) (r : ℝ) (y : G k m) : ℝ := if y ∈ FiniteLevelSubgroup Cm M then pt r (glInfiniteComponent y) else 0

theorem mem_and_ne_zero_of_kernel_ne_zero {Cm : AdelicGLComponentProperties k m} {M : (Ad k)ˣ} {r : ℝ} {y : G k m} (h : at2 Cm M r y ≠ 0) : y ∈ FiniteLevelSubgroup Cm M ∧ pt r (glInfiniteComponent y) ≠ 0 := by
  unfold at2 at h
  split_ifs at h with c
  · exact ⟨c, h⟩
  · exact absurd rfl h

theorem norm_entry_le_two {r : ℝ} (r1 : r ≤ 1) {X : Matrix (Fin m) (Fin m) (EE k)} (h : T (X - 1) < r) (a b) : ‖X a b‖ ≤ 2 := by
  have h1 := ConvolutionKernelProperties.entry_le (X - 1) a b
  have h2 : √(T (X - 1)) ≤ 1 := Real.sqrt_le_one.2 (h.le.trans r1)
  have h3 : ‖(1 : Matrix (Fin m) (Fin m) (EE k)) a b‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs
    · exact one_le
    · simp
  have : X a b = (X - 1) a b + (1 : Matrix (Fin m) (Fin m) (EE k)) a b := by simp
  rw [this]
  linarith [norm_add_le ((X - 1) a b) ((1 : Matrix (Fin m) (Fin m) (EE k)) a b)]

theorem isKernel_and_near_of_ne_zero (B : AdeleComponentProperties k) (hb : St_box) (Cm : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) {r e : ℝ} (r0 : 0 < r) (r1 : r ≤ 1)
    (e2 : e ≤ 1 / 2) (hr : ∀ X : Matrix (Fin m) (Fin m) (EE k), T X < r → ‖X‖ ≤ e) :
    KernelsHeckeCharacters.Ker M (at2 Cm M r) ∧ ∀ y, at2 Cm M r y ≠ 0 → Near Set.univ e M y := by
  have gj : ∀ (u : GL (Fin m) (EE k)), glInfiniteComponent (jE u : G k m) = u := fun u => (Cm.jE u).1
  refine ⟨⟨?_, ?_, ⟨?_, fun y => ?_⟩, fun y => ?_, fun z y hz => ?_, fun y hy => (mem_and_ne_zero_of_kernel_ne_zero hy).1, fun N => ?_⟩,
    fun y hy => ⟨hr _ (pt_ne (mem_and_ne_zero_of_kernel_ne_zero hy).2).1, fun v hv => absurd (mem_univ v) hv, (mem_HM_iff Cm).1 (mem_and_ne_zero_of_kernel_ne_zero hy).1⟩⟩
  · refine Continuous.if (fun a ha => ?_) ((pt_cont r).comp Cm.cont.1) continuous_const
    have : frontier {y | y ∈ FiniteLevelSubgroup Cm M} = ∅ := (isClopen_HM Cm M).frontier_eq
    rw [this] at ha
    exact ha.elim
  · refine HasCompactSupport.of_support_subset_isCompact (GeneralLinearForms.Proofs₂.IwasawaCompactSets.cpt B hb 2) fun y hy a b => ?_
    have h1 := pt_ne (mem_and_ne_zero_of_kernel_ne_zero hy).2
    have h2 := fun v => (Cm.ko v _).1 ((mem_HM_iff Cm).1 (mem_and_ne_zero_of_kernel_ne_zero hy).1 v).1 a b
    exact ⟨⟨norm_entry_le_two r1 h1.1 a b, fun v => (h2 v).1⟩, ⟨norm_entry_le_two r1 h1.2 a b, fun v => (h2 v).2⟩⟩
  · rw [at2, if_pos (one_mem _), map_one]; exact pt_one r0
  · unfold at2; split_ifs
    · exact pt_nonneg _ _
    · exact le_rfl
  · unfold at2
    rw [map_inv, pt_inv]
    simp only [inv_mem_iff]
  · unfold at2
    rw [map_mul, infinite_component_eq_one_of_near_zero hz, one_mul]
    simp only [(FiniteLevelSubgroup Cm M).mul_mem_cancel_left (near_mem Cm hz)]
  · have := FiniteDimensional.complete ℝ (Matrix (Fin m) (Fin m) (EE k))
    have := FiniteDimensional.proper ℝ (Matrix (Fin m) (Fin m) (EE k))
    have hF := contDiff_and_hasCompactSupport_FF (A := Matrix (Fin m) (Fin m) (EE k)) T_smooth (r := r) fun X hX => (hr X hX).trans e2
    obtain ⟨C, δ, d0, h⟩ := dif_pure hF.1 hF.2 N
    refine ⟨C, δ, d0, fun u y hu => ?_⟩
    have e : ∀ j : ℕ, at2 Cm M r ((jE u ^ j)⁻¹ * y) = if y ∈ FiniteLevelSubgroup Cm M then ArchimedeanBumpKernel T r (((u ^ j)⁻¹ : GL (Fin m) (EE k)).val * (glInfiniteComponent y).val) else 0 :=
      fun j => by
        unfold at2 pt
        rw [map_mul, map_inv, map_pow, gj, Units.val_mul]
        simp only [(FiniteLevelSubgroup Cm M).mul_mem_cancel_left (inv_mem (pow_mem (jE_mem_HM Cm M u) j))]
    simp only [e]
    by_cases c : y ∈ FiniteLevelSubgroup Cm M
    · simp only [if_pos c]; exact h u _ hu
    · simp only [if_neg c, mul_zero, Finset.sum_const_zero, abs_zero]
      exact (abs_nonneg _).trans (h u 0 hu)

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → KernelsHeckeCharacters.St_ker := fun b _ k _ _ m U hU => by
  obtain ⟨ε, M, e0, hM, h⟩ := (b.cmp k m).nhd' U hU
  set e := min ε (1 / 2) with he
  have ep : 0 < e := lt_min e0 (by norm_num)
  have e2 : e ≤ 1 / 2 := min_le_right _ _
  have mp : (0 : ℝ) < m + 1 := by positivity
  have q1 : e / (m + 1) ≤ 1 := by rw [div_le_one mp]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have q0 : 0 < e / (m + 1) := div_pos ep mp
  obtain ⟨h1, h2⟩ := isKernel_and_near_of_ne_zero (b.bas k) b.box (b.cmp k m) M (r := (e / (m + 1)) ^ 2) (e := e) (by positivity)
    (pow_le_one₀ q0.le q1) e2 fun X hX => by
      refine (ConvolutionKernelProperties.opNorm_le_mul_sqrt_sumSq X).trans ?_
      have : √(T X) ≤ e / (m + 1) := (Real.sqrt_le_left q0.le).2 hX.le
      calc (m : ℝ) * √(T X) ≤ m * (e / (m + 1)) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)
        _ = e * (m / (m + 1)) := by ring
        _ ≤ e * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one mp]; linarith) ep.le
        _ = e := mul_one e
  exact ⟨M, _, hM, h1, fun y hy => h y ⟨(h2 y hy).1.trans (min_le_left _ _), (h2 y hy).2⟩⟩

end GeneralLinearForms.Proofs₂.ConvolutionKernelProperties
