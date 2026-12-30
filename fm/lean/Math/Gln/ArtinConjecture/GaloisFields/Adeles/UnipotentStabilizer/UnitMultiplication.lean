import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentStabilizer.ArchimedeanIdempotent
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.StabiliserUnipotent
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ} {c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k} {S : AdelicMatrix₄ k N}

instance (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (S : AdelicMatrix₄ k N) : SecondCountableTopology (Lie c S) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance [hc : Fact (Continuous (c : RamanujanSelberg.Ad k → RamanujanSelberg.Ad k))] : LocallyCompactSpace (Lie c S) :=
  (lie_closed hc.1).isClosedEmbedding_subtypeVal.locallyCompactSpace

def lm (b : Bool) (P Q : AdelicMatrix₄ k N) (hPQ : P * Q = 1) (hQP : Q * P = 1) (hP : P - 1 ∈ Lie c S)
    (hQ : Q - 1 ∈ Lie c S) : Lie c S ≃ₜ+ Lie c S :=
  eqv (act b P) (act b Q) (fun X hX => lie_act_unit b hP hX) (fun X hX => lie_act_unit b hQ hX)
    (fun X => by rw [act_mul_comm b P Q X (hPQ.trans hQP.symm), hPQ, act_one])
    (fun X => by rw [act_mul_comm b Q P X (hQP.trans hPQ.symm), hQP, act_one])
    (act_add b P) (act_cont b P) (act_cont b Q)

def dil (hS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) : Lie c S ≃ₜ+ Lie c S :=
  eqv (fun X => (vv : RamanujanSelberg.Ad k) • X) (fun X => (uu : RamanujanSelberg.Ad k) • X) (fun X hX => lie_smul (conj_archHalf hS c hc) hX)
    (fun X hX => lie_smul (conj_archTwo hS c hc) hX)
    (fun X => by rw [smul_smul, mul_comm, archTwo_mul_archHalf, one_smul])
    (fun X => by rw [smul_smul, archTwo_mul_archHalf, one_smul])
    (fun X Y => smul_add _ X Y) (continuous_const_smul _) (continuous_const_smul _)

theorem fac_le (hS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (b : Bool) (P Q : AdelicMatrix₄ k N)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hP : P - 1 ∈ Lie c S) (hQ : Q - 1 ∈ Lie c S)
    (μ : Measure (Lie c S)) [μ.IsAddHaarMeasure] (a : ℝ≥0)
    (ha : μ.map (lm b P Q hPQ hQP hP hQ) = a • μ) : a ≤ 1 := by
  have : Fact (Continuous (c : RamanujanSelberg.Ad k → RamanujanSelberg.Ad k)) := ⟨hc.1⟩
  obtain ⟨bb, hb⟩ := fac_eq μ (dil (S := S) hS hc)
  set A := Q - 1 with hAdef
  have hA : SU A := hQ.1
  let F : AdelicMatrix₄ k N → ℝ := fun Z => ∑ t : Fin N × Fin N × Fin N × InfinitePlace k,
    ‖evI t.2.2.2 (act b (A ^ t.1.val) Z t.2.1 t.2.2.1)‖
  have Fc : Continuous F := continuous_finsetSum _ fun t _ =>
    ((continuous_evalInfinite _).comp ((continuous_apply _).comp ((continuous_apply _).comp (act_cont b _)))).norm
  obtain ⟨R, hR⟩ := (K_compact b A).exists_bound_of_continuousOn Fc.continuousOn
  have hR' : ∀ Y, cond b A Y → ∀ i < N, ∀ a b' (w : InfinitePlace k), ‖evI w (act b (A ^ i) Y a b')‖ ≤ R := by
    intro Y hY i hi a b' w
    have h1 := Finset.single_le_sum (f := fun t : Fin N × Fin N × Fin N × InfinitePlace k =>
      ‖evI t.2.2.2 (act b (A ^ t.1.val) Y t.2.1 t.2.2.1)‖) (fun t _ => norm_nonneg _)
      (Finset.mem_univ ((⟨i, hi⟩ : Fin N), a, b', w))
    exact h1.trans ((Real.le_norm_self _).trans (hR Y hY))
  refine le_one_of_growth μ _ (dil hS hc) a bb ha hb (Subtype.val ⁻¹' {Z | cond b A Z}) ?_ ?_ (N * R) N ?_
  · exact (lie_closed hc.1).isClosedEmbedding_subtypeVal.isCompact_preimage (K_compact b A)
  · refine ⟨0, interior_maximal (t := Subtype.val ⁻¹' {Z : AdelicMatrix₄ k N | (∀ a b' (w : InfinitePlace k),
      ‖evI w (Z a b')‖ < 1) ∧ ∀ i : Fin N, ∀ a b', evF (act b (A ^ i.val) Z a b') ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k}) ?_
      ((U_open b A).preimage continuous_subtype_val) ?_⟩
    · intro X hX
      exact ⟨fun a b' w => (hX.1 a b' w).le, fun i hi a b' => hX.2 ⟨i, hi⟩ a b'⟩
    · refine ⟨fun a b' w => ?_, fun i a b' => ?_⟩
      · show ‖evI w ((0 : AdelicMatrix₄ k N) a b')‖ < 1
        rw [Matrix.zero_apply, map_zero, norm_zero]; exact one_pos
      · show evF (act b (A ^ i.val) (0 : AdelicMatrix₄ k N) a b') ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k
        rw [act_zeror, Matrix.zero_apply, map_zero]; exact zero_mem _
  · intro n m hnm X hX
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hX ⊢
    rw [lm, eqv_iter, act_iter] at hX
    rw [dil, eqv_iter, smul_iter]
    have hX1 : X.1 = act b ((1 + A) ^ n) (act b (P ^ n) X.1) := by
      have hcomm : Commute Q P := hQP.trans hPQ.symm
      rw [show 1 + A = Q by rw [hAdef]; abel, act_mul_comm b _ _ _ (hcomm.pow_pow n n).eq,
        ← hcomm.mul_pow, hQP, one_pow, act_one]
    rw [hX1]
    exact grow b hA hX R (hR' _ hX) n m hnm

theorem map_lm (hS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (b : Bool) (P Q : AdelicMatrix₄ k N)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hP : P - 1 ∈ Lie c S) (hQ : Q - 1 ∈ Lie c S)
    (μ : Measure (Lie c S)) [μ.IsAddHaarMeasure] : μ.map (lm b P Q hPQ hQP hP hQ) = μ := by
  have : Fact (Continuous (c : RamanujanSelberg.Ad k → RamanujanSelberg.Ad k)) := ⟨hc.1⟩
  obtain ⟨a, ha⟩ := fac_eq μ (lm b P Q hPQ hQP hP hQ)
  obtain ⟨a', ha'⟩ := fac_eq μ (lm b Q P hQP hPQ hQ hP)
  have h1 := fac_le hS hc b P Q hPQ hQP hP hQ μ a ha
  have h2 := fac_le hS hc b Q P hQP hPQ hQ hP μ a' ha'
  have hcomp : ((lm b Q P hQP hPQ hQ hP : Lie c S ≃ₜ+ Lie c S) : Lie c S → Lie c S) ∘
      (lm b P Q hPQ hQP hP hQ) = id := funext fun X => Subtype.ext (by
    show act b Q (act b P X.1) = X.1
    rw [act_mul_comm b Q P _ (hQP.trans hPQ.symm), hQP, act_one])
  have e : μ = (a * a') • μ := by
    have := congrArg (Measure.map (lm b Q P hQP hPQ hQ hP)) ha
    rw [Measure.map_map (map_continuous _).measurable (map_continuous _).measurable, hcomp, Measure.map_id,
      Measure.map_smul, ha', smul_smul] at this
    exact this
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim | (apply MeasureTheory.MemLp.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim))
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : Lie c S)
  have p0 : μ K ≠ 0 := (MeasureTheory.Measure.measure_pos_of_mem_nhds μ hK0).ne'
  have p1 : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have e2 := congrArg (fun ν : Measure (Lie c S) => ν K) e
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e2
  have e3 : ((a * a' : ℝ≥0) : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj p0 p1).1 (e2.symm.trans (one_mul _).symm)
  have e4 : a * a' = 1 := by exact_mod_cast e3
  have : a = 1 := le_antisymm h1 (by
    calc (1 : ℝ≥0) = a * a' := e4.symm
      _ ≤ a * 1 := mul_le_mul_right h2 a
      _ = a := mul_one a)
  rw [ha, this, one_smul]

end ArtinGaloisProofs.StabiliserUnipotent
