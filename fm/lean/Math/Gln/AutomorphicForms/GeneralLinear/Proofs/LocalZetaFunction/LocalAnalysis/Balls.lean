import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TruncatedZetaOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalFieldBalls
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.GodementJacquet
open scoped Topology

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_ball := by
  intro hbas hcmp _ hlc _ _ _ k _ _ v n χ ρ t R hχ ht1 hR
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  haveI : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((hbas k).nrm v x).2.2 y).2
  have memΛ : ∀ x : Mx n (v.adicCompletion k), ‖x‖ ≤ R ↔ ∀ a b, ‖x a b‖ ≤ R := fun x => by
    rw [pi_norm_le_iff_of_nonneg hR.le]
    exact forall_congr' fun a => pi_norm_le_iff_of_nonneg hR.le
  set Λ : Set (Mx n (v.adicCompletion k)) := {x | ‖x‖ ≤ R} with hΛ
  have hΛo : IsOpen Λ := by
    have : Λ = ⋂ a, ⋂ b, (fun x : Mx n (v.adicCompletion k) => x a b) ⁻¹' Metric.closedBall 0 R := by
      ext x; simp only [Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff]; exact memΛ x
    rw [this]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      (IsUltrametricDist.isOpen_closedBall _ hR.ne').preimage (continuous_apply_apply a b)
  have hΛk : IsCompact Λ := by
    have : Λ = Metric.closedBall 0 R := by ext x; simp [hΛ]
    rw [this]; exact isCompact_closedBall _ _
  have χsub : ∀ x y : v.adicCompletion k, ‖y - x‖ ≤ ρ → χ y = χ x := fun x y h => by
    have := hχ.add x (y - x)
    rw [add_sub_cancel, hχ.one _ h, mul_one] at this
    exact this
  have norm_sum_le_of_ultrametric : ∀ (f : Fin n → v.adicCompletion k) (c : ℝ), 0 ≤ c → (∀ i, ‖f i‖ ≤ c) → ‖∑ i, f i‖ ≤ c := fun f c hc h =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun i _ => h i
  have intK : ∀ κ ∈ KO v n, ∀ a b, ‖κ.val a b‖ ≤ 1 := fun κ hκ a b => (((hcmp k n).ko v κ).1 hκ a b).1
  have mulL : ∀ (A : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (x : Mx n (v.adicCompletion k)) (c r : ℝ), 0 ≤ c → 0 ≤ r → (∀ a b, ‖A a b‖ ≤ c) → (∀ a b, ‖x a b‖ ≤ r) → ∀ a b, ‖(A * of x) a b‖ ≤ c * r := by
    intro A x c r hc hr hA hx a b
    rw [Matrix.mul_apply]
    exact norm_sum_le_of_ultrametric _ _ (mul_nonneg hc hr) fun i => by rw [norm_mul]; exact mul_le_mul (hA a i) (hx i b) (norm_nonneg _) hc
  have mulR : ∀ (A : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (x : Mx n (v.adicCompletion k)) (c r : ℝ), 0 ≤ c → 0 ≤ r → (∀ a b, ‖A a b‖ ≤ c) → (∀ a b, ‖x a b‖ ≤ r) → ∀ a b, ‖(of x * A) a b‖ ≤ r * c := by
    intro A x c r hc hr hA hx a b
    rw [Matrix.mul_apply]
    exact norm_sum_le_of_ultrametric _ _ (mul_nonneg hr hc) fun i => by rw [norm_mul]; exact mul_le_mul (hx a i) (hA i b) (norm_nonneg _) hr
  have stL : ∀ κ ∈ KO v n, ∀ x ∈ Λ, of.symm (κ.val * of x) ∈ Λ := fun κ hκ x hx =>
    (memΛ _).2 fun a b => by simpa using mulL κ.val x 1 R zero_le_one hR.le (intK κ hκ) ((memΛ x).1 hx) a b
  have stR : ∀ κ ∈ KO v n, ∀ x ∈ Λ, of.symm (of x * κ.val) ∈ Λ := fun κ hκ x hx =>
    (memΛ _).2 fun a b => by simpa using mulR κ.val x 1 R zero_le_one hR.le (intK κ hκ) ((memΛ x).1 hx) a b
  refine ⟨⟨?_, HasCompactSupport.intro hΛk fun x hx => by simp only [TruncatedTraceCharacter, if_neg hx]⟩, fun hρ => ⟨hΛk.isClosed.measurableSet, hΛk.isBounded, fun x hx κ hκ => stR κ hκ.1 x hx, fun x hx => ?_⟩, fun hρ κ hκ x => ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ Λ
    · have hc : Continuous fun y : Mx n (v.adicCompletion k) => (of y).trace - (of x).trace := (Continuous.matrix_trace continuous_id).sub continuous_const
      have hnb : (fun y : Mx n (v.adicCompletion k) => (of y).trace - (of x).trace) ⁻¹' Metric.closedBall 0 ρ ∈ 𝓝 x :=
        hc.continuousAt.preimage_mem_nhds (by simpa using Metric.closedBall_mem_nhds (0 : v.adicCompletion k) hχ.pos)
      filter_upwards [hΛo.mem_nhds hx, hnb] with y hy hy'
      simp only [TruncatedTraceCharacter, if_pos hx, if_pos hy]
      exact χsub _ _ (by simpa using hy')
    · filter_upwards [hΛk.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [TruncatedTraceCharacter, if_neg hx, if_neg hy]
  · have hn : 0 < ‖t‖ := by
      by_contra h
      have h0 : ‖t‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
      rw [h0, zero_mul] at hρ
      exact absurd hχ.pos (not_lt.2 hρ)
    show ‖x‖ ≤ R
    exact le_of_mul_le_mul_left (le_trans hx hρ) hn
  · have hκi : κ⁻¹ ∈ KO v n := (KO v n).inv_mem hκ.1
    have iffL : of.symm (κ.val * of x) ∈ Λ ↔ x ∈ Λ := ⟨fun h => by
      have := stL κ⁻¹ hκi _ h
      have e : of.symm (κ⁻¹.val * of (of.symm (κ.val * of x))) = x := by
        show of.symm (κ⁻¹.val * (κ.val * of x)) = x
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
      rwa [e] at this, stL κ hκ.1 x⟩
    have iffR : of.symm (of x * κ.val) ∈ Λ ↔ x ∈ Λ := ⟨fun h => by
      have := stR κ⁻¹ hκi _ h
      have e : of.symm (of (of.symm (of x * κ.val)) * κ⁻¹.val) = x := by
        show of.symm (of x * κ.val * κ⁻¹.val) = x
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
      rwa [e] at this, stR κ hκ.1 x⟩
    have trle : ∀ A : Matrix (Fin n) (Fin n) (v.adicCompletion k), (∀ a b, ‖A a b‖ ≤ ‖t‖ * R) → ‖A.trace‖ ≤ ρ := fun A hA =>
      le_trans (norm_sum_le_of_ultrametric _ _ (mul_nonneg (norm_nonneg _) hR.le) fun i => hA i i) hρ
    constructor
    · by_cases hx : x ∈ Λ
      · simp only [TruncatedTraceCharacter, if_pos hx, if_pos (iffL.2 hx)]
        refine χsub _ _ ?_
        have e : (of (of.symm (κ.val * of x))).trace - (of x).trace = ((κ.val - 1) * of x).trace := by
          rw [sub_mul, one_mul, Matrix.trace_sub]; rfl
        rw [e]
        exact trle _ (mulL (κ.val - 1) x ‖t‖ R (norm_nonneg _) hR.le hκ.2 ((memΛ x).1 hx))
      · simp only [TruncatedTraceCharacter, if_neg hx, if_neg (fun h => hx (iffL.1 h))]
    · by_cases hx : x ∈ Λ
      · simp only [TruncatedTraceCharacter, if_pos hx, if_pos (iffR.2 hx)]
        refine χsub _ _ ?_
        have e : (of (of.symm (of x * κ.val))).trace - (of x).trace = (of x * (κ.val - 1)).trace := by
          rw [mul_sub, mul_one, Matrix.trace_sub]; rfl
        rw [e]
        refine trle _ fun a b => ?_
        rw [mul_comm]
        exact mulR (κ.val - 1) x ‖t‖ R (norm_nonneg _) hR.le hκ.2 ((memΛ x).1 hx) a b
      · simp only [TruncatedTraceCharacter, if_neg hx, if_neg (fun h => hx (iffR.1 h))]

end GeneralLinearForms.Proofs₂.LocalFieldBalls
