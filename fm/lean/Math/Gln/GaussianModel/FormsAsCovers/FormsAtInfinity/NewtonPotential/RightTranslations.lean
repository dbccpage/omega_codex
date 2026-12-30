import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.HomotopyOperators
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Matrix MeasureTheory
open scoped MatrixGroups ContDiff

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℂ)

inductive Pulls : ExteriorFockSpace ι → ExteriorFockSpace ι → Prop
  | one : Pulls exteriorUnit exteriorUnit
  | add {v w v' w'} : Pulls v v' → Pulls w w' → Pulls (v + w) (v' + w')
  | smul (c : ℂ) {w w'} : Pulls w w' → Pulls (c • w) (c • w')
  | step (a) {w w'} : Pulls w w' → Pulls (wedge a w) (∑ b, M a b • wedge b w')

variable {M} {w w' : ExteriorFockSpace ι}

lemma Pulls.zero : Pulls M 0 0 := by simpa using Pulls.smul (M := M) 0 .one

lemma Pulls.empty (h : Pulls M w w') : w' ∅ = w ∅ := by induction h <;> simp [*, ExteriorFockSpace.wedge_apply]

lemma Pulls.contract (h : Pulls M w w') (b) : Pulls M (∑ a, M a b • contract a w) (contract b w') := by
  induction h with
  | one => simpa using .zero
  | add _ _ p q => simpa [sum_add_distrib] using p.add q
  | smul c _ p => simpa [smul_sum, smul_comm c] using p.smul c
  | step c h p =>
    have k (a b : ι) (w) := eq_sub_of_add_eq (ExteriorFockSpace.contract_wedge a b w)
    convert (h.smul (M c b)).add ((p.step c).smul (-1)) using 1 <;> simp [k, sub_eq_add_neg, sum_add_distrib]

lemma Pulls.unique {v'} (h : Pulls M w w') (k : Pulls M w v') : w' = v' := by
  have z (s : Finset ι) : ∀ u, Pulls M 0 u → u s = 0 := by
    induction s using Finset.induction with
    | empty => exact fun _ h => h.empty
    | insert a s m i =>
      intro u h
      have := i (Infinity.contract a u) (by simpa using h.contract a)
      simpa [ExteriorFockSpace.contract_apply, m, left_ne_zero_of_mul_eq_one (ExteriorFockSpace.sortSign_sq a s)] using this
  ext s; exact sub_eq_zero.1 (z s (w' - v') (by simpa [sub_eq_add_neg] using h.add (k.smul (-1))))

variable (M)

lemma exists_pull : ∃ Φ : ExteriorFockSpace ι →L[ℂ] ExteriorFockSpace ι, ∀ w, Pulls M w (Φ w) := by
  have t (w) : ∃ w', Pulls M w w' := ExteriorFockSpace.induction (P := fun w => ∃ w', Pulls M w w') w ⟨_, .one⟩
    (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) (fun c _ ⟨_, a⟩ => ⟨_, a.smul c⟩) fun c _ ⟨_, a⟩ => ⟨_, a.step c⟩
  choose Φ t using t
  exact ⟨LinearMap.toContinuousLinearMap ⟨⟨Φ, fun v w => (t _).unique ((t v).add (t w))⟩,
    fun c w => (t _).unique ((t w).smul c)⟩, t⟩

def pull : ExteriorFockSpace ι →L[ℂ] ExteriorFockSpace ι := (exists_pull M).choose

lemma pulls (w) : Pulls M w (pull M w) := (exists_pull M).choose_spec w
@[simp] lemma pull_exteriorUnit : pull M exteriorUnit = exteriorUnit := (pulls M _).unique .one
@[simp] lemma pull_empty (w) : pull M w ∅ = w ∅ := (pulls M w).empty
lemma pull_wedge (a w) : pull M (wedge a w) = ∑ b, M a b • wedge b (pull M w) := (pulls M _).unique ((pulls M w).step a)
lemma contract_pull (b w) : contract b (pull M w) = ∑ a, M a b • pull M (contract a w) := by
  simpa using ((pulls M w).contract b).unique (pulls M _)

end

variable {n : ℕ} (γ : SL(n, ℂ)) (x : Point n)

def rightAt : Point n := (fun i k => ∑ l, x.1 i l * γ l k, x.2.1, fun k => ∑ l, x.2.2 l * γ l k)

lemma rightAt_g : Matrix.of (rightAt γ x).1 = .of x.1 * γ.1 := rfl
@[simp] lemma rightAt_p : (rightAt γ x).2.1 = x.2.1 := rfl
@[simp] lemma detAt_right : detAt (rightAt γ x) = detAt x := by simp [detAt, rightAt_g]
@[simp] lemma rightAt_mem : rightAt γ x ∈ dom n ↔ x ∈ dom n := by simp [dom]

lemma rightAt_inv : γ.1 * (Matrix.of (rightAt γ x).1)⁻¹ = (Matrix.of x.1)⁻¹ := by
  rw [rightAt_g, Matrix.mul_inv_rev, mul_nonsing_inv_cancel_left _ _ (by simp)]

@[simp] lemma βC_right (i) : βC i (rightAt γ x) = βC i x := by
  rw [βC_apply, βC_apply, ← rightAt_inv γ x, ← vecMul_vecMul]; rfl

@[simp] lemma yAt_right : yAt (rightAt γ x) = yAt x := by simp [yAt_eq]
@[simp] lemma size_right : size (rightAt γ x) = size x := by simp [size]

lemma frameAt_right (ξ : Point n) : frameAt (rightAt γ x) ξ = rightAt γ (frameAt x ξ) := by
  ext <;> simp only [rightAt, frameAt, mul_sum, sum_mul, mul_assoc] <;> exact sum_comm

lemma rightAt_add (t : ℂ) (u : Point n) : rightAt γ (x + t • u) = rightAt γ x + t • rightAt γ u := by
  ext <;> simp [rightAt, add_mul, sum_add_distrib, mul_sum, mul_assoc]

lemma shift_right (v : Flat n) : shift v (rightAt γ x) = rightAt γ (shift v x) := by
  simpa [shift, frameAt_right] using (rightAt_add γ x 1 _).symm

lemma contDiff_rightAt : ContDiff ℝ ∞ (rightAt γ) := by unfold rightAt; fun_prop

def onPeriods : Period n → Period n → ℂ := fun a b => fromBlocks 1 0 0 γ.1ᵀ a b

def rightF : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n) :=
  pull (Sum.elim (fun a => Sum.elim (onPeriods γ a) 0) fun a => Sum.elim 0 fun b => tw true (onPeriods γ a b))

lemma rightF_wedge (e a w) : rightF γ (wedge (idx e a) w) = ∑ b, tw e (onPeriods γ a b) • wedge (idx e b) (rightF γ w) := by
  rw [rightF, pull_wedge]; cases e <;> simp [idx]

lemma contract_rightF (e b w) :
    contract (idx e b) (rightF γ w) = ∑ a, tw e (onPeriods γ a b) • rightF γ (contract (idx e a) w) := by
  rw [rightF, contract_pull]; cases e <;> simp [idx]

def right : FormOperator n := .of (fun W x => rightF γ (W (rightAt γ x)))
  (fun W x hx => ((rightF γ).restrictScalars ℝ).contDiff.contDiffAt.comp x
    ((W.smooth _ ((rightAt_mem γ x).2 hx)).comp x (contDiff_rightAt γ).contDiffAt))
  (by simp) (by simp)

lemma right_apply (W : Forms n) : right γ W x = rightF γ (W (rightAt γ x)) := by
  by_cases hx : x ∈ dom n
  · exact FormOperator.of_apply hx
  · rw [Forms.apply_of_notMem _ hx, Forms.apply_of_notMem _ (by simpa using hx), map_zero]

lemma right_empty (W : Forms n) : right γ W x ∅ = W (rightAt γ x) ∅ := by simp [right_apply, rightF]

theorem right_ops {B : FormOperator n} (b : B ∈ ops n) : Commute (right γ) B := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute b fun B b => FormOperator.ext fun W x hx => ?_
  have m := (rightAt_mem γ x).2 hx
  cases b with
  | base h => obtain ⟨H, _, e⟩ := h; simp [right_apply, e _ m, e _ hx, baseOf]
  | beta => simp [right_apply]
  | der e ξ =>
    have d := W.smooth.diff m
    simp only [Module.End.mul_apply, right_apply, wd_apply m, wd_apply hx]
    rw [← wirtinger_clm_comp _ d]
    exact wirtinger_eq_of_eq_on_line (((rightF γ).restrictScalars ℝ).differentiableAt.comp _ d) ((right γ W).smooth.diff hx)
      (fun t => by rw [right_apply, rightAt_add, frameV_apply, frameAt_right]; rfl) e
  | wedge e c =>
    have k (b) : coframe c b x = ∑ a, coframe c a (rightAt γ x) * onPeriods γ a b := by
      rcases c with i | i
      · cases b <;> simp [coframe_inl, onPeriods, Matrix.one_apply, eq_comm]
      cases b <;> simp [coframe, onPeriods, ← rightAt_inv γ x, Matrix.mul_apply, mul_comm]
    simp only [Module.End.mul_apply, right_apply, wedgeOp_apply, map_sum, map_smul, rightF_wedge, k, sum_smul, smul_sum,
      map_mul, mul_smul]
    exact sum_comm
  | contract e c =>
    have k (a) : dualFrame c a (rightAt γ x) = ∑ b, dualFrame c b x * onPeriods γ a b := by
      rcases c with i | i
      · cases a <;> simp [dualFrame_inl, onPeriods, Matrix.one_apply]
      cases a <;> simp [dualFrame, onPeriods, rightAt]
    simp only [Module.End.mul_apply, right_apply, contractOp_apply, map_sum, map_smul, contract_rightF, k, sum_smul, smul_sum,
      map_mul, mul_smul]
    exact sum_comm

theorem right_conv {Ω : Type} [MeasurableSpace Ω] (k : Kernel n Ω) (R) : Commute (right γ) (conv k R) :=
  FormOperator.ext fun W x hx => by
    have m := (rightAt_mem γ x).2 hx
    simp only [Module.End.mul_apply, right_apply, conv_apply _ _ _ hx, conv_apply _ _ _ m]
    rw [← ContinuousLinearMap.integral_comp_comm _ (conv_integrable _ _ _ m)]
    simp only [map_smul, shift_right]

theorem right_mild {T : ℝ → FormOperator n} (t : T ∈ mild n) (R) : Commute (right γ) (T R) := by
  refine congrFun (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := fun _ => right γ) t fun T t => funext fun R => ?_) R
  cases t with
  | op b => exact right_ops γ b
  | radius => exact (Commute.one_right _).smul_right _
  | conv k => exact right_conv γ k R

theorem right_made {B : FormOperator n} (b : B ∈ made n) : Commute (right γ) B := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute b ?_
  rintro _ (rfl | ⟨R, rfl | rfl⟩)
  · exact right_ops γ (mul_mem d₁_mem d₂_mem)
  · exact right_mild γ K₀_mild R
  · simpa using (Commute.one_right _).sub_right (right_mild γ step_mild R)

end FormsAsCovers.Infinity.Newton
