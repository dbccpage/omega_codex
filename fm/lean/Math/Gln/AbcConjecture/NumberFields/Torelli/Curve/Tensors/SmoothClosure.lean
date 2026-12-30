import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors.DerivativesAlongParametrizations

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

theorem basic_sum_induct {X ι : Type*} (s : Finset ι) (F : ι → X → ℂ) (r : (X → ℂ) → Prop) (h0 : r fun _ => 0)
    (hadd : ∀ f g, r f → r g → r fun u => f u + g u) (h : ∀ i ∈ s, r (F i)) : r fun u => ∑ i ∈ s, F i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact hadd _ _ (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {z : ℂ} {P : S.C} {a b : S.C → ℂ} {p q p' q' : ℤ} {n : ℕ}

theorem basic_ev_of (P : S.C) {r : S.C → Prop} (h : ∀ᶠ u in 𝓝 (S.pt P), r (S.loc P u)) : ∀ᶠ Q in 𝓝 P, r Q := by
  rw [← map_loc_nhds P]; exact h

theorem eventually_nhdsNE_of_loc (P : S.C) {r : S.C → Prop} (h : ∀ᶠ u in 𝓝[≠] (S.pt P), r (S.loc P u)) :
    ∀ᶠ Q in 𝓝[≠] P, r Q := by
  rw [← map_loc_nhdsNE P]; exact h

theorem basic_merAt_loc {x : S.C → ℂ} {u : ℂ} (hu : u ∈ (chartAt ℂ P).target) :
    S.IsMeromorphicTensorAt p x (S.loc P u) ↔ MeromorphicAt (S.rd p 0 x P) u :=
  (param_loc P).merAt_iff hu

theorem surfaceContDiffAt_loc_iff {x : S.C → ℂ} {u : ℂ} (hu : u ∈ (chartAt ℂ P).target) :
    S.SurfaceContDiffAt n p q x (S.loc P u) ↔ ContDiffAt ℝ n (S.rd p q x P) u :=
  (param_loc P).surfaceContDiffAt_iff_contDiffAt_pull hu

theorem basic_smoothAt_loc {x : S.C → ℂ} {u : ℂ} (hu : u ∈ (chartAt ℂ P).target) :
    S.SmoothAt p q x (S.loc P u) ↔ ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ (S.rd p q x P) v :=
  (param_loc P).smoothAt_iff hu

theorem basic_tgt (P : S.C) : ∀ᶠ u in 𝓝 (S.pt P), u ∈ (chartAt ℂ P).target :=
  (chartAt ℂ P).open_target.mem_nhds (pt_mem P)

theorem chartCoeff_const (r : ℂ) : S.rd 0 0 (fun _ => r) P = fun _ => r := by
  funext u; simp [rd, pull]

theorem chartCoeff_zero : S.rd p q (fun _ => (0 : ℂ)) P = fun _ => 0 := by
  funext u; simp [rd, pull]

theorem chartCoeff_add : S.rd p q (fun Q => a Q + b Q) P = fun u => S.rd p q a P u + S.rd p q b P u :=
  funext fun _ => pull_add

theorem chartCoeff_sub₂ : S.rd p q (fun Q => a Q - b Q) P = fun u => S.rd p q a P u - S.rd p q b P u := by
  funext u; simp only [rd, pull]; ring

theorem chartCoeff_const_mul₂ (r : ℂ) : S.rd p q (fun Q => r * a Q) P = fun u => r * S.rd p q a P u := by
  funext u; simp only [rd, pull]; ring

theorem chartCoeff_function_mul : S.rd p q (fun Q => a Q * b Q) P = fun u => S.rd 0 0 a P u * S.rd p q b P u := by
  funext u; simp only [rd, pull, zpow_zero, mul_one]; ring

theorem chartCoeff_inv : S.rd (-p) (-q) (fun Q => (a Q)⁻¹) P = fun u => (S.rd p q a P u)⁻¹ :=
  funext fun _ => pull_inv

theorem chartCoeff_inv_type_zero : S.rd (-p) 0 (fun Q => (a Q)⁻¹) P = fun u => (S.rd p 0 a P u)⁻¹ := by
  have := chartCoeff_inv (S := S) (p := p) (q := 0) (a := a) (P := P)
  simpa using this

theorem chartCoeff_mul_type_zero : S.rd (p + p') 0 (fun Q => a Q * b Q) P =ᶠ[𝓝 (S.pt P)] S.rd p 0 a P * S.rd p' 0 b P := by
  have := chartCoeff_mul (S := S) (p := p) (p' := p') (q := 0) (q' := 0) (a := a) (b := b) (P := P)
  simpa using this

theorem HolAt.eventually (h : S.HolAt p a P) : ∀ᶠ Q in 𝓝 P, S.HolAt p a Q := by
  apply basic_ev_of P
  filter_upwards [AnalyticAt.eventually_analyticAt h, basic_tgt P] with u hu hu'
  exact (basic_holAt_loc hu').2 hu

theorem HolAt.congr (h : S.HolAt p a P) (e : a =ᶠ[𝓝 P] b) : S.HolAt p b P := basic_holAt_congr h e

theorem HolAt.const (r : ℂ) : S.HolAt 0 (fun _ => r) P := by
  unfold HolAt; rw [chartCoeff_const]; exact analyticAt_const

theorem HolAt.zero : S.HolAt p (fun _ => 0) P := by
  unfold HolAt; rw [chartCoeff_zero]; exact analyticAt_const

theorem HolAt.add (h : S.HolAt p a P) (h' : S.HolAt p b P) : S.HolAt p (fun Q => a Q + b Q) P := by
  unfold HolAt; rw [chartCoeff_add]; exact AnalyticAt.add h h'

theorem HolAt.sub (h : S.HolAt p a P) (h' : S.HolAt p b P) : S.HolAt p (fun Q => a Q - b Q) P := by
  unfold HolAt; rw [chartCoeff_sub₂]; exact AnalyticAt.sub h h'

theorem HolAt.const_mul (h : S.HolAt p a P) (r : ℂ) : S.HolAt p (fun Q => r * a Q) P := by
  unfold HolAt; rw [chartCoeff_const_mul₂]; exact analyticAt_const.mul h

theorem HolAt.sum {ι : Type*} (s : Finset ι) (F : ι → S.C → ℂ) (h : ∀ i ∈ s, S.HolAt p (F i) P) :
    S.HolAt p (fun Q => ∑ i ∈ s, F i Q) P :=
  basic_sum_induct s F (fun a => S.HolAt p a P) HolAt.zero (fun _ _ hf hg => hf.add hg) h

theorem HolAt.mul (h : S.HolAt p a P) (h' : S.HolAt p' b P) : S.HolAt (p + p') (fun Q => a Q * b Q) P :=
  AnalyticAt.congr (AnalyticAt.mul h h') chartCoeff_mul_type_zero.symm

theorem HolAt.fun_mul (h : S.HolAt 0 a P) (h' : S.HolAt p b P) : S.HolAt p (fun Q => a Q * b Q) P := by
  unfold HolAt; rw [chartCoeff_function_mul]; exact AnalyticAt.mul h h'

theorem HolAt.inv (h : S.HolAt p a P) (h0 : a P ≠ 0) : S.HolAt (-p) (fun Q => (a Q)⁻¹) P := by
  unfold HolAt; rw [chartCoeff_inv_type_zero]; exact AnalyticAt.inv h (by rw [chartCoeff_center]; exact h0)

theorem IsMeromorphicTensorAt.eventually (h : S.IsMeromorphicTensorAt p a P) : ∀ᶠ Q in 𝓝 P, S.IsMeromorphicTensorAt p a Q := by
  apply basic_ev_of P
  have h1 := MeromorphicAt.eventually_analyticAt h
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1, basic_tgt P] with u hu hu'
  refine (basic_merAt_loc hu').2 ?_
  by_cases e : u = S.pt P
  · rw [e]; exact h
  · exact (hu e).meromorphicAt

theorem IsMeromorphicTensorAt.congr (h : S.IsMeromorphicTensorAt p a P) (e : a =ᶠ[𝓝 P] b) : S.IsMeromorphicTensorAt p b P :=
  MeromorphicAt.congr h ((chartCoeff_congr e).filter_mono nhdsWithin_le_nhds)

theorem IsMeromorphicTensorAt.const (r : ℂ) : S.IsMeromorphicTensorAt 0 (fun _ => r) P := by
  unfold IsMeromorphicTensorAt; rw [chartCoeff_const]; exact MeromorphicAt.const r _

theorem IsMeromorphicTensorAt.zero : S.IsMeromorphicTensorAt p (fun _ => 0) P := by
  unfold IsMeromorphicTensorAt; rw [chartCoeff_zero]; exact MeromorphicAt.const 0 _

theorem IsMeromorphicTensorAt.add (h : S.IsMeromorphicTensorAt p a P) (h' : S.IsMeromorphicTensorAt p b P) : S.IsMeromorphicTensorAt p (fun Q => a Q + b Q) P := by
  unfold IsMeromorphicTensorAt; rw [chartCoeff_add]; exact MeromorphicAt.add h h'

theorem IsMeromorphicTensorAt.sub (h : S.IsMeromorphicTensorAt p a P) (h' : S.IsMeromorphicTensorAt p b P) : S.IsMeromorphicTensorAt p (fun Q => a Q - b Q) P := by
  unfold IsMeromorphicTensorAt; rw [chartCoeff_sub₂]; exact MeromorphicAt.sub h h'

theorem IsMeromorphicTensorAt.const_mul (h : S.IsMeromorphicTensorAt p a P) (r : ℂ) : S.IsMeromorphicTensorAt p (fun Q => r * a Q) P := by
  unfold IsMeromorphicTensorAt; rw [chartCoeff_const_mul₂]; exact (MeromorphicAt.const r _).mul h

theorem IsMeromorphicTensorAt.sum {ι : Type*} (s : Finset ι) (F : ι → S.C → ℂ) (h : ∀ i ∈ s, S.IsMeromorphicTensorAt p (F i) P) :
    S.IsMeromorphicTensorAt p (fun Q => ∑ i ∈ s, F i Q) P :=
  basic_sum_induct s F (fun a => S.IsMeromorphicTensorAt p a P) IsMeromorphicTensorAt.zero (fun _ _ hf hg => hf.add hg) h

theorem IsMeromorphicTensorAt.mul (h : S.IsMeromorphicTensorAt p a P) (h' : S.IsMeromorphicTensorAt p' b P) : S.IsMeromorphicTensorAt (p + p') (fun Q => a Q * b Q) P :=
  MeromorphicAt.congr (MeromorphicAt.mul h h') (chartCoeff_mul_type_zero.symm.filter_mono nhdsWithin_le_nhds)

theorem IsMeromorphicTensorAt.fun_mul (h : S.IsMeromorphicTensorAt 0 a P) (h' : S.IsMeromorphicTensorAt p b P) : S.IsMeromorphicTensorAt p (fun Q => a Q * b Q) P := by
  unfold IsMeromorphicTensorAt; rw [chartCoeff_function_mul]; exact MeromorphicAt.mul h h'

theorem IsMeromorphicTensorAt.inv (h : S.IsMeromorphicTensorAt p a P) : S.IsMeromorphicTensorAt (-p) (fun Q => (a Q)⁻¹) P := by
  unfold IsMeromorphicTensorAt; rw [chartCoeff_inv_type_zero]; exact MeromorphicAt.inv h

theorem SurfaceContDiffAt.eventually (h : S.SurfaceContDiffAt n p q a P) : ∀ᶠ Q in 𝓝 P, S.SurfaceContDiffAt n p q a Q := by
  apply basic_ev_of P
  filter_upwards [ContDiffAt.eventually h (by simp), basic_tgt P] with u hu hu'
  exact (surfaceContDiffAt_loc_iff hu').2 hu

theorem SurfaceContDiffAt.congr (h : S.SurfaceContDiffAt n p q a P) (e : a =ᶠ[𝓝 P] b) : S.SurfaceContDiffAt n p q b P :=
  ContDiffAt.congr_of_eventuallyEq h (chartCoeff_congr e).symm

theorem SurfaceContDiffAt.const (r : ℂ) : S.SurfaceContDiffAt n 0 0 (fun _ => r) P := by
  unfold SurfaceContDiffAt; rw [chartCoeff_const]; exact contDiffAt_const

theorem SurfaceContDiffAt.zero : S.SurfaceContDiffAt n p q (fun _ => 0) P := by
  unfold SurfaceContDiffAt; rw [chartCoeff_zero]; exact contDiffAt_const

theorem SurfaceContDiffAt.add (h : S.SurfaceContDiffAt n p q a P) (h' : S.SurfaceContDiffAt n p q b P) : S.SurfaceContDiffAt n p q (fun Q => a Q + b Q) P := by
  unfold SurfaceContDiffAt; rw [chartCoeff_add]; exact ContDiffAt.add h h'

theorem SurfaceContDiffAt.sub (h : S.SurfaceContDiffAt n p q a P) (h' : S.SurfaceContDiffAt n p q b P) : S.SurfaceContDiffAt n p q (fun Q => a Q - b Q) P := by
  unfold SurfaceContDiffAt; rw [chartCoeff_sub₂]; exact ContDiffAt.sub h h'

theorem SurfaceContDiffAt.const_mul (h : S.SurfaceContDiffAt n p q a P) (r : ℂ) : S.SurfaceContDiffAt n p q (fun Q => r * a Q) P := by
  unfold SurfaceContDiffAt; rw [chartCoeff_const_mul₂]; exact contDiffAt_const.mul h

theorem SurfaceContDiffAt.sum {ι : Type*} (s : Finset ι) (F : ι → S.C → ℂ) (h : ∀ i ∈ s, S.SurfaceContDiffAt n p q (F i) P) :
    S.SurfaceContDiffAt n p q (fun Q => ∑ i ∈ s, F i Q) P :=
  basic_sum_induct s F (fun a => S.SurfaceContDiffAt n p q a P) SurfaceContDiffAt.zero (fun _ _ hf hg => hf.add hg) h

theorem SurfaceContDiffAt.mul (h : S.SurfaceContDiffAt n p q a P) (h' : S.SurfaceContDiffAt n p' q' b P) : S.SurfaceContDiffAt n (p + p') (q + q') (fun Q => a Q * b Q) P :=
  ContDiffAt.congr_of_eventuallyEq (ContDiffAt.mul h h') chartCoeff_mul

theorem SurfaceContDiffAt.fun_mul (h : S.SurfaceContDiffAt n 0 0 a P) (h' : S.SurfaceContDiffAt n p q b P) : S.SurfaceContDiffAt n p q (fun Q => a Q * b Q) P := by
  unfold SurfaceContDiffAt; rw [chartCoeff_function_mul]; exact ContDiffAt.mul h h'

theorem SurfaceContDiffAt.inv (h : S.SurfaceContDiffAt n p q a P) (h0 : a P ≠ 0) : S.SurfaceContDiffAt n (-p) (-q) (fun Q => (a Q)⁻¹) P := by
  unfold SurfaceContDiffAt; rw [chartCoeff_inv]; exact ContDiffAt.inv h (by rw [chartCoeff_center]; exact h0)

theorem SmoothAt.eventually (h : S.SmoothAt p q a P) : ∀ᶠ Q in 𝓝 P, S.SmoothAt p q a Q := by
  apply basic_ev_of P
  filter_upwards [Filter.Eventually.eventually_nhds h, basic_tgt P] with u hu hu'
  exact (basic_smoothAt_loc hu').2 hu

theorem SmoothAt.congr (h : S.SmoothAt p q a P) (e : a =ᶠ[𝓝 P] b) : S.SmoothAt p q b P := by
  unfold SmoothAt at *
  filter_upwards [h, (chartCoeff_congr (p := p) (q := q) e).eventually_nhds] with u hu hu'
  exact hu.congr_of_eventuallyEq (Filter.EventuallyEq.symm hu')

theorem SmoothAt.const (r : ℂ) : S.SmoothAt 0 0 (fun _ => r) P := by
  unfold SmoothAt; rw [chartCoeff_const]; exact Eventually.of_forall fun _ => contDiffAt_const

theorem SmoothAt.zero : S.SmoothAt p q (fun _ => 0) P := by
  unfold SmoothAt; rw [chartCoeff_zero]; exact Eventually.of_forall fun _ => contDiffAt_const

theorem SmoothAt.add (h : S.SmoothAt p q a P) (h' : S.SmoothAt p q b P) : S.SmoothAt p q (fun Q => a Q + b Q) P := by
  unfold SmoothAt at *; rw [chartCoeff_add]
  filter_upwards [h, h'] with u hu hu' using hu.add hu'

theorem SmoothAt.sub (h : S.SmoothAt p q a P) (h' : S.SmoothAt p q b P) : S.SmoothAt p q (fun Q => a Q - b Q) P := by
  unfold SmoothAt at *; rw [chartCoeff_sub₂]
  filter_upwards [h, h'] with u hu hu' using hu.sub hu'

theorem SmoothAt.const_mul (h : S.SmoothAt p q a P) (r : ℂ) : S.SmoothAt p q (fun Q => r * a Q) P := by
  unfold SmoothAt at *; rw [chartCoeff_const_mul₂]
  filter_upwards [h] with u hu using contDiffAt_const.mul hu

theorem SmoothAt.sum {ι : Type*} (s : Finset ι) (F : ι → S.C → ℂ) (h : ∀ i ∈ s, S.SmoothAt p q (F i) P) :
    S.SmoothAt p q (fun Q => ∑ i ∈ s, F i Q) P :=
  basic_sum_induct s F (fun a => S.SmoothAt p q a P) SmoothAt.zero (fun _ _ hf hg => hf.add hg) h

theorem SmoothAt.mul (h : S.SmoothAt p q a P) (h' : S.SmoothAt p' q' b P) :
    S.SmoothAt (p + p') (q + q') (fun Q => a Q * b Q) P := by
  unfold SmoothAt at *
  filter_upwards [h, h', (chartCoeff_mul (S := S) (p := p) (p' := p') (q := q) (q' := q') (a := a) (b := b)
    (P := P)).eventually_nhds] with u hu hu' e
  exact (hu.mul hu').congr_of_eventuallyEq e

theorem SmoothAt.fun_mul (h : S.SmoothAt 0 0 a P) (h' : S.SmoothAt p q b P) : S.SmoothAt p q (fun Q => a Q * b Q) P := by
  unfold SmoothAt at *; rw [chartCoeff_function_mul]
  filter_upwards [h, h'] with u hu hu' using hu.mul hu'

theorem SmoothAt.inv (h : S.SmoothAt p q a P) (h0 : a P ≠ 0) : S.SmoothAt (-p) (-q) (fun Q => (a Q)⁻¹) P := by
  unfold SmoothAt at *; rw [chartCoeff_inv]
  have hc : ContinuousAt (S.rd p q a P) (S.pt P) := h.self_of_nhds.continuousAt
  filter_upwards [h, hc.eventually_ne (by rw [chartCoeff_center]; exact h0)] with u hu hu' using hu.inv hu'

end Surf
end AbcNumberFields.Torelli
