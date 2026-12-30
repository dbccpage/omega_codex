import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors.SmoothClosure

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {z : ℂ} {P : S.C} {a b : S.C → ℂ} {p q p' q' : ℤ} {n : ℕ}

theorem basic_tendsto_loc (P : S.C) : Tendsto (S.loc P) (𝓝 (S.pt P)) (𝓝 P) := (map_loc_nhds P).le

theorem HolAt.smoothAt (h : S.HolAt p a P) : S.SmoothAt p 0 a P := by
  filter_upwards [AnalyticAt.eventually_analyticAt h] with u hu using hu.contDiffAt.restrict_scalars ℝ

theorem HolAt.merAt (h : S.HolAt p a P) : S.IsMeromorphicTensorAt p a P := AnalyticAt.meromorphicAt h

theorem SmoothAt.surfaceContDiffAt_of_smoothAt (h : S.SmoothAt p q a P) (n : ℕ) : S.SurfaceContDiffAt n p q a P :=
  ContDiffAt.of_le (Filter.Eventually.self_of_nhds h) (by exact_mod_cast le_top)

theorem smoothAt_of_surfaceContDiffAt (h : ∀ᶠ Q in 𝓝 P, ∀ n, S.SurfaceContDiffAt n p q a Q) : S.SmoothAt p q a P := by
  have h' := (basic_tendsto_loc P).eventually h
  filter_upwards [h', basic_tgt P] with u hu hu'
  exact contDiffAt_infty.2 fun m => (surfaceContDiffAt_loc_iff hu').1 (hu m)

theorem SurfaceContDiffAt.of_le (h : S.SurfaceContDiffAt n p q a P) {m : ℕ} (hm : m ≤ n) : S.SurfaceContDiffAt m p q a P :=
  ContDiffAt.of_le h (by exact_mod_cast hm)

theorem SurfaceContDiffAt.continuousAt (h : S.SurfaceContDiffAt n 0 0 a P) : ContinuousAt a P := by
  have h1 : ContinuousAt (fun u => a (S.loc P u)) (S.pt P) := by
    have := ContDiffAt.continuousAt h; rwa [chartCoeff_type_zero_zero] at this
  refine (ContinuousAt.comp_of_eq h1 ((chartAt ℂ P).continuousAt (mem_chart_source ℂ P)) rfl).congr ?_
  filter_upwards [(chartAt ℂ P).open_source.mem_nhds (mem_chart_source ℂ P)] with Q hQ
  simp [loc, (chartAt ℂ P).left_inv hQ]

theorem surfaceContDiffAt_zero_of_continuous (h : ∀ᶠ Q in 𝓝 P, ContinuousAt a Q) : S.SurfaceContDiffAt 0 0 0 a P := by
  have h' := (basic_tendsto_loc P).eventually h
  unfold SurfaceContDiffAt
  rw [chartCoeff_type_zero_zero]
  simp only [Nat.cast_zero]
  rw [contDiffAt_zero]
  refine ⟨_, Filter.inter_mem h' (basic_tgt P), fun u hu => ?_⟩
  exact (ContinuousAt.comp_of_eq hu.1 ((chartAt ℂ P).continuousAt_symm hu.2) rfl).continuousWithinAt

theorem SurfaceContDiffAt.eventually_ne (h : S.SurfaceContDiffAt n p q a P) (h0 : a P ≠ 0) : ∀ᶠ Q in 𝓝 P, a Q ≠ 0 := by
  apply basic_ev_of P
  filter_upwards [(ContDiffAt.continuousAt h).eventually_ne (by rw [chartCoeff_center]; exact h0)] with u hu
  intro e; apply hu; simp [rd, pull, e]

theorem SurfaceContDiffAt.eq_of_frequently (h : S.SurfaceContDiffAt n p q a P) (h' : S.SurfaceContDiffAt n p q b P) (e : ∃ᶠ Q in 𝓝 P, a Q = b Q) :
    a P = b P := by
  rw [← map_loc_nhds P, frequently_map] at e
  have e' : ∃ᶠ u in 𝓝 (S.pt P), S.rd p q a P u = S.rd p q b P u :=
    e.mono fun u hu => by simp [rd, pull, hu]
  have := tendsto_nhds_unique_of_frequently_eq (ContDiffAt.continuousAt h) (ContDiffAt.continuousAt h') e'
  rwa [chartCoeff_center, chartCoeff_center] at this

theorem chartCoeff_conj : S.rd q p (fun Q => conj (a Q)) P = fun u => conj (S.rd p q a P u) :=
  funext fun _ => pull_conj

theorem SurfaceContDiffAt.conj (h : S.SurfaceContDiffAt n p q a P) : S.SurfaceContDiffAt n q p (fun Q => conj (a Q)) P := by
  unfold SurfaceContDiffAt; rw [chartCoeff_conj]
  exact Complex.conjCLE.contDiff.contDiffAt.comp _ h

theorem SmoothAt.conj (h : S.SmoothAt p q a P) : S.SmoothAt q p (fun Q => conj (a Q)) P := by
  unfold SmoothAt at *; rw [chartCoeff_conj]
  filter_upwards [h] with u hu using Complex.conjCLE.contDiff.contDiffAt.comp _ hu

theorem SurfaceContDiffAt.comp {φ : ℂ → ℂ} (hφ : ContDiffAt ℝ n φ (a P)) (h : S.SurfaceContDiffAt n 0 0 a P) :
    S.SurfaceContDiffAt n 0 0 (fun Q => φ (a Q)) P := by
  unfold SurfaceContDiffAt at *
  have e : S.rd 0 0 (fun Q => φ (a Q)) P = fun u => φ (S.rd 0 0 a P u) := by simp [chartCoeff_type_zero_zero]
  rw [e]
  have : ContDiffAt ℝ n φ (S.rd 0 0 a P (S.pt P)) := by rw [chartCoeff_center]; exact hφ
  exact this.comp _ h

theorem HolAt.comp {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ (a P)) (h : S.HolAt 0 a P) : S.HolAt 0 (fun Q => φ (a Q)) P := by
  unfold HolAt at *
  have e : S.rd 0 0 (fun Q => φ (a Q)) P = fun u => φ (S.rd 0 0 a P u) := by simp [chartCoeff_type_zero_zero]
  rw [e]
  have : AnalyticAt ℂ φ (S.rd 0 0 a P (S.pt P)) := by rw [chartCoeff_center]; exact hφ
  exact this.comp h

theorem SurfaceContDiffAt.del (h : S.SurfaceContDiffAt (n + 1) 0 q a P) : S.SurfaceContDiffAt n 1 q (S.del q a) P :=
  (contDiffAt_wirtingerDz h).congr_of_eventuallyEq chartCoeff_del_eventuallyEq_dz

theorem SurfaceContDiffAt.delBar_surfaceContDiffAt (h : S.SurfaceContDiffAt (n + 1) p 0 a P) : S.SurfaceContDiffAt n p 1 (S.delBar₂ p a) P :=
  (contDiffAt_dzBar h).congr_of_eventuallyEq chartCoeff_delBar

theorem SmoothAt.del (h : S.SmoothAt 0 q a P) : S.SmoothAt 1 q (S.del q a) P := by
  unfold SmoothAt at *
  filter_upwards [h, (chartCoeff_del_eventuallyEq_dz (S := S) (q := q) (a := a) (P := P)).eventually_nhds] with u hu e
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  exact contDiffAt_infty.2 fun m => contDiffAt_wirtingerDz (hu.of_le (by exact_mod_cast le_top))

theorem SmoothAt.delBar_smoothAt (h : S.SmoothAt p 0 a P) : S.SmoothAt p 1 (S.delBar₂ p a) P := by
  unfold SmoothAt at *
  filter_upwards [h, (chartCoeff_delBar (S := S) (p := p) (a := a) (P := P)).eventually_nhds] with u hu e
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  exact contDiffAt_infty.2 fun m => contDiffAt_dzBar (hu.of_le (by exact_mod_cast le_top))

theorem HolAt.del (h : S.HolAt 0 a P) : S.HolAt 1 (S.del 0 a) P := by
  refine AnalyticAt.congr (AnalyticAt.deriv h) ?_
  filter_upwards [chartCoeff_del_eventuallyEq_dz (S := S) (q := 0) (a := a) (P := P), AnalyticAt.eventually_analyticAt h] with u e hu
  rw [e, dz_eq_deriv_of_holomorphic hu.differentiableAt]

theorem IsMeromorphicTensorAt.chartCoeff_del_eventuallyEq_deriv (h : S.IsMeromorphicTensorAt 0 a P) : S.rd 1 0 (S.del 0 a) P =ᶠ[𝓝[≠] (S.pt P)] deriv (S.rd 0 0 a P) := by
  filter_upwards [(_root_.AbcNumberFields.Torelli.Surf.chartCoeff_del_eventuallyEq_dz (S := S) (q := 0) (a := a) (P := P)).filter_mono nhdsWithin_le_nhds,
    MeromorphicAt.eventually_analyticAt h] with u e hu
  rw [e, dz_eq_deriv_of_holomorphic hu.differentiableAt]

theorem IsMeromorphicTensorAt.del (h : S.IsMeromorphicTensorAt 0 a P) : S.IsMeromorphicTensorAt 1 (S.del 0 a) P :=
  MeromorphicAt.congr (MeromorphicAt.deriv h) h.chartCoeff_del_eventuallyEq_deriv.symm

theorem IsMeromorphicTensorAt.eventually_holAt (h : S.IsMeromorphicTensorAt p a P) : ∀ᶠ Q in 𝓝[≠] P, S.HolAt p a Q := by
  apply eventually_nhdsNE_of_loc P
  filter_upwards [MeromorphicAt.eventually_analyticAt h, (basic_tgt P).filter_mono nhdsWithin_le_nhds] with u hu hu'
  exact (basic_holAt_loc hu').2 hu

theorem IsMeromorphicTensorAt.congrNE (h : S.IsMeromorphicTensorAt p a P) (e : a =ᶠ[𝓝[≠] P] b) : S.IsMeromorphicTensorAt p b P :=
  MeromorphicAt.congr h (chartCoeff_congr_punctured e)

theorem IsMeromorphicTensorAt.zpow (h : S.IsMeromorphicTensorAt p a P) (m : ℤ) : S.IsMeromorphicTensorAt (m * p) (fun Q => a Q ^ m) P := by
  have e : S.rd (m * p) 0 (fun Q => a Q ^ m) P = fun u => (S.rd p 0 a P u) ^ m := by
    funext u; simp only [rd, pull, zpow_zero, mul_one, mul_zpow]; rw [mul_comm m p, zpow_mul]
  unfold IsMeromorphicTensorAt; rw [e]; exact MeromorphicAt.zpow h m

theorem HolAt.delBar_eq_zero_of_holAt (h : S.HolAt p a P) : S.delBar₂ p a P = 0 := dzBar_eq_zero_of_holomorphic (AnalyticAt.differentiableAt h)

theorem holAt_of_delBar_eq_zero (h : S.SurfaceContDiffAt 1 p 0 a P) (h0 : ∀ᶠ Q in 𝓝 P, S.delBar₂ p a Q = 0) : S.HolAt p a P := by
  apply analyticAt_of_dzBar_eq_zero
  filter_upwards [ContDiffAt.eventually h (by simp), chartCoeff_delBar (S := S) (p := p) (a := a) (P := P),
    (basic_tendsto_loc P).eventually h0] with u hu e hz
  refine ⟨hu.differentiableAt (by simp), ?_⟩
  rw [← e]; simp [rd, pull, hz]

theorem del_congr (h : a =ᶠ[𝓝 P] b) : S.del q a P = S.del q b P := wirtingerDz_congr (chartCoeff_congr h)
theorem delBar_congr₂ (h : a =ᶠ[𝓝 P] b) : S.delBar₂ p a P = S.delBar₂ p b P := dzBar_congr (chartCoeff_congr h)

theorem del_add (h : S.SurfaceContDiffAt 1 0 q a P) (h' : S.SurfaceContDiffAt 1 0 q b P) :
    S.del q (fun Q => a Q + b Q) P = S.del q a P + S.del q b P := by
  unfold del; rw [chartCoeff_add]
  exact wirtingerDz_add (ContDiffAt.differentiableAt h (by simp)) (ContDiffAt.differentiableAt h' (by simp))

theorem delBar_add (h : S.SurfaceContDiffAt 1 p 0 a P) (h' : S.SurfaceContDiffAt 1 p 0 b P) :
    S.delBar₂ p (fun Q => a Q + b Q) P = S.delBar₂ p a P + S.delBar₂ p b P := by
  unfold delBar₂; rw [chartCoeff_add]
  exact dzBar_add (ContDiffAt.differentiableAt h (by simp)) (ContDiffAt.differentiableAt h' (by simp))

theorem chartCoeff_sum {ι : Type*} (s : Finset ι) (F : ι → S.C → ℂ) :
    S.rd p q (fun Q => ∑ i ∈ s, F i Q) P = fun u => ∑ i ∈ s, S.rd p q (F i) P u := by
  funext u; simp only [rd, pull, Finset.sum_mul]

theorem del_sum {ι : Type*} (s : Finset ι) (F : ι → S.C → ℂ) (h : ∀ i ∈ s, S.SurfaceContDiffAt 1 0 q (F i) P) :
    S.del q (fun Q => ∑ i ∈ s, F i Q) P = ∑ i ∈ s, S.del q (F i) P := by
  unfold del; rw [chartCoeff_sum]
  exact wirtingerDz_sum s _ fun i hi => ContDiffAt.differentiableAt (h i hi) (by simp)

theorem delBar_sum₂ {ι : Type*} (s : Finset ι) (F : ι → S.C → ℂ) (h : ∀ i ∈ s, S.SurfaceContDiffAt 1 p 0 (F i) P) :
    S.delBar₂ p (fun Q => ∑ i ∈ s, F i Q) P = ∑ i ∈ s, S.delBar₂ p (F i) P := by
  unfold delBar₂; rw [chartCoeff_sum]
  exact dzBar_sum s _ fun i hi => ContDiffAt.differentiableAt (h i hi) (by simp)

theorem del_const_mul (r : ℂ) : S.del q (fun Q => r * a Q) P = r * S.del q a P := by
  unfold del; rw [chartCoeff_const_mul₂]; exact wirtingerDz_const_mul r

theorem delBar_const_mul (r : ℂ) : S.delBar₂ p (fun Q => r * a Q) P = r * S.delBar₂ p a P := by
  unfold delBar₂; rw [chartCoeff_const_mul₂]; exact dzBar_const_mul r

theorem chartCoeff_mul_eventuallyEq_fun : S.rd (p + p') (q + q') (fun Q => a Q * b Q) P =ᶠ[𝓝 (S.pt P)]
    fun u => S.rd p q a P u * S.rd p' q' b P u := chartCoeff_mul

theorem del_mul (h : S.SurfaceContDiffAt 1 0 q a P) (h' : S.SurfaceContDiffAt 1 0 q' b P) :
    S.del (q + q') (fun Q => a Q * b Q) P = S.del q a P * b P + a P * S.del q' b P := by
  unfold del
  have e := chartCoeff_mul_eventuallyEq_fun (S := S) (p := 0) (p' := 0) (q := q) (q' := q') (a := a) (b := b) (P := P)
  rw [add_zero] at e
  rw [wirtingerDz_congr e, dz_mul (ContDiffAt.differentiableAt h (by simp)) (ContDiffAt.differentiableAt h' (by simp)),
    chartCoeff_center, chartCoeff_center]

theorem delBar_mul₂ (h : S.SurfaceContDiffAt 1 p 0 a P) (h' : S.SurfaceContDiffAt 1 p' 0 b P) :
    S.delBar₂ (p + p') (fun Q => a Q * b Q) P = S.delBar₂ p a P * b P + a P * S.delBar₂ p' b P := by
  unfold delBar₂
  have e := chartCoeff_mul_eventuallyEq_fun (S := S) (p := p) (p' := p') (q := 0) (q' := 0) (a := a) (b := b) (P := P)
  rw [add_zero] at e
  rw [dzBar_congr e, dzBar_mul (ContDiffAt.differentiableAt h (by simp)) (ContDiffAt.differentiableAt h' (by simp)),
    chartCoeff_center, chartCoeff_center]

theorem del_conj : S.del p (fun Q => conj (a Q)) P = conj (S.delBar₂ p a P) := by
  unfold del delBar₂; rw [chartCoeff_conj]; exact wirtingerDz_conj

theorem delBar_conj : S.delBar₂ q (fun Q => conj (a Q)) P = conj (S.del q a P) := by
  unfold del delBar₂; rw [chartCoeff_conj]; exact dzBar_conj

theorem del_delBar_eq_laplacian (h : S.SurfaceContDiffAt 2 0 0 a P) : S.del 1 (S.delBar₂ 0 a) P = S.lap a P := by
  show dz (S.rd 0 1 (S.delBar₂ 0 a) P) (S.pt P) = dzBar (S.rd 1 0 (S.del 0 a) P) (S.pt P)
  rw [wirtingerDz_congr (chartCoeff_delBar (S := S) (p := 0) (a := a) (P := P)),
    dzBar_congr (chartCoeff_del_eventuallyEq_dz (S := S) (q := 0) (a := a) (P := P))]
  exact dz_dzBar_comm h

theorem del_comp {φ : ℂ → ℂ} (hφ : DifferentiableAt ℝ φ (a P)) (h : S.HolAt 0 a P) :
    S.del 0 (fun Q => φ (a Q)) P = dz φ (a P) * S.del 0 a P := by
  unfold del
  have e : S.rd 0 0 (fun Q => φ (a Q)) P = fun u => φ (S.rd 0 0 a P u) := by simp [chartCoeff_type_zero_zero]
  have hφ' : DifferentiableAt ℝ φ (S.rd 0 0 a P (S.pt P)) := by rw [chartCoeff_center]; exact hφ
  have hd : DifferentiableAt ℂ (S.rd 0 0 a P) (S.pt P) := AnalyticAt.differentiableAt h
  rw [e, dz_comp_holomorphic hφ' hd, dz_eq_deriv_of_holomorphic hd, chartCoeff_center]

theorem delBar_comp {φ : ℂ → ℂ} (hφ : DifferentiableAt ℝ φ (a P)) (h : S.HolAt 0 a P) :
    S.delBar₂ 0 (fun Q => φ (a Q)) P = dzBar φ (a P) * conj (S.del 0 a P) := by
  unfold del delBar₂
  have e : S.rd 0 0 (fun Q => φ (a Q)) P = fun u => φ (S.rd 0 0 a P u) := by simp [chartCoeff_type_zero_zero]
  have hφ' : DifferentiableAt ℝ φ (S.rd 0 0 a P (S.pt P)) := by rw [chartCoeff_center]; exact hφ
  have hd : DifferentiableAt ℂ (S.rd 0 0 a P) (S.pt P) := AnalyticAt.differentiableAt h
  rw [e, dzBar_comp_holomorphic hφ' hd, dz_eq_deriv_of_holomorphic hd, chartCoeff_center]

end Surf
end AbcNumberFields.Torelli
