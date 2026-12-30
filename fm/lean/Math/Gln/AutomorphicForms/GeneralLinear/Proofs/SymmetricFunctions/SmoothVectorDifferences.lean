import Mathlib

open Filter Set MeasureTheory
open scoped Classical Topology FourierTransform RealInnerProductSpace SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothVectorOrbitMap

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (π : Aˣ →* (V →L[ℂ] V))

def orb (v : V) (m : A) : V := if h : IsUnit m then π h.unit v else 0
def ht (g : Aˣ) : ℝ := 1 + ‖(g : A)‖ + ‖((g⁻¹ : Aˣ) : A)‖
def Mod : Prop := ∃ (C : ℝ) (N : ℕ), ∀ g, ‖π g‖ ≤ C * ht g ^ N
def IsSmoothVector₂ (v : V) : Prop := ∀ r : ℕ, ContDiffAt ℝ r (orb π v) 1

omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
theorem orb_unit (v) (g : Aˣ) : orb π v g = π g v := by simp [orb]
omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
theorem orb_mul (v) (g h : Aˣ) (m : A) : orb π v (g * m * h) = π g (orb π (π h v) m) := by
  by_cases c : IsUnit m
  · obtain ⟨u, rfl⟩ := c
    rw [← Units.val_mul, ← Units.val_mul, orb_unit, orb_unit, map_mul, map_mul]; rfl
  · rw [orb, orb, dif_neg c, dif_neg (by simpa using c), map_zero]
omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
theorem orb_one (v) : orb π v 1 = v := (orb_unit π v 1).trans (by simp)
theorem nh (g : Aˣ) : ∀ᶠ m in 𝓝 (g : A), IsUnit m := have := FiniteDimensional.complete ℝ A; g.nhds
theorem cAt {Y : Type} [TopologicalSpace Y] {f : A → Y} (h : Continuous fun g : Aˣ => f g) (g : Aˣ) : ContinuousAt f g :=
  have := FiniteDimensional.complete ℝ A; Units.isOpenEmbedding_val.continuousAt_iff.1 h.continuousAt
omit [FiniteDimensional ℝ A] in
theorem IsSmoothVector₂.at {π : Aˣ →* (V →L[ℂ] V)} {v} (h : IsSmoothVector₂ π v) (g : Aˣ) (r : ℕ) : ContDiffAt ℝ r (orb π v) g := by
  rw [show orb π v = fun m => (π g).restrictScalars ℝ (orb π v (↑g⁻¹ * m)) from funext fun m => by
    simpa using orb_mul π v g 1 (↑g⁻¹ * m)]
  exact (ContinuousLinearMap.contDiff _).contDiffAt.comp _ (ContDiffAt.comp (g := orb π v) (f := fun m : A => ↑g⁻¹ * m) _
    (by simpa using h r) (contDiffAt_const.mul contDiffAt_id))

open ContinuousLinearMap in
def dπ : Aˣ →* (V × (A →L[ℝ] V) →L[ℂ] V × (A →L[ℝ] V)) where
  toFun g := (π g).prodMap
    { toFun := fun L => ((π g).restrictScalars ℝ).comp (L.comp (mulLeftRight ℝ A ↑g⁻¹ g))
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp
      cont := continuous_const.clm_comp (continuous_id.clm_comp continuous_const) }
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [mul_assoc]
def OrbitDerivativeGraph : Submodule ℂ (V × (A →L[ℝ] V)) where
  carrier := {p | HasFDerivAt (orb π p.1) p.2 1}
  add_mem' {p q} hp hq := (HasFDerivAt.add hp hq).congr_of_eventuallyEq (.of_forall fun m => by
    simp only [orb, Pi.add_apply]; split_ifs <;> simp)
  zero_mem' := (hasFDerivAt_const 0 1).congr_of_eventuallyEq (.of_forall fun m => by simp [orb])
  smul_mem' c p hp := (HasFDerivAt.const_smul hp c).congr_of_eventuallyEq (.of_forall fun m => by
    simp only [orb, Pi.smul_apply]; split_ifs <;> simp)
def ContinuousVectors : Submodule ℂ V where
  carrier := {v | Continuous fun g => π g v}
  add_mem' a b := (Continuous.add a b).congr fun g => by simp
  zero_mem' := by simpa only [mem_setOf_eq, map_zero] using continuous_const
  smul_mem' c v a := (Continuous.const_smul a c).congr fun g => by simp
variable {π}
omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
theorem apply_mem_continuousVectors (g v) (h : v ∈ ContinuousVectors π) : π g v ∈ ContinuousVectors π :=
  (Continuous.comp h (continuous_mul_const g)).congr fun x => by simp
omit [FiniteDimensional ℝ A] in
theorem IsSmoothVector₂.cs {v} (h : IsSmoothVector₂ π v) : v ∈ ContinuousVectors π := continuous_iff_continuousAt.2 fun g => by
  simpa only [Function.comp_def, orb_unit] using (h.at g 0).continuousAt.comp Units.continuous_val.continuousAt
omit [FiniteDimensional ℝ A] in
theorem IsSmoothVector₂.tr {v} (h : IsSmoothVector₂ π v) (g) : IsSmoothVector₂ π (π g v) := fun r => by
  rw [show orb π (π g v) = fun m => orb π v (m * g) from funext fun m => by simpa using (orb_mul π v 1 g m).symm]
  exact ContDiffAt.comp (g := orb π v) (f := fun m : A => m * g) _ (by simpa using h.at g r) (contDiffAt_id.mul contDiffAt_const)
omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
theorem Mod.cs (h : Mod π) : IsClosed (ContinuousVectors π : Set V) := IsSeqClosed.isClosed fun p q hp hq => by
  obtain ⟨C, N, h2⟩ := h
  have h0 : ∀ g : Aˣ, 0 < ht g ^ N := fun g => by unfold ht; positivity
  have c : Continuous fun g : Aˣ => ht g ^ N := by unfold ht; fun_prop
  have := TendstoUniformly.continuous (F := fun n g => (ht g ^ N)⁻¹ • π g (p n)) (f := fun g => (ht g ^ N)⁻¹ • π g q)
    (Metric.tendstoUniformly_iff.2 fun δ d0 => ((((tendsto_iff_norm_sub_tendsto_zero.1 hq).const_mul C).eventually
      (gt_mem_nhds (by simpa using d0))).mono fun n hn g => by
        rw [dist_eq_norm', ← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 (h0 g)).le, inv_mul_lt_iff₀ (h0 g)]
        exact ((π g).le_of_opNorm_le (h2 g) _).trans_lt (by nlinarith [h0 g])))
    (.of_forall fun n => (c.inv₀ fun g => (h0 g).ne').smul (hp n))
  exact (c.smul this).congr fun g => smul_inv_smul₀ (h0 g).ne' _
omit [FiniteDimensional ℝ A] in
theorem dpi_mem_DS {p} (h : p ∈ OrbitDerivativeGraph π) (g) : dπ π g p ∈ OrbitDerivativeGraph π :=
  (((π g).restrictScalars ℝ).hasFDerivAt.comp 1 (HasFDerivAt.comp 1 (by simpa using show HasFDerivAt (orb π p.1) p.2 1 from h)
    (ContinuousLinearMap.mulLeftRight ℝ A ↑g⁻¹ g).hasFDerivAt)).congr_of_eventuallyEq (.of_forall fun m => by
      show orb π (π g p.1) m = π g (orb π p.1 (↑g⁻¹ * m * g))
      rw [orb_mul, ← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
variable (π) in
def dd (p : V × (A →L[ℝ] V)) (m : A) : A →L[ℝ] V :=
  (orb (dπ π) p m).2.comp ((ContinuousLinearMap.mul ℝ A).flip (Ring.inverse m))
omit [FiniteDimensional ℝ A] in
theorem hasFDerivAt_orb_of_mem_DS {p} (h : p ∈ OrbitDerivativeGraph π) {m} (c : IsUnit m) : HasFDerivAt (orb π p.1) (dd π p m) m := by
  obtain ⟨g, rfl⟩ := c
  rw [dd, orb_unit, Ring.inverse_unit]
  exact (HasFDerivAt.comp (g : A) (by simpa using show HasFDerivAt (orb π (π g p.1)) (dπ π g p).2 1 from dpi_mem_DS h g)
    ((ContinuousLinearMap.mul ℝ A).flip ↑g⁻¹).hasFDerivAt).congr_of_eventuallyEq
    (.of_forall fun m => by simpa using orb_mul π p.1 1 g (m * ↑g⁻¹))
theorem Mod.jt {Y : Type} [TopologicalSpace Y] (h : Mod π) {c : Y → Aˣ} {f : Y → V} (hc : Continuous c) (hf : Continuous f)
    (h1 : ∀ y, f y ∈ ContinuousVectors π) : Continuous fun y => π (c y) (f y) := by
  obtain ⟨C, N, h2⟩ := h
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have a : Continuous fun y => C * ht (c y) ^ N * ‖f y - f y₀‖ := by unfold ht; fun_prop
  have b := (squeeze_zero_norm (fun y => ((π (c y)).le_of_opNorm_le (h2 _) (f y - f y₀))) (by simpa using a.tendsto y₀)).add
    ((Continuous.comp (h1 y₀) hc).tendsto y₀)
  simpa [ContinuousAt] using b
theorem Mod.d (h : Mod π) : Mod (dπ π) := by
  obtain ⟨C, N, h2⟩ := h
  refine ⟨C, N + 2, fun g => ?_⟩
  have a := norm_nonneg (g : A)
  have b := norm_nonneg ((g⁻¹ : Aˣ) : A)
  have c := (norm_nonneg _).trans (h2 g)
  rw [pow_add, ← mul_assoc]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => norm_prod_le_iff.2 ⟨((π g).le_of_opNorm_le (h2 g) _).trans
    (mul_le_mul (le_mul_of_one_le_right c (by unfold ht; nlinarith)) (norm_fst_le p) (norm_nonneg _) (by positivity)), ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc, mul_comm (_ ^ 2)]
  exact mul_le_mul (h2 g) ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_snd_le p)
    ((ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le _ _ _ _).trans (by unfold ht; nlinarith)) (norm_nonneg _)
    (norm_nonneg _))) (norm_nonneg _) c
theorem Mod.loc (h : Mod π) : ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ m ∈ Metric.ball (1 : A) ε, IsUnit m ∧ ∀ p q, ‖dd π p m - dd π q m‖ ≤ K * ‖p - q‖ := by
  obtain ⟨C, N, h2⟩ := h.d
  have a := cAt (f := fun m : A => C * (1 + ‖m‖ + ‖Ring.inverse m‖) ^ N * ‖(ContinuousLinearMap.mul ℝ A).flip (Ring.inverse m)‖)
    (by simp only [Ring.inverse_unit]; fun_prop) 1
  obtain ⟨K, hK⟩ := a.isBoundedUnder_le
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 ((nh (1 : Aˣ)).and (eventually_map.1 hK))
  refine ⟨max K 1, ε, by positivity, e0, fun m hm => ⟨(he m hm).1, fun p q => ?_⟩⟩
  obtain ⟨⟨g, rfl⟩, b⟩ := he m hm
  rw [dd, dd, orb_unit, orb_unit, ← ContinuousLinearMap.sub_comp, ← Prod.snd_sub, ← map_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right ((norm_snd_le _).trans
    (ContinuousLinearMap.le_of_opNorm_le _ (h2 g) _)) (norm_nonneg _)).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_trans (by simpa only [Ring.inverse_unit, ht] using b) (le_max_left _ _)) (norm_nonneg _)
theorem Mod.closed (h : Mod π) : IsClosed (OrbitDerivativeGraph π : Set (V × (A →L[ℝ] V))) := IsSeqClosed.isClosed fun p q hp hq => by
  obtain ⟨K, ε, K0, e0, he⟩ := h.loc
  have := hasFDerivAt_of_tendstoUniformlyOn (f := fun n => orb π (p n).1) (g := orb π q.1) (f' := fun n => dd π (p n)) (g' := dd π q)
    Metric.isOpen_ball (Metric.tendstoUniformlyOn_iff.2 fun δ d0 => (Metric.tendsto_nhds.1 hq (δ / K) (by positivity)).mono
      fun n hn m hm => by
        rw [dist_eq_norm, lt_div_iff₀' K0] at hn
        rw [dist_eq_norm']
        exact ((he m hm).2 _ _).trans_lt hn) (fun n m hm => hasFDerivAt_orb_of_mem_DS (hp n) (he m hm).1) (fun m hm => by
      obtain ⟨g, rfl⟩ := (he m hm).1
      simp only [orb_unit]
      exact ((π g).continuous.tendsto _).comp hq.fst_nhds) (Metric.mem_ball_self e0)
  rwa [show dd π q 1 = q.2 by rw [dd, orb_one]; ext; simp] at this
theorem up {p} (h : p ∈ OrbitDerivativeGraph π) {r : ℕ} (c : ContDiffAt ℝ r (orb (dπ π) p) 1) : ContDiffAt ℝ (r + 1 : ℕ) (orb π p.1) 1 :=
  have := FiniteDimensional.complete ℝ A
  contDiffAt_succ_iff_hasFDerivAt.2 ⟨dd π p, ⟨_, nh (1 : Aˣ), fun _ => hasFDerivAt_orb_of_mem_DS h⟩, c.snd.clm_comp
    ((ContinuousLinearMap.contDiff _).contDiffAt.comp _ (contDiffAt_ringInverse ℝ (1 : Aˣ)))⟩
theorem IsSmoothVector₂.lift {v} (h : IsSmoothVector₂ π v) : ∃ L, (v, L) ∈ OrbitDerivativeGraph π ∧ IsSmoothVector₂ (dπ π) (v, L) := by
  have d : (v, fderiv ℝ (orb π v) 1) ∈ OrbitDerivativeGraph π := ((h 1).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, d, fun r => ((h r).prodMk (((h (r + 1)).fderiv_right (by simp)).clm_comp
    ((ContinuousLinearMap.mul ℝ A).flip.contDiff.contDiffAt))).congr_of_eventuallyEq ((nh (1 : Aˣ)).mono ?_)⟩
  rintro _ ⟨g, rfl⟩
  simp only [(hasFDerivAt_orb_of_mem_DS d g.isUnit).fderiv, dd, orb_unit, Ring.inverse_unit]
  exact Prod.ext rfl (by ext; simp)

theorem fd (M : ℕ) : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (π : Aˣ →* (V →L[ℂ] V)) (v : V), Mod π → IsSmoothVector₂ π v →
    ∃ C ε : ℝ, 0 < ε ∧ ∀ g : Aˣ, ‖(g : A) - 1‖ < ε → ‖((π g - 1) ^ M) v‖ ≤ C * ‖(g : A) - 1‖ ^ M := by
  induction M with
  | zero => exact fun V _ _ π v _ _ => ⟨‖v‖, 1, one_pos, by simp⟩
  | succ M ih =>
    intro V _ _ π v h s
    obtain ⟨L, d, s⟩ := s.lift
    obtain ⟨C, ε, e0, hC⟩ := ih _ _ _ h.d s
    obtain ⟨K, δ, K0, d0, he⟩ := h.loc
    refine ⟨K * C, min ε δ, lt_min e0 d0, fun g hg => ?_⟩
    have a : ∀ j : ℕ, ((dπ π g - 1) ^ j) (v, L) ∈ OrbitDerivativeGraph π ∧ (((dπ π g - 1) ^ j) (v, L)).1 = ((π g - 1) ^ j) v := fun j => by
      induction j with
      | zero => exact ⟨d, rfl⟩
      | succ j b => rw [pow_succ', pow_succ']; exact ⟨sub_mem (dpi_mem_DS b.1 g) b.1, congrArg (fun x => π g x - x) b.2⟩
    have := (convex_ball (1 : A) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := K * ‖((dπ π g - 1) ^ M) (v, L) - 0‖)
      (fun m hm => (hasFDerivAt_orb_of_mem_DS (a M).1 (he m hm).1).hasFDerivWithinAt) (fun m hm => by
        simpa only [show dd π 0 m = 0 by simp [dd, orb], sub_zero] using (he m hm).2 _ 0)
      (Metric.mem_ball_self d0) (mem_ball_iff_norm.2 (lt_min_iff.1 hg).2)
    rw [orb_unit, orb_one, (a M).2, sub_zero] at this
    rw [pow_succ', pow_succ, ← mul_assoc, mul_assoc K]
    exact this.trans (by gcongr; exact hC g (lt_min_iff.1 hg).1)

end GeneralLinearForms.Proofs₂.SmoothVectorOrbitMap
