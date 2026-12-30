import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace Grand.Ball.Gap
open MeasureTheory Filter Topology Set
open Real (Angle)

instance instCompactSpaceAngle : CompactSpace Angle := have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩; inferInstanceAs (CompactSpace (AddCircle _))

attribute [fun_prop] Real.Angle.continuous_cos Real.Angle.continuous_sin Real.Angle.continuous_coe

theorem norm_angle {t : ℝ} (h : |t| ≤ Real.pi) : ‖(t : Angle)‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').2 (by rw [abs_of_pos Real.two_pi_pos]; linarith)

theorem abs_toReal (θ : Angle) : |θ.toReal| = ‖θ‖ := by rw [← norm_angle θ.abs_toReal_le_pi, θ.coe_toReal]

theorem norm_sq_le_cos (θ : Angle) : 2 / Real.pi ^ 2 * ‖θ‖ ^ 2 ≤ 1 - θ.cos := by
  have := Real.cos_le_one_sub_mul_cos_sq θ.abs_toReal_le_pi
  rw [← abs_toReal, sq_abs, ← θ.cos_toReal]; linarith

theorem angle_eq_zero {θ : Angle} (h : ∀ k : ℕ, ‖k • θ‖ < 1) : θ = 0 := by
  by_contra n
  have p := norm_pos_iff.2 n
  have a := (div_le_iff₀ p).1 (Nat.le_ceil (1 / ‖θ‖))
  have b := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (one_div_pos.2 p).le) p
  have c := h 1
  have d := h ⌈1 / ‖θ‖⌉₊
  generalize ⌈1 / ‖θ‖⌉₊ = k at *
  rw [one_smul] at c
  rw [add_mul, one_div_mul_cancel p.ne'] at b
  have e : |k • θ.toReal| = k * ‖θ‖ := by simp [abs_toReal]
  rw [← θ.coe_toReal, ← Real.Angle.coe_nsmul, norm_angle] at d <;> linarith [Real.two_le_pi]

abbrev Dual (Q : Type*) [AddCommGroup Q] [TopologicalSpace Q] := Q →ₜ+ Angle

theorem exists_frequency {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (ξ : Dual E) :
    ∃ v : E, ∀ x, ξ x = (inner ℝ v x : ℝ) := by
  have cov : IsCoveringMap Real.Angle.coe := AddCircle.isCoveringMap_coe _
  obtain ⟨F, ⟨z, e⟩, u⟩ := cov.existsUnique_continuousMap_lifts (⟨ξ, ξ.continuous⟩ : C(E, Angle)) 0 0 (by simp)
  have e (x) : (F x : Angle) = ξ x := congrFun e x
  let f : E →+ ℝ := .mk' F fun x y => sub_eq_iff_eq_add.1 <|
    DFunLike.congr_fun (u ⟨fun x => F (x + y) - F y, by fun_prop⟩ ⟨by simp, by ext; simp [e]⟩) x
  exact ⟨(InnerProductSpace.toDual ℝ E).symm (f.toRealLinearMap F.continuous), fun x => by rw [InnerProductSpace.toDual_symm_apply, ← e]; rfl⟩

theorem frequency_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v w : E}
    (h : ∀ x, ((inner ℝ v x : ℝ) : Angle) = (inner ℝ w x : ℝ)) : v = w := by
  by_contra n
  have := sub_eq_zero.2 (h ((Real.pi / inner ℝ (v - w) (v - w)) • (v - w)))
  rw [← Real.Angle.coe_sub, ← inner_sub_left, inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.2 (sub_ne_zero.2 n))] at this
  exact Real.Angle.pi_ne_zero this

variable {Q : Type*} [AddCommGroup Q] [TopologicalSpace Q]

@[simp] theorem Dual.add_apply (ξ η : Dual Q) (x) : (ξ + η) x = ξ x + η x := rfl
@[simp] theorem Dual.neg_apply (ξ : Dual Q) (x) : (-ξ) x = -ξ x := rfl
def Dual.eval (x : Q) : Dual Q →+ Angle := .mk' (· x) fun _ _ => rfl
@[simp] theorem Dual.sub_apply (ξ η : Dual Q) (x) : (ξ - η) x = ξ x - η x := map_sub (eval x) ξ η
@[simp] theorem Dual.nsmul_apply (k : ℕ) (ξ : Dual Q) (x) : (k • ξ) x = k • ξ x := map_nsmul (eval x) k ξ

variable [IsTopologicalAddGroup Q] [LocallyCompactSpace Q]

theorem exists_bump {U : Set Q} {x} (h : U ∈ 𝓝 x) : ∃ f : C(Q, ℝ), HasCompactSupport f ∧ (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ∀ y ∉ U, f y = 0 := by
  obtain ⟨f, a, b, c, d⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x)) (isOpen_interior (s := U)).isClosed_compl
    (by simpa [mem_interior_iff_mem_nhds])
  exact ⟨f, c, fun y => (d y).1, a rfl, fun y n => b fun m => n (interior_subset m)⟩

theorem tendsto_integral_shift [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [IsFiniteMeasureOnCompacts μ] {f : C(Q, ℝ)} (c : HasCompactSupport f) :
    Tendsto (fun x => ∫ y, |f (y - x) - f y| ∂μ) (𝓝 0) (𝓝 0) := by
  obtain ⟨V, k, v⟩ := exists_compact_mem_nhds (0 : Q)
  have z {x y} (m : x ∈ V) (n : y ∉ (fun p : Q × Q => p.1 + p.2) '' tsupport f ×ˢ V) : f (y - x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => n ⟨(_, _), ⟨h, m⟩, by simp⟩
  simpa using ((continuousOn_integral_of_compact_support (μ := μ) (f := fun x y => |f (y - x) - f (y - 0)|) (s := V)
    ((IsCompact.prod c k).image continuous_add) (Continuous.continuousOn (by fun_prop))
    fun x y m n => by rw [z m n, z (mem_of_mem_nhds v) n]; simp).continuousAt v).tendsto

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (U : AddChar Q (E →L[ℂ] E))
  (iso : ∀ x v, ‖U x v‖ = ‖v‖) (con : ∀ v, Continuous fun x => U x v)
include iso con

theorem exists_smoothing {w : E} (n : w ≠ 0) : ∃ C : E →L[ℂ] E, C w ≠ 0 ∧ (∀ T, (∀ x, U x * T = T * U x) → T * C = C * T) ∧
    Tendsto (fun x => U x * C) (𝓝 0) (𝓝 C) := by
  borelize Q
  let μ : Measure Q := .addHaar
  let r : E →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)
  have r0 : 0 < r (U 0 w) := by rw [U.map_zero_eq_one]; exact re_inner_self_pos (𝕜 := ℂ).2 n
  obtain ⟨f, c, p, o, s⟩ := exists_bump ((r.continuous.comp (con w)).continuousAt.eventually (lt_mem_nhds r0))
  have i (v) : Integrable (fun y => f y • U y v) μ := (f.continuous.smul (con v)).integrable_of_hasCompactSupport c.smul_right
  have b (g : Q → ℝ) (v) : ‖∫ y, g y • U y v ∂μ‖ ≤ (∫ y, |g y| ∂μ) * ‖v‖ :=
    (norm_integral_le_integral_norm _).trans (by simp [norm_smul, iso, integral_mul_const])
  obtain ⟨C, e⟩ : ∃ C : E →L[ℂ] E, ∀ v, C v = ∫ y, f y • U y v ∂μ :=
    ⟨LinearMap.mkContinuous ⟨⟨fun v => ∫ y, f y • U y v ∂μ, fun u v => by simp [integral_add (i u) (i v)]⟩,
      fun a v => by simp [← integral_smul, smul_comm a]⟩ _ (b f), fun _ => rfl⟩
  refine ⟨C, fun z => ?_, fun T h => ?_, ?_⟩
  · have : 0 < ∫ y, f y * r (U y w) ∂μ := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) (by fun_prop) c.mul_right
      (fun y => (em (0 < r (U y w))).elim (fun h => mul_nonneg (p y) h.le) fun h => by simp [s y h]) (by rw [o, one_mul]; exact r0.ne')
    refine this.ne' ?_
    simpa [← e, z] using r.integral_comp_comm (i w)
  · ext v
    change T (C v) = C (T v)
    rw [e, e, ← T.integral_comp_comm (i v)]
    congr! 2 with y
    rw [T.map_smul_of_tower]; exact congrArg (f y • · v) (h y).symm
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) (tendsto_integral_shift μ c))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => le_of_eq_of_le (congrArg _ ?_) (b _ v)
    have k (y) : U x (f (y - x) • U (y - x) v) = f (y - x) • U y v := by
      rw [(U x).map_smul_of_tower]; exact congrArg (f (y - x) • · v) (by rw [← U.map_add_eq_mul]; simp : U x * U (y - x) = U y)
    have j := ((U x).integrable_comp (i v)).comp_sub_right x
    change U x (C v) - C v = _
    rw [e, ← (U x).integral_comp_comm (i v), ← integral_sub_right_eq_self _ x, ← integral_sub j (i v)]
    simp only [k, sub_smul]

theorem exists_dual_of_unitary {x v} (n : U x v ≠ v) : ∃ ξ : Dual Q, ξ x ≠ 0 := by
  obtain ⟨C, nz, co, lim⟩ := exists_smoothing U iso con (sub_ne_zero.2 n)
  have st (x) : star (U x) = U (-x) := left_inv_eq_right_inv ((U x).norm_map_iff_adjoint_comp_self.1 (iso x)) (by simp [← U.map_add_eq_mul])
  let A : StarSubalgebra ℂ (E →L[ℂ] E) := ⟨.centralizer ℂ (range U).centralizer,
    Set.star_mem_centralizer' fun _ => Set.star_mem_centralizer' (by rintro _ ⟨x, rfl⟩; exact ⟨_, (st x).symm⟩)⟩
  have : IsClosed (A : Set (E →L[ℂ] E)) := Set.isClosed_centralizer _
  let _ : CommCStarAlgebra A := { mul_comm a b := Subtype.ext <| Set.centralizer_centralizer_comm_of_comm (S := range U) (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -; rw [commute_iff_eq, ← U.map_add_eq_mul, add_comm, U.map_add_eq_mul]) _ a.2 _ b.2 }
  let u : AddChar Q A := ⟨fun x => ⟨U x, Set.subset_centralizer_centralizer ⟨x, rfl⟩⟩, Subtype.ext U.map_zero_eq_one, fun x y => Subtype.ext (U.map_add_eq_mul x y)⟩
  let c : A := ⟨C, fun T h => co T fun x => h _ ⟨x, rfl⟩⟩
  obtain ⟨φ, h⟩ : ∃ φ : WeakDual.characterSpace ℂ A, φ (c * (u x - 1)) ≠ 0 := by
    by_contra! h
    exact nz (congrArg (fun a : A => a.1 v) ((injective_iff_map_eq_zero _).1 (gelfandTransform_bijective A).1 _ (ContinuousMap.ext h)))
  rw [map_mul, map_sub, map_one, mul_ne_zero_iff] at h
  have inv (y) : φ (u (-y)) * φ (u y) = 1 := by rw [← map_mul, ← u.map_add_eq_mul]; simp
  have ne (y) : φ (u y) ≠ 0 := right_ne_zero_of_mul_eq_one (inv y)
  let ξ : Q →+ Angle := .mk' (fun y => (φ (u y)).arg) fun a b => by rw [u.map_add_eq_mul, map_mul, Complex.arg_mul_coe_angle (ne a) (ne b)]
  refine ⟨⟨ξ, continuous_of_continuousAt_zero ξ ((Complex.continuousAt_arg_coe_angle (ne 0)).comp (f := fun y => φ (u y)) ?_)⟩, fun z => h.2 ?_⟩
  · have : Tendsto (fun y => u y * c) (𝓝 0) (𝓝 c) := tendsto_subtype_rng.2 lim
    simpa [ContinuousAt, h.1] using (((map_continuous φ).tendsto _).comp this).div_const (φ c)
  · have a : (φ (u x)).arg = 0 := by simpa using Complex.arg_coe_angle_eq_iff_eq_toReal.1 z
    have b := inv x
    rw [show u (-x) = star (u x) from Subtype.ext (st x).symm, map_star] at b
    rw [← Complex.norm_mul_exp_arg_mul_I (φ (u x)), a]
    have : ‖φ (u x)‖ * ‖φ (u x)‖ = 1 := by simpa using congrArg norm b
    simp [show ‖φ (u x)‖ = 1 by nlinarith [norm_nonneg (φ (u x))]]

end

theorem exists_dual [T2Space Q] {x : Q} (n : x ≠ 0) : ∃ ξ : Dual Q, ξ x ≠ 0 := by
  borelize Q
  let μ : Measure Q := .addHaar
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let U : AddChar Q (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    ⟨fun y => (Lp.compMeasurePreservingₗᵢ ℂ (y + ·) (measurePreserving_add_left μ y)).toContinuousLinearMap,
      ContinuousLinearMap.ext fun v => Subtype.ext (zero_vadd Qᵈᵃᵃ v.1), fun a b => by
        refine ContinuousLinearMap.ext fun ⟨v, _⟩ => Subtype.ext ?_
        induction v using AEEqFun.induction_on with
        | H f _ => exact AEEqFun.mk_eq_mk.2 (.of_forall fun y => congrArg f (by simp only; abel))⟩
  obtain ⟨f, c, -, o, s⟩ := exists_bump (compl_singleton_mem_nhds n)
  have m : MemLp (fun y => (f y : ℂ)) 2 μ := (f.continuous.memLp_of_hasCompactSupport c).ofReal
  refine exists_dual_of_unitary U (fun _ _ => LinearIsometry.norm_map _ _) (fun v => (DomAddAct.continuous_mk (M := Q)).vadd (continuous_const (y := v)))
    (v := m.toLp) fun h => ?_
  have := (MemLp.toLp_eq_toLp_iff (m.comp_measurePreserving (measurePreserving_add_left μ x)) m).1 h
  simpa [o, s 0] using congrFun ((Continuous.ae_eq_iff_eq μ (by fun_prop) (by fun_prop)).1 this) 0

theorem mem_of_duals {H : AddSubgroup Q} (c : IsClosed (H : Set Q)) {x : Q} (h : ∀ ξ : Dual Q, (∀ y ∈ H, ξ y = 0) → ξ x = 0) : x ∈ H := by
  by_contra n
  obtain ⟨ξ, e⟩ := exists_dual (mt (QuotientAddGroup.eq_zero_iff (N := H) x).1 n)
  exact e (h (ξ.comp ⟨QuotientAddGroup.mk' H, continuous_quot_mk⟩) fun y m => (congrArg ξ ((QuotientAddGroup.eq_zero_iff y).2 m)).trans (map_zero ξ))

theorem eq_of_duals [T2Space Q] {x y : Q} (h : ∀ ξ : Dual Q, ξ x = ξ y) : x = y := by
  by_contra n
  obtain ⟨ξ, e⟩ := exists_dual (sub_ne_zero.2 n)
  simp [h] at e

end Grand.Ball.Gap
