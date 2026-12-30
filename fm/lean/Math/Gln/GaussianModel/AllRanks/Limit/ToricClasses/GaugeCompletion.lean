import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

namespace Grand.Limit.Build

open TensorProduct UniformSpace Filter Topology

structure Gauge (C : Type) [CommRing C] [Algebra ℝ C] where
  e : ℕ
  e_pos : 0 < e
  S : Submonoid C
  span (x : C) : x ∈ Submodule.span ℝ (S : Set C)

namespace Gauge

variable {C : Type} [CommRing C] [Algebra ℝ C] (g : Gauge C)

def σ : ℝ := (g.e : ℝ)⁻¹

theorem σ_pos : 0 < g.σ := inv_pos.2 (Nat.cast_pos.2 g.e_pos)
theorem rpow_pow {t : ℝ} (h : 0 ≤ t) : (t ^ g.σ) ^ g.e = t := Real.rpow_inv_natCast_pow h g.e_pos.ne'

def Pre (_ : Gauge C) : Type := ℂ ⊗[ℝ] C

instance : CommRing g.Pre := inferInstanceAs (CommRing (ℂ ⊗[ℝ] C))
instance : Algebra ℂ g.Pre := inferInstanceAs (Algebra ℂ (ℂ ⊗[ℝ] C))

private def pre : C →+* g.Pre := (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := C)).toRingHom

private theorem smul_pre (c : ℂ) (x : C) : c • g.pre x = (c ⊗ₜ[ℝ] x : ℂ ⊗[ℝ] C) := (tmul_eq_smul_one_tmul c x).symm

private theorem pre_smul (c : ℝ) (x : C) : g.pre (c • x) = (c : ℂ) • g.pre x :=
  ((smul_tmul c (1 : ℂ) x).symm.trans (by simp)).trans (g.smul_pre c x).symm

private theorem pre_induction {Q : g.Pre → Prop} (term : ∀ (c : ℂ) x, Q (c • g.pre x)) (add : ∀ x y, Q x → Q y → Q (x + y)) (x : g.Pre) : Q x :=
  TensorProduct.inductionOn (R := ℝ) (M := ℂ) (N := C) (motive := Q) x (fun c x => g.smul_pre c x ▸ term c x) add

private inductive GaugeBound : g.Pre → ℝ → Prop
  | term (c : ℂ) {s : C} : s ∈ g.S → GaugeBound (c • g.pre s) (‖c‖ ^ g.σ)
  | add {x y t t'} : GaugeBound x t → GaugeBound y t' → GaugeBound (x + y) (t + t')

variable {g} in
private theorem gaugeBound_nonneg {x t} (h : g.GaugeBound x t) : 0 ≤ t := by induction h <;> positivity

private theorem exists_gaugeBound (x : g.Pre) : ∃ t, g.GaugeBound x t := by
  refine g.pre_induction (Q := fun x => ∃ t, g.GaugeBound x t) (fun c x => ?_) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) x
  induction g.span x using Submodule.span_induction generalizing c with
  | mem s h => exact ⟨_, .term c h⟩
  | zero => exact ⟨_, by simpa only [map_zero, smul_zero, zero_smul] using GaugeBound.term (g := g) 0 (one_mem _)⟩
  | add x y _ _ a b => rw [map_add, smul_add]; exact ⟨_, (a c).choose_spec.add (b c).choose_spec⟩
  | smul a x _ h => rw [pre_smul, smul_smul]; exact h _

private def price (x : g.Pre) : ℝ := sInf {t | g.GaugeBound x t}

variable {g} in
private theorem price_hullGauge_le {x t} (h : g.GaugeBound x t) : g.price x ≤ t := csInf_le ⟨0, fun _ => gaugeBound_nonneg⟩ h

private theorem price_hullGauge_nonneg (x) : 0 ≤ g.price x := le_csInf (g.exists_gaugeBound x) fun _ => gaugeBound_nonneg

private theorem price_gaugeSeminorm_add_le (x y) : g.price (x + y) ≤ g.price x + g.price y :=
  sub_le_iff_le_add.1 <| le_csInf (g.exists_gaugeBound x) fun _ a => sub_le_comm.1 <| le_csInf (g.exists_gaugeBound y) fun _ b =>
    sub_le_iff_le_add'.2 (price_hullGauge_le (GaugeBound.add a b))

private theorem le_hullGauge_for_price (f : g.Pre → ℝ) {M : ℝ} (hM : 0 ≤ M) (add : ∀ x y, f (x + y) ≤ f x + f y)
    (term : ∀ c : ℂ, ∀ s ∈ g.S, f (c • g.pre s) ≤ M * ‖c‖ ^ g.σ) (x) : f x ≤ M * g.price x := by
  have key {t} (h : g.GaugeBound x t) : f x ≤ M * t := by
    induction h with
    | term c h => exact term c _ h
    | add _ _ a b => exact (add _ _).trans (by linarith)
  rw [price, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hM]
  exact le_csInf (Set.Nonempty.smul_set (g.exists_gaugeBound x)) fun _ ⟨t, h, e⟩ => e ▸ key h

private theorem price_hullGauge_smul_le (c : ℂ) (x) : g.price (c • x) ≤ ‖c‖ ^ g.σ * g.price x :=
  g.le_hullGauge_for_price (fun x => g.price (c • x)) (by positivity) (by simp [price_gaugeSeminorm_add_le])
    (fun d s h => by simpa [smul_smul, Real.mul_rpow] using price_hullGauge_le (.term (c * d) h)) x

private theorem price_hullGauge_mul_le (x y) : g.price (x * y) ≤ g.price x * g.price y :=
  g.le_hullGauge_for_price (fun y => g.price (x * y)) (g.price_hullGauge_nonneg x) (by simp [mul_add, price_gaugeSeminorm_add_le]) (fun d s h => (mul_comm ..).trans_ge <|
    g.le_hullGauge_for_price (fun x => g.price (x * d • g.pre s)) (by positivity) (by simp [add_mul, price_gaugeSeminorm_add_le])
      (fun c s' h' => by simpa [smul_smul, Real.mul_rpow] using price_hullGauge_le (.term (d * c) (mul_mem h' h))) x) y

private def seminorm : AddGroupSeminorm g.Pre where
  toFun := g.price
  map_zero' := le_antisymm (by simpa [g.σ_pos.ne'] using g.price_hullGauge_smul_le 0 0) (g.price_hullGauge_nonneg _)
  add_le' := g.price_gaugeSeminorm_add_le
  neg' x := le_antisymm (by simpa using g.price_hullGauge_smul_le (-1) x) (by simpa using g.price_hullGauge_smul_le (-1) (-x))

instance : SeminormedCommRing g.Pre := { g.seminorm.toSeminormedAddCommGroup, (inferInstance : CommRing g.Pre) with norm_mul_le := g.price_hullGauge_mul_le }

instance : UniformContinuousConstSMul ℂ g.Pre :=
  ⟨fun c => AddMonoidHomClass.uniformContinuous_of_bound (DistribSMul.toAddMonoidHom g.Pre c) _ (g.price_hullGauge_smul_le c)⟩

abbrev Ring : Type := Completion g.Pre

def inc : C →+* g.Ring := Completion.coeRingHom.comp g.pre

private theorem coe_pre (x) : (g.pre x : g.Ring) = g.inc x := rfl

theorem inc_smul (c : ℝ) (x : C) : g.inc (c • x) = (c : ℂ) • g.inc x := by rw [← coe_pre, pre_smul, Completion.coe_smul, coe_pre]

theorem induction {Q : g.Ring → Prop} (closed : IsClosed {x | Q x}) (term : ∀ (c : ℂ) x, Q (c • g.inc x)) (add : ∀ x y, Q x → Q y → Q (x + y))
    (x : g.Ring) : Q x :=
  Completion.induction_on x closed <| g.pre_induction (fun c x => Completion.coe_smul c (g.pre x) ▸ term c x) fun x y => Completion.coe_add x y ▸ add _ _

theorem norm_smul_le (c : ℂ) (x : g.Ring) : ‖c • x‖ ≤ ‖c‖ ^ g.σ * ‖x‖ :=
  Completion.induction_on x (isClosed_le (continuous_const_smul c).norm (continuous_norm.const_mul _)) fun x => by
    rw [← Completion.coe_smul, Completion.norm_coe, Completion.norm_coe]; exact g.price_hullGauge_smul_le c x

instance : ContinuousSMul ℂ g.Ring := by
  refine continuousSMul_of_algebraMap _ _ (continuous_of_continuousAt_zero _ ?_)
  rw [ContinuousAt, map_zero]
  refine squeeze_zero_norm (fun c => (Algebra.algebraMap_eq_smul_one (A := g.Ring) c) ▸ g.norm_smul_le c 1) ?_
  exact ((continuous_norm.rpow_const fun _ => .inr g.σ_pos.le).mul continuous_const).tendsto' _ _ (by simp [g.σ_pos.ne'])

theorem norm_inc_le {s : C} (h : s ∈ g.S) (c : ℝ) : ‖g.inc (c • s)‖ ≤ |c| ^ g.σ := by
  rw [← coe_pre, Completion.norm_coe, pre_smul]; exact (price_hullGauge_le (.term _ h)).trans (by simp)

theorem price_gauge_induction_of_norm_lt {Q : C → ℝ → Prop} (term : ∀ s ∈ g.S, ∀ c t, 0 ≤ t → t ≤ 1 → |c| ≤ t ^ g.e → Q (c • s) t)
    (add : ∀ x y t t', Q x t → Q y t' → Q (x + y) (t + t')) {x : C} {δ : ℝ} (h : ‖g.inc x‖ < δ) (hδ : δ ≤ 1) : ∃ t ≤ δ, Q x t := by
  rw [← coe_pre, Completion.norm_coe] at h
  obtain ⟨t, ht, l⟩ := exists_lt_of_csInf_lt (g.exists_gaugeBound _) h
  obtain ⟨re, hre⟩ : ∃ re : g.Pre →+ C, ∀ (c : ℂ) x, re (c • g.pre x) = c.re • x :=
    ⟨(TensorProduct.lift (LinearMap.lsmul ℝ C ∘ₗ Complex.reLm)).toAddMonoidHom, fun c x => by rw [smul_pre]; rfl⟩
  have key {y t} (h : g.GaugeBound y t) (l : t ≤ 1) : Q (re y) t := by
    induction h with
    | term c h => exact hre c _ ▸ term _ h _ _ (by positivity) l ((Complex.abs_re_le_norm c).trans (g.rpow_pow (norm_nonneg c)).ge)
    | add a b ia ib => exact map_add re _ _ ▸ add _ _ _ _ (ia (by linarith [gaugeBound_nonneg b])) (ib (by linarith [gaugeBound_nonneg a]))
  exact ⟨t, l.le, (show re (g.pre x) = x by simpa using hre 1 x) ▸ key ht (l.le.trans hδ)⟩

theorem exists_num (f : C →ₗ[ℝ] ℝ) {M : ℝ} (h : ∀ s ∈ g.S, |f s| ≤ M) : ∃ F : g.Ring →L[ℂ] ℂ, ∀ x, F (g.inc x) = f x := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 1 (one_mem _))
  obtain ⟨F, hF⟩ : ∃ F : g.Pre →+ ℂ, ∀ (c : ℂ) x, F (c • g.pre x) = c * f x :=
    ⟨(TensorProduct.lift ((LinearMap.mul ℝ ℂ).compl₂ (Algebra.linearMap ℝ ℂ ∘ₗ f))).toAddMonoidHom, fun c x => by rw [smul_pre]; rfl⟩
  have b := g.le_hullGauge_for_price (fun x => ‖F x‖ ^ g.σ) (M := M ^ g.σ) (by positivity) (fun x y => by
    rw [map_add]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le ..) g.σ_pos.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) g.σ_pos.le (Nat.cast_inv_le_one _))) fun c s hs => by
    rw [hF, ← Real.mul_rpow hM (norm_nonneg _), norm_mul, mul_comm, Complex.norm_real]
    exact Real.rpow_le_rpow (by positivity) (by gcongr; exact h s hs) g.σ_pos.le
  have c : Continuous F := continuous_of_continuousAt_zero F <| by
    rw [ContinuousAt, map_zero]
    refine squeeze_zero_norm (a := fun x => (M ^ g.σ * ‖x‖) ^ g.e) (fun x => ?_) (Continuous.tendsto' (by fun_prop) _ _ (by simp [g.e_pos.ne']))
    exact (g.rpow_pow (norm_nonneg _)).ge.trans (pow_le_pow_left₀ (by positivity) (b x) _)
  have k := F.continuous_extension c
  have e (a : ℂ) (x) : F.extension c (a • g.inc x) = a * f x := by rw [← coe_pre, ← Completion.coe_smul, AddMonoidHom.extension_coe, hF]
  refine ⟨⟨⟨⟨F.extension c, map_add _⟩, fun a => ?_⟩, k⟩, fun x => by simpa using e 1 x⟩
  exact g.induction (Q := fun x => F.extension c (a • x) = a * F.extension c x) (isClosed_eq (k.comp (continuous_const_smul a)) (k.const_mul a))
    (by simp [smul_smul, e, mul_assoc]) (by simp +contextual [mul_add])

private theorem exists_semilinear (τ : ℂ →ₐ[ℝ] ℂ) (hτ : ∀ c, ‖τ c‖ = ‖c‖) (T : C →ₐ[ℝ] C) {M : ℝ} (h : ∀ s ∈ g.S, ‖g.inc (T s)‖ ≤ M) :
    ∃ F : g.Ring →+* g.Ring, Continuous F ∧ (∀ x, ‖F x‖ ≤ M * ‖x‖) ∧ ∀ (c : ℂ) x, F (c • g.inc x) = τ c • g.inc (T x) := by
  obtain ⟨F, hF⟩ : ∃ F : g.Pre →+* g.Pre, ∀ (c : ℂ) x, F (c • g.pre x) = τ c • g.pre (T x) :=
    ⟨(Algebra.TensorProduct.map τ T).toRingHom, fun c x => by rw [smul_pre, smul_pre]; rfl⟩
  have b : ∀ x, ‖F x‖ ≤ M * ‖x‖ := g.le_hullGauge_for_price _ ((norm_nonneg _).trans (h 1 (one_mem _))) (by simp [norm_add_le]) fun c s hs => by
    rw [← Completion.norm_coe, hF, Completion.coe_smul, mul_comm, ← hτ c]
    exact (g.norm_smul_le ..).trans (by gcongr; exact h s hs)
  have c := AddMonoidHomClass.continuous_of_bound F M b
  have k : Continuous (Completion.mapRingHom F c) := Completion.continuous_map
  refine ⟨_, k, fun x => ?_, fun a x => ?_⟩
  · refine Completion.induction_on x (isClosed_le k.norm (continuous_norm.const_mul _)) fun x => ?_
    simpa only [Completion.mapRingHom_coe, Completion.norm_coe] using b x
  · simp only [← coe_pre, ← Completion.coe_smul, Completion.mapRingHom_coe, hF]

theorem exists_map (T : C →ₐ[ℝ] C) {M : ℝ} (h : ∀ s ∈ g.S, ‖g.inc (T s)‖ ≤ M) :
    ∃ F : g.Ring →ₐ[ℂ] g.Ring, Continuous F ∧ (∀ x, ‖F x‖ ≤ M * ‖x‖) ∧ ∀ x, F (g.inc x) = g.inc (T x) :=
  let ⟨F, a, b, c⟩ := g.exists_semilinear (.id ℝ ℂ) (fun _ => rfl) T h
  ⟨⟨F, fun r => by simpa [Algebra.algebraMap_eq_smul_one] using c r 1⟩, a, b, fun x => by simpa using c 1 x⟩

private theorem exists_star : ∃ F : g.Ring →+* g.Ring, Continuous F ∧ (∀ x, ‖F x‖ ≤ 1 * ‖x‖) ∧ ∀ (c : ℂ) x, F (c • g.inc x) = star c • g.inc x :=
  g.exists_semilinear Complex.conjAe Complex.norm_conj (.id ℝ C) fun s h => by simpa using g.norm_inc_le h 1

instance : StarRing g.Ring where
  star := g.exists_star.choose
  star_involutive := let ⟨a, _, c⟩ := g.exists_star.choose_spec
    g.induction (isClosed_eq (a.comp' a) continuous_id') (fun _ _ => by rw [c, c, star_star]) fun _ _ h k => by rw [map_add, map_add, h, k]
  star_mul _ _ := (map_mul ..).trans (mul_comm ..)
  star_add := map_add _

instance : NormedStarGroup g.Ring := ⟨fun x => (g.exists_star.choose_spec.2.1 x).trans_eq (one_mul _)⟩

private theorem star_smul_inc (c : ℂ) (x) : star (c • g.inc x) = star c • g.inc x := g.exists_star.choose_spec.2.2 c x

@[simp] theorem star_inc (x) : star (g.inc x) = g.inc x := by simpa using g.star_smul_inc 1 x

instance : StarModule ℂ g.Ring :=
  ⟨fun c => g.induction (isClosed_eq (continuous_const_smul c).star (continuous_star.const_smul (star c))) (by simp [smul_smul, star_smul_inc]) (by simp +contextual)⟩

attribute [irreducible] inc

end Gauge

end Grand.Limit.Build
