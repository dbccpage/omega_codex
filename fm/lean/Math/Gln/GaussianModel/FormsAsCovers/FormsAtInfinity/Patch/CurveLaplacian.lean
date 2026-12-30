import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.CurveDiffusion
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand.Limit FormsAsCovers.Graph Set Filter Topology Fn
open scoped ContDiff

theorem exists_primitive_near {F F' : ℝ → ℝ} (h : ∀ t, HasDerivAt F (F' t) t) {B ε : ℝ} (q : Polynomial ℝ)
    (l : ∀ t, |t| ≤ B → |q.eval t - F' t| ≤ ε) : ∃ Q : Polynomial ℝ, Q.derivative = q ∧ ∀ t, |t| ≤ B → |Q.eval t - F t| ≤ ε * B := by
  obtain ⟨Q, rfl⟩ : ∃ Q : Polynomial ℝ, Q.derivative = q := q.induction_on' (fun _ _ ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by simp [h, k]⟩)
    fun n a => ⟨.monomial (n + 1) (a / (n + 1)), by rw [Polynomial.derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]⟩
  refine ⟨Q - .C (Q.eval 0 - F 0), by simp, fun t ht => ?_⟩
  have := (convex_closedBall (0 : ℝ) B).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => Q.eval t - F t) (x := 0) (y := t)
    (fun t _ => ((Q.hasDerivAt t).sub (h t)).hasDerivWithinAt) (fun t m => l t (by simpa using m))
    (by simpa using (abs_nonneg t).trans ht) (by simpa)
  have p := (abs_nonneg _).trans (l t ht)
  grw [← ht]
  simpa [sub_right_comm] using this

variable {d : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] (A : units P)

def Dist : Type := Fn A →ₗ[ℝ] ℝ

instance : AddCommGroup (Dist A) := inferInstanceAs (AddCommGroup (Fn A →ₗ[ℝ] ℝ))
instance : FunLike (Dist A) (Fn A) ℝ := inferInstanceAs (FunLike (Fn A →ₗ[ℝ] ℝ) _ _)
instance : LinearMapClass (Dist A) ℝ (Fn A) ℝ := inferInstanceAs (LinearMapClass (Fn A →ₗ[ℝ] ℝ) ℝ _ _)

instance : Module (Fn A) (Dist A) where
  smul f T := LinearMap.comp T (LinearMap.mulLeft ℝ f)
  one_smul T := DFunLike.ext _ _ fun u => congrArg T (one_mul u)
  mul_smul f g T := DFunLike.ext _ _ fun u => congrArg T (show f * g * u = g * (f * u) by ring)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul f g T := DFunLike.ext _ _ fun u => (congrArg T (add_mul f g u)).trans (map_add T ..)
  zero_smul T := DFunLike.ext _ _ fun u => (congrArg T (zero_mul u)).trans (map_zero T)

variable {A} (κ : Fn A) (Ω : Graph.Cycle P) (f g h u : Fn A)

namespace Dist

variable (T T' : Dist A)

@[simp] theorem smul_apply : (f • T) u = T (f * u) := rfl
@[simp] theorem add_apply : (T + T') u = T u + T' u := rfl
@[simp] theorem sub_apply : (T - T') u = T u - T' u := rfl
@[simp] theorem zero_apply : (0 : Dist A) u = 0 := rfl

@[simp] theorem map_C (c : ℝ) : T (C c * u) = c * T u := by rw [← Algebra.smul_def, map_smul, smul_eq_mul]

@[simp] theorem map_ofNat (k : ℕ) [k.AtLeastTwo] : T (ofNat(k) * u) = ofNat(k) * T u := map_C u T _

variable {T T'} in
theorem cancel (k : ℕ) [NeZero k] (h : k • T = k • T') : T = T' := DFunLike.ext _ _ fun u =>
  smul_right_injective ℝ (NeZero.ne k) (DFunLike.congr_fun h u)

end Dist

def lap : Fn A →+ Dist A := .mk' (fun f => (meet Ω f).toLinearMap ∘ₗ LinearMap.mulLeft ℝ κ) fun f g => DFunLike.ext _ _ fun u => by
  change meet Ω (f + g) (κ * u) = meet Ω f (κ * u) + meet Ω g (κ * u)
  simp only [meet_comm _ _ (κ * u), map_add]

theorem lap_apply : lap κ Ω f u = meet Ω f (κ * u) := rfl

def grad : Dist A := lap κ Ω (f * g) - f • lap κ Ω g - g • lap κ Ω f

local notation "Δ" => lap κ Ω
local notation "Γ" => grad κ Ω

@[simp] theorem lap_C (c : ℝ) : Δ (C c) = 0 := DFunLike.ext _ _ fun _ => (meet_comm ..).trans (meet_C ..)

@[simp] theorem lap_one : Δ 1 = 0 := lap_C κ Ω 1

theorem lap_C_mul (c : ℝ) : Δ (C c * f) = (C c : Fn A) • Δ f := DFunLike.ext _ _ fun u => by
  rw [Dist.smul_apply, Dist.map_C, lap_apply, lap_apply, meet_comm, ← Algebra.smul_def, map_smul, meet_comm]; rfl

theorem lap_ofNat_mul (k : ℕ) [k.AtLeastTwo] : Δ (ofNat(k) * f) = (ofNat(k) : Fn A) • Δ f := lap_C_mul κ Ω f _

theorem grad_comm : Γ f g = Γ g f := by rw [grad, grad, mul_comm, sub_right_comm]

theorem lap_mul : Δ (f * g) = f • Δ g + g • Δ f + Γ f g := by rw [grad]; abel

theorem grad_add : Γ (f + g) h = Γ f h + Γ g h := by simp only [grad, add_mul, map_add]; module

theorem grad_sub : Γ (f - g) h = Γ f h - Γ g h := by simp only [grad, sub_mul, map_sub]; module

@[simp] theorem grad_C (c : ℝ) : Γ (C c) f = 0 := by rw [grad, lap_C_mul, lap_C]; simp

@[fun_prop] theorem continuous_lap : Continuous fun f => Δ f u := by
  simp only [lap_apply, meet_comm _ _ (κ * u)]; fun_prop

theorem grad_add' : Γ h (f + g) = Γ h f + Γ h g := by simp only [grad_comm κ Ω h, grad_add]

theorem grad_sub' : Γ h (f - g) = Γ h f - Γ h g := by simp only [grad_comm κ Ω h, grad_sub]

@[simp] theorem grad_C' (c : ℝ) : Γ f (C c) = 0 := by rw [grad_comm, grad_C]

variable [DiscreteTopology P]

theorem lap_cube : Δ (f ^ 3) = (3 * f) • Δ (f ^ 2) - (3 * f ^ 2) • Δ f := DFunLike.ext _ _ fun u => by
  simp only [Dist.sub_apply, Dist.smul_apply, mul_assoc, Dist.map_ofNat]
  rw [lap_apply, meet_comm, meet_cube, lap_apply, lap_apply, meet_comm, meet_comm _ _ f]; ring_nf

theorem grad_mul : Γ (f * g) h = f • Γ g h + g • Γ f h := by
  have e := congrArg Δ (show 6 * (f * g * h) = (f + g + h) ^ 3 - (f + g) ^ 3 - (f + h) ^ 3 - (g + h) ^ 3 + f ^ 3 + g ^ 3 + h ^ 3 by ring)
  simp only [map_add, map_sub, lap_cube] at e
  simp only [add_sq, mul_assoc (2 : Fn A), add_mul, lap_ofNat_mul, map_add] at e
  refine Dist.cancel 6 ?_
  simp only [grad]
  linear_combination (norm := module) e

theorem grad_mul' : Γ h (f * g) = f • Γ h g + g • Γ h f := by simp only [grad_comm κ Ω h, grad_mul]

theorem lap_comp {F : ℝ → ℝ} (s : ContDiff ℝ ∞ F) {a b c : Fn A} (ha : ∀ p, a p = F (f p)) (hb : ∀ p, b p = deriv F (f p))
    (hc : ∀ p, c p = deriv (deriv F) (f p)) : Γ a g = b • Γ f g ∧ Δ a + Δ a = (b + b) • Δ f + c • Γ f f := by
  have poly (q : Polynomial ℝ) (g) : Γ (q.aeval f) g = q.derivative.aeval f • Γ f g := by
    induction q using Polynomial.induction_on with
    | C => simp
    | add _ _ a b => simp only [map_add, grad_add, a, b, add_smul]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc]; generalize Polynomial.C c * _ = q at ih
      simp [grad_mul, ih]; module
  have poly' (q : Polynomial ℝ) : Δ (q.aeval f) + Δ (q.aeval f) =
      (q.derivative.aeval f + q.derivative.aeval f) • Δ f + q.derivative.derivative.aeval f • Γ f f := by
    induction q using Polynomial.induction_on with
    | C => simp
    | add _ _ a b => simp only [map_add]; linear_combination (norm := module) a + b
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc]; generalize Polynomial.C c * _ = q at ih
      simp [lap_mul, poly]; linear_combination (norm := module) f • ih
  have closed : IsClosed {x : Fn A × Fn A × Fn A | Γ x.1 g = x.2.1 • Γ f g ∧ Δ x.1 + Δ x.1 = (x.2.1 + x.2.1) • Δ f + x.2.2 • Γ f f} := by
    have c (f : Fn A) : Continuous fun u => Δ f u := by simp only [lap_apply]; fun_prop
    simp only [DFunLike.ext_iff (F := Dist A), ofPred_and, ofPred_forall, grad, Dist.sub_apply, Dist.add_apply, Dist.smul_apply]
    have l (u) {G : Fn A × Fn A × Fn A → Fn A} (h : Continuous G) := (continuous_lap κ Ω u).comp h
    have r (f) {G : Fn A × Fn A × Fn A → Fn A} (h : Continuous G) := (c f).comp h
    exact (isClosed_iInter fun u => isClosed_eq (((l _ (by fun_prop)).sub (r _ (by fun_prop))).sub (l _ (by fun_prop)))
      (((r _ (by fun_prop)).sub (r _ (by fun_prop))).sub (r _ (by fun_prop)))).inter
      (isClosed_iInter fun u => isClosed_eq ((l _ (by fun_prop)).add (l _ (by fun_prop)))
        ((r _ (by fun_prop)).add (((r _ (by fun_prop)).sub (r _ (by fun_prop))).sub (r _ (by fun_prop)))))
  refine closed.closure_subset (a := (a, b, c)) (Metric.mem_closure_iff.2 fun ε pε => ?_)
  obtain ⟨d, s'⟩ := contDiff_infty_iff_deriv.1 s
  obtain ⟨d', s''⟩ := contDiff_infty_iff_deriv.1 s'
  obtain ⟨B, o, bd⟩ : ∃ B ≥ (1 : ℝ), ∀ p, |f p| ≤ B := ⟨max 1 ‖f‖, by simp, fun p => le_max_of_le_right (f.abs_le p)⟩
  obtain ⟨η, pη, lt⟩ := exists_pos_mul_lt pε (B * B)
  obtain ⟨q, h₂⟩ := exists_polynomial_near_of_continuousOn (-B) B _ s''.continuous.continuousOn η pη
  replace h₂ (t) (l : |t| ≤ B) := (h₂ t (_root_.abs_le.1 l)).le
  obtain ⟨q, rfl, h₁⟩ := exists_primitive_near (fun t => (d' t).hasDerivAt) q h₂
  obtain ⟨q, rfl, h₀⟩ := exists_primitive_near (fun t => (d t).hasDerivAt) q h₁
  have l₁ := le_mul_of_one_le_right pη.le o
  have l₂ := le_mul_of_one_le_right (pη.le.trans l₁) o
  refine ⟨(q.aeval f, q.derivative.aeval f, q.derivative.derivative.aeval f), ⟨poly q g, poly' q⟩, ?_⟩
  simp only [Prod.dist_eq, max_lt_iff, dist_eq_norm' (E := Fn A)]
  exact ⟨(norm_le (c := η * B * B) fun p => by simpa [ha] using h₀ _ (bd p)).trans_lt (by linarith),
    (norm_le (c := η * B) fun p => by simpa [hb] using h₁ _ (bd p)).trans_lt (by linarith),
    (norm_le (c := η) fun p => by simpa [hc] using h₂ _ (bd p)).trans_lt (by linarith)⟩

def constants : Subalgebra ℝ (Fn A) where
  carrier := {f | ∀ g, Δ (f * g) = f • Δ g}
  mul_mem' a b g := by rw [mul_assoc, a, b, mul_smul]
  add_mem' a b g := by rw [add_mul, map_add, a, b, add_smul]
  algebraMap_mem' c g := lap_C_mul κ Ω g c

theorem isClosed_constants : IsClosed (constants κ Ω : Set (Fn A)) := by
  change IsClosed {f | ∀ g, Δ (f * g) = f • Δ g}
  simp only [DFunLike.ext_iff (F := Dist A), ofPred_forall, Dist.smul_apply]
  exact isClosed_iInter fun g => isClosed_iInter fun u =>
    isClosed_eq ((continuous_lap κ Ω u).comp (by fun_prop)) (by simp only [lap_apply]; fun_prop)

variable {κ Ω f g}

theorem mem_constants : f ∈ constants κ Ω ↔ Δ f = 0 ∧ ∀ g, Γ f g = 0 := by
  refine ⟨fun h => ?_, fun h g => by simp [lap_mul, h.1, h.2]⟩
  have : Δ f = 0 := by simpa using h 1
  exact ⟨this, fun g => by simp [grad, h g, this]⟩

theorem comp_mem_constants (m : f ∈ constants κ Ω) {F : ℝ → ℝ} (s : ContDiff ℝ ∞ F) : f.comp s ∈ constants κ Ω := by
  have s' := (contDiff_infty_iff_deriv.1 s).2
  have (g : Fn A) := lap_comp κ Ω f g s (a := f.comp s) (b := f.comp s') (c := f.comp (contDiff_infty_iff_deriv.1 s').2)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  rw [mem_constants] at m ⊢
  simp only [m.1, m.2, smul_zero, add_zero] at this
  exact ⟨Dist.cancel 2 (by rw [two_nsmul, (this 0).2, smul_zero]), fun g => (this g).1⟩

theorem NefOn.mem_constants {S : Set P} (n : NefOn A S Ω) (pos : ∀ p, 0 ≤ κ p) (sub : ∀ p, κ p ≠ 0 → p ∈ S)
    (h₁ : Δ f = 0) (h₂ : Δ (f ^ 2) = 0) : f ∈ constants κ Ω := by
  refine Patch.mem_constants.2 ⟨h₁, fun g => ?_⟩
  have key (u : Fn A) (l : ∀ p, 0 ≤ u p) : Γ f g u = 0 := by
    have nn (f : Fn A) : 0 ≤ Γ f f u := by
      have := n.symbol f (u := κ * u) (fun p => mul_nonneg (pos p) (l p)) fun p ne => sub p (left_ne_zero_of_mul ne)
      simp only [grad, Dist.sub_apply, Dist.smul_apply, lap_apply, ← sq, mul_left_comm κ]; linarith
    have z : Γ f f = 0 := by simp [grad, ← sq, h₁, h₂]
    have (t : ℝ) : 0 ≤ 2 * t * Γ f g u + Γ g g u := by
      have := nn (C t * f + g)
      simp only [grad_add, grad_add', grad_mul, grad_mul', grad_C, grad_C', z, grad_comm κ Ω g f, smul_zero,
        Dist.add_apply, Dist.smul_apply, Dist.map_C, Dist.zero_apply] at this
      linarith
    by_contra ne
    have := this (-(Γ g g u + 1) / 2 / Γ f g u)
    rw [mul_assoc, div_mul_cancel₀ _ ne] at this
    linarith
  refine DFunLike.ext _ _ fun u => ?_
  rw [Dist.zero_apply, show u = u.pos - (-u).pos from Fn.ext (by simp), map_sub, key _ (by simp), key _ (by simp), sub_self]

end FormsAsCovers.Infinity.Patch
