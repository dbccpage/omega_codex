import Gln.GaussianModel.Arakelov.Currents.LeviForm

set_option maxHeartbeats 800000
noncomputable section
namespace Arakelov.Current
open Finset Filter Topology Complex Hodge GaussianVarieties
open Hodge.Ext (ι)
open scoped ContDiff
variable {S : Blocks} {f g : AmbientAffineSpace S → ℂ} {u w : AmbientAffineSpace S → ℝ} {α β : Ambient S} {x : AmbientAffineSpace S} {m : ℤ}

def Nice (u : AmbientAffineSpace S → ℝ) : Prop := Smooth (u · : _ → ℂ)

theorem Nice.near (h : Nice u) (m : x ∈ locus S) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y := (Smooth.near h x m).mono fun _ => reCLM.contDiff.comp_contDiffAt _

theorem Nice.smooth (h : Nice u) (m : x ∈ locus S) : ContDiffAt ℝ ∞ u x := (h.near m).self_of_nhds

theorem Nice.const (c : ℝ) : Nice fun _ : AmbientAffineSpace S => c := Smooth.const c

theorem Nice.add (h : Nice u) (k : Nice w) : Nice (u + w) := by simpa [Nice] using! Smooth.add h k

theorem Nice.smul (h : Nice u) (t : ℝ) : Nice (t • u) := by simpa [Nice] using! (Smooth.const t).mul h

theorem _root_.Arakelov.Hodge.Smooth.re (h : Smooth f) : Nice (f · |>.re) := h.comp (ofRealCLM.comp reCLM)

theorem _root_.Arakelov.Hodge.Smooth.im (h : Smooth f) : Nice (f · |>.im) := h.comp (ofRealCLM.comp imCLM)

theorem commute_fn (f : AmbientAffineSpace S → ℂ) (α) : Commute (fn f) α := funext fun x => Algebra.commutes (f x) (α x)

theorem commute_exp_theta (u : AmbientAffineSpace S → ℝ) (α) : Commute (expo (theta u)) α :=
  nilpotentExp_eq (theta_pow (u := u)) ▸ .sum_left _ _ _ fun _ _ => ((commute_theta α).pow_left _).smul_left _

@[simp] theorem theta_zero : theta (0 : AmbientAffineSpace S → ℝ) = 0 := by simpa using theta_smul (u := (0 : AmbientAffineSpace S → ℝ)) 0

theorem sum_rate {E : Type} [Plane E] {n} (l : Module.finrank ℂ (Ext E) < n) (u : E → ℝ) :
    ∑ j ∈ range (n + 1), ((Lagrange.basis (range (n + 1)) (Nat.cast : _ → ℝ) j).derivative.eval 0 : ℝ) • expo (theta ((j : ℝ) • u)) = theta u := by
  simp only [theta_smul, ofReal_natCast, ← Complex.coe_smul]
  refine (sum_nilpotentExp (pow_eq_zero_of_le (l.le.trans n.le_succ) theta_pow) (Polynomial.leval 0 ∘ₗ Polynomial.derivative)).trans ?_
  rw [sum_eq_single_of_mem 1 (by simp; omega) fun k _ n => by simp [Polynomial.derivative_X_pow]; omega]; simp

theorem del_parts (h : DifferentiableAt ℝ f x) (c) : del c f x = del c (f · |>.re : _ → ℂ) x + I • del c (f · |>.im : _ → ℂ) x := by
  simp only [del, ← map_smul, ← map_add]; congr 2
  rw [show fderiv ℝ (f · |>.re : _ → ℂ) x = _ from ((ofRealCLM.comp reCLM).hasFDerivAt.comp x h.hasFDerivAt).fderiv,
    show fderiv ℝ (f · |>.im : _ → ℂ) x = _ from ((ofRealCLM.comp imCLM).hasFDerivAt.comp x h.hasFDerivAt).fderiv]
  ext1; simp [mul_comm I]

theorem exists_frame (s : Smooth f) (c) : ∃ w : (frame S).κ → _, (∀ k, Smooth (w k)) ∧ ∀ x ∈ opens S, del c f x = ∑ k, w k x • ι (fderiv ℝ ((frame S).g k · : _ → ℂ) x) :=
  ⟨fun k x => part c (fderiv ℝ f x) ((frame S).ξ k x), fun k => by simpa using! (s.along k 1).add ((Smooth.const c).mul (s.along k I)), fun x m =>
    (frame S).expand m _ fun t => by simp [s.vertical, show I • torus t x = torus (I • t) x by ext; simp [mul_assoc]]⟩

theorem d_fn_mul (a : ContDiffAt ℝ ∞ f x) (b : DifferentiableAt ℝ α x) : d (fn f * α) x = ι (fderiv ℝ f x) * α x + f x • d α x := by
  simp [d_mul (smooth_fn a).diff b, d_fn a.diff, fn_apply]

theorem d_del_leibniz (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ g x) : d (del I (f * g)) x =
    ι (fderiv ℝ f x) * del I g x + f x • d (del I g) x + (ι (fderiv ℝ g x) * del I f x + g x • d (del I f) x) := by
  rw [d_congr (α := del I (f * g)) (β := fn f * del I g + fn g * del I f) ((a.near.and b.near).mono fun _ h => by simp [del, fderiv_mul h.1 h.2, fn_apply]),
    d_add ((smooth_fn a).diff.mul (smooth_del _ b).diff) ((smooth_fn b).diff.mul (smooth_del _ a).diff), d_fn_mul a (smooth_del _ b).diff, d_fn_mul b (smooth_del _ a).diff]

inductive Built : ℤ → Ambient S → Prop
  | base {f : AmbientAffineSpace S → ℂ} {u : AmbientAffineSpace S → ℝ} : Smooth f → Nice u → Built 0 (fn f * expo (theta u))
  | step {m e : ℤ} {g : AmbientAffineSpace S → ℂ} {a} : e = 1 ∨ e = -1 → 0 ≤ e * m → Smooth g → Built m a → Built (e + m) (del (-e * I) g * a)
  | zero {m : ℤ} : Built m 0
  | add {m : ℤ} {a b} : Built m a → Built m b → Built m (a + b)
  | congr {m : ℤ} {a b} : Built m a → (∀ x ∈ locus S, a =ᶠ[𝓝 x] b) → Built m b

namespace Built

theorem cast (h : Built m α) (e : α = β) : Built m β := e ▸ h

theorem base_mul (s : Smooth f) (n : Nice u) (h : Built m α) : Built m (fn f * expo (theta u) * α) := by
  induction h with
  | @base g w t k =>
    refine (base (s.mul t) (n.add k)).congr fun x m => ((n.near m).and (k.near m)).mono fun y h => ?_
    have e (u : AmbientAffineSpace S → ℝ) : expo (theta u) y = expo (theta u y) := map_nilpotentExp (Pi.evalAlgHom ℂ _ y) ⟨_, theta_pow⟩
    simp only [Pi.mul_apply, e, theta_add h.1 h.2, nilpotentExp_add (congrFun (commute_theta (u := u) (theta w)) y) ⟨_, congrFun theta_pow y⟩ ⟨_, congrFun theta_pow y⟩]
    simp [fn_apply, smul_smul, mul_comm (g y)]
  | step e l t _ ih => exact (ih.step e l t).cast (((commute_fn ..).mul_left (commute_exp_theta ..)).left_comm _).symm
  | zero => simpa using zero
  | add _ _ a b => exact (a.add b).cast (mul_add ..).symm
  | congr _ e ih => exact ih.congr fun x m => .mul .rfl (e x m)

theorem fn_mul (s : Smooth f) (h : Built m α) : Built m (fn f * α) := by simpa using h.base_mul (u := 0) s (.const 0)

theorem smul (h : Built m α) (c : ℂ) : Built m (c • α) := (h.fn_mul (.const c)).cast (funext (by simp [fn_apply]))

theorem sum {κ : Type} {s : Finset κ} {α : κ → Ambient S} (h : ∀ k, Built m (α k)) : Built m (∑ k ∈ s, α k) := sum_induction _ _ (fun _ _ => add) zero fun k _ => h k

theorem theta_mul (n : Nice u) (h : Built m α) : Built m (theta u * α) := by
  rw [← sum_rate (Nat.lt_add_one _), sum_mul]
  exact sum fun j => by rw [smul_mul_assoc, ← Complex.coe_smul]; exact .smul ((h.base_mul (.const 1) (n.smul j)).cast (by simp [← Pi.one_def])) _

theorem d_del_mul (s : Smooth f) (h : Built m α) : Built m (d (del I f) * α) := by
  refine (((h.theta_mul s.re).add ((h.theta_mul s.im).smul I)).smul (I / (2 * Real.pi))⁻¹).congr fun x m => ?_
  filter_upwards [s.near x m, Smooth.near s.re x m, Smooth.near s.im x m] with y k a b
  rw [Pi.mul_apply, d_congr (α := del I f) (β := del I _ + I • del I _) (k.near.mono fun _ k => del_parts k I), d_add (smooth_del _ a).diff ((smooth_del _ b).diff.const_smul I)]
  simp [-inv_div, theta, d_smul, add_mul, smul_comm I]

theorem bracket (s : Smooth f) (t : Smooth g) (h : Built m α) :
    Built m ((fun x => ι (fderiv ℝ f x) * Ext.scale I (ι (fderiv ℝ g x)) - Ext.scale I (ι (fderiv ℝ f x)) * ι (fderiv ℝ g x)) * α) := by
  refine (((h.d_del_mul (s.mul t)).smul (-I)).add ((((h.d_del_mul t).fn_mul s).add ((h.d_del_mul s).fn_mul t)).smul I)).congr fun x m => ?_
  filter_upwards [s.near x m, t.near x m] with y a b
  simp [d_del_leibniz a b, fn_apply, del_eq, mul_add, add_mul, sub_mul, Ext.scale, Ext.ι_swap (fderiv ℝ g y), smul_smul]; module

theorem del_mul_del (s : Smooth f) (t : Smooth g) (h : Built m α) : Built m (del (-I) f * del I g * α) := by
  obtain ⟨a, s, ha⟩ := exists_frame s (-I)
  obtain ⟨b, t, hb⟩ := exists_frame t I
  refine ((sum (s := univ) fun l => sum (s := univ) fun k => (h.bracket ((frame S).smooth k) ((frame S).smooth l)).fn_mul ((s k).mul (t l))).smul (I / 2)).congr fun x m => ?_
  filter_upwards [isOpen_opens.mem_nhds m.1] with y m
  have : del (-I) f y * del I g y = (I / 2) • (del (-I) f y * Ext.scale I (del I g y) - Ext.scale I (del (-I) f y) * del I g y) := by
    simp [del, scale_part]; match_scalars; ring_nf; simp
  rw [Pi.mul_apply, Pi.mul_apply, this, ha y m, hb y m, smul_mul_assoc, Pi.smul_apply]; congr 1
  simp only [map_sum, map_smul, sum_mul, mul_sum, smul_mul_smul_comm, ← sum_sub_distrib, ← smul_sub, Finset.sum_apply, Pi.mul_apply, fn_apply]; simp

theorem del_mul {e : ℤ} (one : e = 1 ∨ e = -1) (s : Smooth f) (h : Built m α) : Built (e + m) (del (-e * I) f * α) := by
  induction h with
  | base t n => exact step one (by simp) s (base t n)
  | @step m e' g _ one' l t h _ =>
    obtain rfl | n := eq_or_ne e e'
    · exact step one (by obtain rfl | rfl := one <;> omega) s (h.step one l t)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : e = 1 ∧ e' = -1 ∨ e = -1 ∧ e' = 1 := by omega
    · simpa [mul_assoc] using h.del_mul_del s t
    · simpa [← mul_assoc, show del I f * del (-I) g = -(del (-I) g * del I f) from funext fun _ => Ext.ι_swap ..] using (h.del_mul_del t s).smul (-1)
  | zero => simpa using zero
  | add _ _ a b => exact (a.add b).cast (mul_add ..).symm
  | congr _ e ih => exact ih.congr fun x m => .mul .rfl (e x m)

end Built

theorem _root_.Arakelov.Hodge.Basic.built (h : Basic α) : α ∈ AddSubmonoid.closure {a | ∃ m, Built m a} := by
  suffices ∀ m b, Built m b → α * b ∈ AddSubmonoid.closure {a | ∃ m, Built m a} by
    simpa [← Pi.one_def] using this _ _ (.base (u := 0) (.const 1) (.const 0))
  induction h with intro m b k
  | fn s => exact AddSubmonoid.subset_closure ⟨_, k.fn_mul s⟩
  | df s =>
    convert add_mem (AddSubmonoid.subset_closure (s := {a | ∃ m, Built m a}) ⟨_, (k.del_mul (.inl rfl) s).smul 2⁻¹⟩) (AddSubmonoid.subset_closure ⟨_, (k.del_mul (.inr rfl) s).smul 2⁻¹⟩)
    ext; simp [del_eq, add_mul]; module
  | add _ _ p q => rw [add_mul]; exact add_mem (p m b k) (q m b k)
  | mul _ _ p q => rw [mul_assoc]; exact AddSubmonoid.closure_induction (fun b h => h.elim (p · b)) (by simp) (fun _ _ _ _ a b => by simpa only [mul_add] using add_mem a b) (q m b k)

theorem theta_type (h : ∀ x ∈ locus S, ContDiffAt ℝ ∞ u x) : res (theta u) ∈ type S 1 1 := mem_type.2 fun z => by
  rw [Form.scale_res, ← map_smul]
  exact res_congr fun x m => by simp only [Pi.smul_apply, theta_eq (h x m), map_sum, map_smul, scale_area, pow_one, smul_sum, smul_comm (z * _)]

theorem res_mul_exp_theta_mem_neutralForms (h : ∀ x ∈ locus S, ContDiffAt ℝ ∞ u x) : res (fn f * expo (theta u)) ∈ charge S 0 := mem_charge.2 fun z one => by
  simp [nilpotentExp_eq theta_pow, mem_charge.1 (type_le_charge (theta_type h)) z one]

theorem del_charge {e : ℤ} (one : e = 1 ∨ e = -1) : res (del (-e * I) f) ∈ charge S e := by
  obtain rfl | rfl := one
  exacts [by simpa using type_le_charge (del_type f).1, by simpa using type_le_charge (del_type f).2]

theorem Built.charge (h : Built m α) : res α ∈ charge S m := by
  induction h with
  | base _ n => exact res_mul_exp_theta_mem_neutralForms fun _ => n.smooth
  | step one _ _ _ ih => rw [map_mul]; exact charge_mul (del_charge one) ih
  | zero => simp
  | add _ _ a b => simpa using add_mem a b
  | congr _ e ih => exact res_congr (fun x m => (e x m).eq_of_nhds) ▸ ih

theorem Built.diff (h : Built m α) (i : x ∈ locus S) : DifferentiableAt ℝ α x := by
  induction h with
  | base s n => exact (smooth_fn (s.smooth i)).diff.mul (differentiableAt_and_closed_exp_theta (n.smooth i)).1
  | step _ _ s _ ih => exact (smooth_del _ (s.smooth i)).diff.mul ih
  | zero => exact differentiableAt_const _
  | add _ _ a b => exact a.add b
  | congr _ e ih => exact (e x i).differentiableAt_iff.1 ih

@[elab_as_elim] theorem Built.neutral {P : Ambient S → Prop} (h : Built 0 α) (base : ∀ f u, Smooth f → Nice u → P (fn f * expo (theta u)))
    (add : ∀ a b, Built 0 a → Built 0 b → P a → P b → P (a + b)) (congr : ∀ a b, P a → (∀ x ∈ locus S, a =ᶠ[𝓝 x] b) → P b) : P α := by
  generalize z : (0 : ℤ) = m at h
  induction h with
  | base s n => exact base _ _ s n
  | step one => obtain rfl | rfl := one <;> omega
  | zero => simpa using base 0 0 (.const 0) (.const 0)
  | add h k a b => exact add _ _ (z ▸ h) (z ▸ k) (a z) (b z)
  | congr _ e ih => exact congr _ _ (ih z) e

theorem eq_zero_of_exact {c : Form S →ₗ[ℂ] ℂ} (z : ∀ m ≠ 0, ∀ a ∈ charge S m, c a = 0)
    (symm : ∀ f g u, Smooth f → Smooth g → Nice u → c (res (fn f * d (del I g) * expo (theta u))) = c (res (fn g * d (del I f) * expo (theta u)))) {a} (h : a ∈ exact S) : c a = 0 := by
  obtain ⟨α, h, rfl⟩ := h
  have split (f : AmbientAffineSpace S → ℂ) x : ι (fderiv ℝ f x) = (2⁻¹ : ℂ) • (del (-(1 : ℤ) * I) f x + del (-(-1 : ℤ) * I) f x) := by simp [del_eq]; module
  have dd {e : ℤ} (one : e = 1 ∨ e = -1) {g} (s : Smooth g) {x} (i : x ∈ locus S) : d (del (-e * I) g) x = (-e : ℂ) • d (del I g) x := by
    obtain rfl | rfl := one <;> simp [d_del (s.smooth i)]
  have base {f u} (s : Smooth f) (n : Nice u) {x} (i : x ∈ locus S) : d (fn f * expo (theta u)) x = ι (fderiv ℝ f x) * expo (theta u) x := by
    simp [d_mul (smooth_fn (s.smooth i)).diff (differentiableAt_and_closed_exp_theta (n.smooth i)).1, differentiableAt_and_closed_exp_theta (n.smooth i), d_fn (s.smooth i).diff]
  have next {m α} (h : Built m α) : res (d α) ∈ charge S (1 + m) ⊔ charge S (-1 + m) := by
    induction h with
    | @base f u s n =>
      convert Submodule.smul_mem _ (2⁻¹ : ℂ) (Submodule.add_mem_sup ((Built.base (.const 1) n).del_mul (.inl rfl) s).charge ((Built.base (.const 1) n).del_mul (.inr rfl) s).charge)
      rw [← map_add, ← map_smul]; exact res_congr fun x i => by simp [base s n i, split, add_mul, fn_apply]
    | @step m e g α one _ s h ih =>
      rw [res_congr (β := (-e : ℂ) • (d (del I g) * α) - del (-e * I) g * d α) fun x i => by
        rw [d_mul (smooth_del _ (s.smooth i)).diff (h.diff i), dd one s i]; simp [del, sub_eq_add_neg], map_sub, map_mul res (del _ _)]
      obtain ⟨a, p, b, q, eq⟩ := Submodule.mem_sup.1 ih
      rw [← eq, mul_add]
      refine sub_mem ?_ (Submodule.add_mem_sup (add_left_comm e _ m ▸ charge_mul (del_charge one) p) (add_left_comm e _ m ▸ charge_mul (del_charge one) q))
      have := ((h.d_del_mul s).smul (-e)).charge
      obtain rfl | rfl := one
      exacts [Submodule.mem_sup_right (by rwa [neg_add_cancel_left]), Submodule.mem_sup_left (by rwa [add_neg_cancel_left])]
    | zero => rw [res_congr (α := d 0) (β := 0) fun _ _ => d_const _]; simp
    | add h k a b => rw [res_congr (β := d _ + d _) fun _ i => d_add (h.diff i) (k.diff i), map_add]; exact add_mem a b
    | congr _ e ih => exact res_congr (fun x m => d_congr (e x m)) ▸ ih
  have key {f g u} (s : Smooth f) (t : Smooth g) (n : Nice u) {e : ℤ} (one : e = 1 ∨ e = -1) : c (res (d (del (-e * I) g * (fn f * expo (theta u))))) = 0 := by
    let C := c ∘ₗ res.toLinearMap ∘ₗ .mulRight ℂ (expo (theta u))
    have congr {α β} (h : ∀ x ∈ locus S, α x = β x) : C α = C β := congrArg c (res_congr fun x i => congrArg (· * _) (h x i))
    have diff {f g} (s : Smooth f) (t : Smooth g) {x} (i : x ∈ locus S) := (smooth_fn (s.smooth i)).diff.mul ((smooth_del I (t.smooth i)).diff.sub (smooth_del (-I) (t.smooth i)).diff)
    have zero {f g} (s : Smooth f) (t : Smooth g) : C (d (fn f * (del I g - del (-I) g))) = 0 := by
      have pure {e : ℤ} (one : e = 1 ∨ e = -1) : C (del (-e * I) f * del (-e * I) g) = 0 := z (e + (e + 0)) (by omega) _ <| by
        simpa [mul_assoc, ← Pi.one_def] using (((Built.base (.const 1) n).del_mul one t).del_mul one s).charge
      rw [congr (β := fn 1 * d (del I (f * g)) + (fn f * d (del I g) - fn g * d (del I f)) +
        (2⁻¹ : ℂ) • (del (-(-1 : ℤ) * I) f * del (-(-1 : ℤ) * I) g - del (-(1 : ℤ) * I) f * del (-(1 : ℤ) * I) g)) fun x i => ?_]
      · simp only [map_add, map_sub, map_smul, pure (.inl rfl), pure (.inr rfl), show C (fn f * _) = C (fn g * d (del I f)) from symm f g u s t n, sub_self, smul_zero, add_zero]
        exact (symm _ _ u (.const 1) (s.mul t) n).trans ((congr fun _ _ => by unfold del; simp).trans C.map_zero)
      rw [d_fn_mul (s.smooth i) ((smooth_del I (t.smooth i)).diff.sub (smooth_del _ (t.smooth i)).diff), sub_eq_add_neg (del _ _), ← neg_one_smul ℂ (del _ _),
        d_add (smooth_del I (t.smooth i)).diff ((smooth_del _ (t.smooth i)).diff.const_smul _), d_smul]
      simp [d_del (t.smooth i), d_del_leibniz (s.smooth i) (t.smooth i), fn_apply, del_eq, mul_add, add_mul, Ext.ι_swap (fderiv ℝ g x), Ext.scale]; module
    obtain ⟨w, k, eq⟩ := exists_frame t (-e * I)
    have h j := @diff _ _ (s.mul (k j)) ((frame S).smooth j)
    refine .trans (b := C ((-e / 2 : ℂ) • ∑ j, d (fn (f * w j) * (del I ((frame S).g j ·) - del (-I) ((frame S).g j ·))))) (congrArg c (res_congr fun x i => ?_))
      (by simp only [map_smul, map_sum, zero (s.mul (k _)) ((frame S).smooth _), sum_const_zero, smul_zero])
    rw [← mul_assoc, d_mul ((smooth_del _ (t.smooth i)).diff.mul (smooth_fn (s.smooth i)).diff) (differentiableAt_and_closed_exp_theta (n.smooth i)).1, (differentiableAt_and_closed_exp_theta (n.smooth i)).2, mul_zero, add_zero]
    refine congrArg (· * _) ?_
    rw [Pi.smul_apply, Finset.sum_apply, ← d_sum (h · i), ← Pi.smul_apply _ (d _), ← d_smul]
    refine d_congr (eventually_of_mem (isOpen_opens.mem_nhds i.1) fun y m => ?_)
    rw [Pi.mul_apply, show del (-e * I) g y = (-e * I) • Ext.scale I (del (-e * I) g y) by obtain rfl | rfl := one <;> simp [del, scale_part, smul_smul], eq y m]
    simp only [map_sum, smul_sum, sum_mul, Finset.sum_apply]; congr! 1; simp [del_eq, fn_apply]; module
  have high {m α} (h : Built m α) (l : m ≠ 1 ∧ m ≠ -1) : c (res (d α)) = 0 := sup_le (c := c.ker) (z _ (by omega)) (z _ (by omega)) (next h)
  let K : AddSubmonoid (Ambient S) :=
    { carrier := {α | (∀ x ∈ locus S, DifferentiableAt ℝ α x) ∧ c (res (d α)) = 0}
      zero_mem' := ⟨fun _ _ => differentiableAt_const _, high (m := 0) .zero (by simp)⟩
      add_mem' a b := ⟨fun x i => (a.1 x i).add (b.1 x i), by rw [res_congr (β := d _ + d _) fun x i => d_add (a.1 x i) (b.1 x i)]; simp [a.2, b.2]⟩ }
  have congr {α β} (h : α ∈ K) (e : ∀ x ∈ locus S, α =ᶠ[𝓝 x] β) : β ∈ K := ⟨fun x i => (e x i).differentiableAt_iff.1 (h.1 x i), res_congr (fun x m => d_congr (e x m)) ▸ h.2⟩
  refine ((AddSubmonoid.closure_le (S := K)).2 ?_ h.built).2
  rintro α ⟨m, h⟩
  induction h with
  | base s n => exact ⟨fun _ => (Built.base s n).diff, high (.base s n) (by simp)⟩
  | @step m e g α one l t h _ =>
    obtain rfl | n := eq_or_ne m 0
    · exact h.neutral (P := (del (-e * I) g * · ∈ K)) (fun _ _ s n => ⟨fun _ => ((Built.base s n).del_mul one t).diff, key s t n one⟩)
        (fun _ _ _ _ a b => by rw [mul_add]; exact add_mem a b) fun _ _ h e => congr h fun x i => .mul .rfl (e x i)
    · exact ⟨fun _ => (h.del_mul one t).diff, high (h.del_mul one t) (by obtain rfl | rfl := one <;> omega)⟩
  | zero => exact zero_mem K
  | add _ _ a b => exact K.add_mem a b
  | congr _ e ih => exact congr ih e

end Arakelov.Current
