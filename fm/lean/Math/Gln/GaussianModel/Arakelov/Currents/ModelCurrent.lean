import Gln.GaussianModel.Arakelov.Currents.ProductPoints
import Mathlib.Analysis.Real.Pi.Irrational

set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Finset Filter Topology Complex ComplexConjugate Hodge GaussianVarieties
open Locus hiding Smooth
open scoped ContDiff
variable {S : Blocks} {f u : AmbientAffineSpace S → ℝ} {a : Form S}

variable (S) in
def nonzeroWeightForms : Submodule ℂ (Form S) := ⨆ m ≠ 0, charge S m

theorem charge_le {m} (n : m ≠ 0) : charge S m ≤ nonzeroWeightForms S := le_biSup _ n

theorem disjoint_charge_zero_charged : Disjoint (charge S 0) (nonzeroWeightForms S) := by
  refine ((Module.End.eigenspaces_iSupIndep (Form.scale (exp I)).toLinearMap).comp (f := fun m : ℤ => exp I ^ m) fun m n e => ?_).mono
    (fun m => iInf₂_le (exp I) (by simp [norm_exp])) 0
  obtain ⟨k, e⟩ := exp_eq_exp_iff_exists_int.1 (by simpa only [← exp_int_mul] using e)
  have e : (2 * k : ℤ) * Real.pi = (m - n : ℤ) := by have := congr(($e).im); simp at this ⊢; linarith
  obtain rfl | z := eq_or_ne k 0
  · simpa [sub_eq_zero] using e.symm
  · exact ((irrational_pi.intCast_mul (by simpa)).ne_int _ e).elim

def gen (f u : AmbientAffineSpace S → ℝ) : Form S := res (fn (f ·) * expo (theta u))

theorem bar_gen (t : Nice u) : (gen f u).bar = gen f u := by
  refine Form.bar_res.trans (res_congr fun x i => ?_)
  have (k : ℕ) : Ext.bar (theta u x ^ k) = theta u x ^ k := by induction k <;> simp [pow_succ, bar_theta (t.smooth i), *]
  simp only [nilpotentExp_eq theta_pow, Pi.mul_apply, fn_apply, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, Ext.bar_mul, map_sum, map_smulₛₗ, this]; simp

theorem Nice.rat (h : Nice u) (t : ℚ) : Nice (t • u) := Rat.cast_smul_eq_qsmul ℝ t u ▸ h.smul t

theorem Nice.narrow (h : Nice u) {t} (p : 0 < t := by positivity) : ∀ᶠ q : ℕ in atTop, (0, (q : ℚ)⁻¹ • u) ∈ S.locus.ball t := by
  simpa only [Prod.smul_mk, smul_zero] using eventually_narrow (Locus.Smooth.mem (D := (0, u)) h.locus) p

theorem fn_parts (f : AmbientAffineSpace S → ℂ) : fn f = fn (f · |>.re) + I • fn (f · |>.im) := by rw [← map_smul, ← map_add]; congr; ext1; simp [mul_comm I]

theorem fn_rat (t : ℚ) (f : AmbientAffineSpace S → ℝ) : fn ((t • f) ·) = (t : ℂ) • fn (f ·) := by rw [← map_smul]; congr; ext1; simp [Rat.smul_def]

theorem theta_rat (t : ℚ) (f : AmbientAffineSpace S → ℝ) : theta (t • f) = (t : ℂ) • theta f := by rw [← Rat.cast_smul_eq_qsmul ℝ, theta_smul]; rfl

theorem exists_narrow_sum (u : AmbientAffineSpace S → ℝ) {q : ℕ} (p : q ≠ 0) :
    ∃ w : ℕ → ℂ, expo (theta u) = ∑ j ∈ range (Module.finrank ℂ (Ext (AmbientAffineSpace S)) + 1), w j • expo (theta ((q : ℚ)⁻¹ • (j : ℝ) • u)) := by
  refine ⟨_, ((nilpotentExp_eq (pow_eq_zero_of_le (Nat.le_succ _) theta_pow)).trans (sum_congr rfl fun k _ => ?_)).trans
    ((sum_nilpotentExp (pow_eq_zero_of_le (Nat.le_succ _) (theta_pow (u := (q : ℚ)⁻¹ • u))) (Polynomial.leval q)).symm.trans (sum_congr rfl fun j _ => congrArg (HSMul.hSMul _) ?_))⟩
  · simp [theta_rat, _root_.smul_pow, smul_smul]; field_simp
  · rw [smul_comm (q : ℚ)⁻¹, theta_smul]; rfl

theorem mem_span {Q : (AmbientAffineSpace S → ℝ) → Prop} (abs : ∀ u, Nice u → ∀ᶠ q : ℕ in atTop, Q ((q : ℚ)⁻¹ • u)) (b : a ∈ basic S) (z : a ∈ charge S 0) :
    a ∈ Submodule.span ℂ {gen f u | (f) (u) (_ : Nice f ∧ Nice u ∧ Q f ∧ Q u)} := by
  set N := Submodule.span ℂ {gen f u | (f) (u) (_ : Nice f ∧ Nice u ∧ Q f ∧ Q u)}
  have mem {f u} (s : Nice f) (t : Nice u) : gen f u ∈ N := by
    let n := Module.finrank ℂ (Ext (AmbientAffineSpace S))
    obtain ⟨q, p, a, b⟩ := ((eventually_ne_atTop 0).and ((abs f s).and ((eventually_all_finset (range (n + 1))).2 fun j _ => abs _ (t.smul j)))).exists
    obtain ⟨w, e⟩ := exists_narrow_sum u p
    simp only [gen, e, mul_sum, mul_smul_comm, map_sum, map_smul]
    refine sum_mem fun j m => N.smul_mem _ ?_
    simpa [gen, fn_rat, p, -Pi.smul_apply] using N.smul_mem q (Submodule.subset_span ⟨_, _, ⟨s.rat _, (t.smul j).rat _, a, b j m⟩, rfl⟩)
  suffices a ∈ N ⊔ nonzeroWeightForms S by
    obtain ⟨x, i, y, j, rfl⟩ := Submodule.mem_sup.1 this
    have k : x ∈ charge S 0 := Submodule.span_le.2 (by rintro _ ⟨_, _, h, rfl⟩; exact res_mul_exp_theta_mem_neutralForms fun _ => h.2.1.smooth) i
    rwa [Submodule.disjoint_def.1 disjoint_charge_zero_charged y ((add_mem_cancel_left k).1 z) j, add_zero]
  obtain ⟨α, b : Basic α, rfl⟩ := b
  refine (AddSubmonoid.closure_le (S := (N ⊔ nonzeroWeightForms S).toAddSubmonoid.comap res)).2 ?_ b.built
  rintro α ⟨m, h⟩
  obtain rfl | n := eq_or_ne m 0
  · refine Submodule.mem_sup_left (h.neutral (P := (res · ∈ N)) (fun f u s t => ?_) (fun _ _ _ _ a b => by simpa using add_mem a b) fun _ _ h e => res_congr (e · · |>.eq_of_nhds) ▸ h)
    rw [fn_parts f, add_mul, smul_mul_assoc, map_add, map_smul]; exact add_mem (mem s.re t) (N.smul_mem _ (mem s.im t))
  · exact Submodule.mem_sup_right (charge_le n h.charge)

theorem eq_on_neutral {e : ℂ →+* ℂ} (c c' : Form S →ₛₗ[e] ℂ) {Q : (AmbientAffineSpace S → ℝ) → Prop} (abs : ∀ u, Nice u → ∀ᶠ q : ℕ in atTop, Q ((q : ℚ)⁻¹ • u))
    (h : ∀ f u, Nice f → Nice u → Q u → c (gen f u) = c' (gen f u)) (b : a ∈ basic S) (z : a ∈ charge S 0) : c a = c' a :=
  LinearMap.eqOn_span (by rintro _ ⟨f, u, k, rfl⟩; exact h f u k.1 k.2.1 k.2.2.2) (mem_span abs b z)

theorem exp_theta_add {E : Type} [Plane E] {u w : E → ℝ} {x} (a : ContDiffAt ℝ ∞ u x) (b : ContDiffAt ℝ ∞ w x) : expo (theta (u + w)) x = expo (theta w) x * expo (theta u) x := by
  have e (u : E → ℝ) : expo (theta u) x = expo (theta u x) := map_nilpotentExp (Pi.evalAlgHom ℂ _ x) ⟨_, theta_pow⟩
  rw [e, e, e, add_comm, theta_add b a, nilpotentExp_add (congrFun (commute_theta (u := w) (theta u)) x) ⟨_, congrFun theta_pow x⟩ ⟨_, congrFun theta_pow x⟩]

theorem sum_rate_add {E : Type} [Plane E] {u f : E → ℝ} {x n} (l : Module.finrank ℂ (Ext E) < n) (a : ContDiffAt ℝ ∞ u x) (b : ContDiffAt ℝ ∞ f x) :
    ∑ j ∈ range (n + 1), (rate n j : ℂ) • expo (theta (u + (j : ℚ) • f)) x = theta f x * expo (theta u) x := by
  rw [← sum_rate l f, Finset.sum_apply, sum_mul]
  exact sum_congr rfl fun j _ => by rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_natCast, exp_theta_add (w := (j : ℝ) • f) a (b.const_smul (j : ℝ))]; simp [rate]

variable [Nonempty S.ι] {v : MetrisedLineBundle S.Var S.ι → ℝ} {ρ : (S.ι → ℚ) → ℝ} (h : S.locus.IsVolume v ρ)

theorem exists_current : ∃ c : Form S →ₗ[ℂ] ℂ, nonzeroWeightForms S ≤ c.ker ∧
    ∀ f D, Smooth f → Nice D.2 → D ∈ S.locus.ball 1 → c (res (fn f * expo (theta (pot D)))) = h.integral D f := by
  let K := {p : (AmbientAffineSpace S → ℂ) × MetrisedLineBundle S.Var S.ι // Smooth p.1 ∧ Nice p.2.2 ∧ p.2 ∈ S.locus.ball 1}
  let G := (nonzeroWeightForms S).mkQ ∘ₗ Finsupp.linearCombination ℂ fun p : K => res (fn p.1.1 * expo (theta (pot p.1.2)))
  let I := Finsupp.linearCombination ℂ fun p : K => h.integral p.1.2 p.1.1
  obtain ⟨c, e⟩ := (G.range_dualMap_eq_dualAnnihilator_ker).ge (x := I) <| (Submodule.mem_dualAnnihilator _).2 fun t m => by
    have z := Submodule.disjoint_def.1 disjoint_charge_zero_charged _ (sum_mem (t := t.support) fun (k : K) _ => Submodule.smul_mem _ (t k) (res_mul_exp_theta_mem_neutralForms (f := k.1.1) fun _ => k.2.2.1.pot))
      ((Submodule.Quotient.mk_eq_zero _).1 m)
    refine (sum_coe_sort ..).symm.trans (.trans (by simp) (h.sum_integral (f := fun k : t.support => t k • k.1.1.1) (D := (·.1.1.2)) (fun k => ((Smooth.const (t k)).mul k.1.2.1).locus)
      (·.1.2.2.1.locus) (·.1.2.2.2) fun x => cancels_of (·.1.2.2.1) fun n φ k e => ?_))
    simp only [← map_smul, ← map_sum] at z
    have := k.pull_eq (z.trans (map_zero res).symm)
    rw [← sum_coe_sort, map_sum, Finset.sum_apply, map_zero] at this
    exact .trans (sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply _ (pull _ _), k.pull_fn_mul_exp_theta (j.1.2.2.1.pot k.mem), e, smul_smul]; rfl) this
  exact ⟨c ∘ₗ (nonzeroWeightForms S).mkQ, fun a m => by simp [(Submodule.Quotient.mk_eq_zero _).2 m], fun f D s n m => by simpa [G, I] using congr($e (.single ⟨(f, D), s, n, m⟩ 1))⟩

def current : Form S →ₗ[ℂ] ℂ := (exists_current h).choose

theorem current_charge {m} (n : m ≠ 0) (z : a ∈ charge S m) : current h a = 0 := (exists_current h).choose_spec.1 (charge_le n z)

theorem current_eq {f D} : Smooth f → Nice D.2 → D ∈ S.locus.ball 1 → current h (res (fn f * expo (theta (pot D)))) = h.integral D f := (exists_current h).choose_spec.2 f D

theorem current_gen (s : Nice f) (t : Nice u) (m : (0, u) ∈ S.locus.ball 1) : current h (gen f u) = h.measure (0, u) f := by
  rw [← h.integral_ofReal, ← current_eq h s t m, potential_zero₂]; rfl

theorem current_res_exp_theta_pot {D} (t : Nice D.2) (m : D ∈ S.locus.ball 1) : current h (res (expo (theta (pot D)))) = ρ D.1 := by
  have := (current_eq h (Nice.const 1) t m).trans h.integral_ofReal
  rw [h.measure_const (ball_inner m)] at this; simpa [← Pi.one_def] using this

theorem current_one : current h 1 = ρ 0 := by simpa using current_res_exp_theta_pot h (D := (0, 0)) (.const 0) (ball_mono (const_mem_ball 0) zero_le_one)

theorem current_fubini (i) {p : Polynomial ℝ} (e : ∀ t ∈ Set.Icc (0 : ℚ) 1, ρ (Pi.single i t) = p.eval (t : ℝ)) : current h (fubini i) = p.coeff 1 := by
  obtain ⟨n, l, deg⟩ := ((eventually_gt_atTop (Module.finrank ℂ (Ext (AmbientAffineSpace S)))).and (eventually_ge_atTop p.natDegree)).exists
  have n0 : n ≠ 0 := l.ne_bot
  have eq := congr((n * ($(Lagrange.eq_interpolate (s := range (n + 1)) (f := p.comp (.X * .C (n : ℝ)⁻¹)) Nat.cast_injective.injOn <|
    Polynomial.degree_le_natDegree.trans_lt (by rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul_C (by simpa)]; norm_cast; simpa))).derivative.eval 0 : ℝ))
  have sum := congr((n : ℂ) * current h (res $(sum_rate l ((n : ℝ)⁻¹ • fun x : AmbientAffineSpace S => Real.log (∑ j, ‖x ⟨i, j⟩‖ ^ 2) / 2))))
  refine .trans (by rw [theta_smul]; simp [n0]; rfl) (sum.symm.trans (.trans ?_ (congrArg ofReal (eq.symm.trans (by simp [Polynomial.derivative_comp, n0, ← Polynomial.coeff_zero_eq_eval_zero p.derivative, Polynomial.coeff_derivative])))))
  simp only [Lagrange.interpolate_apply, map_sum, Polynomial.eval_finsetSum, ofReal_mul, ofReal_sum]
  refine congrArg _ (sum_congr rfl fun j m => ?_)
  have m : (j / n : ℚ) ∈ Set.Icc 0 1 := ⟨by positivity, div_le_one_of_le₀ (mod_cast mem_range_succ_iff.1 m) n.cast_nonneg⟩
  have := current_res_exp_theta_pot h (D := (Pi.single i (j / n), 0)) (.const 0) (degree_mem_ball fun k => by by_cases k = i <;> simp [abs_of_nonneg m.1, m.2, *])
  rw [e _ m, pot, Fintype.sum_eq_single i (by simp +contextual)] at this
  rw [← Complex.coe_smul, map_smul, map_smul, smul_smul, ← div_eq_mul_inv]
  simp at this; simp [this, inv_mul_eq_div]; ring

theorem current_bar (b : a ∈ basic S) : current h a.bar = conj (current h a) := by
  refine (iSup_le (a := LinearMap.eqLocus (current h ∘ₛₗ Form.bar) ((starLinearEquiv ℂ).toLinearMap ∘ₛₗ current h)) fun t a ⟨b, z⟩ => ?_) (basic_le b)
  have z := type_le_charge z
  obtain e | n := eq_or_ne (t.1 - t.2 : ℤ) 0
  · refine eq_on_neutral _ _ (Q := fun u => (0, u) ∈ S.locus.ball 1) (fun _ h => h.narrow) (fun f u s t m => ?_) b (e ▸ z)
    simp [bar_gen t, current_gen h s t m]
  · simp [current_charge h n z, current_charge h (neg_ne_zero.2 n) (bar_charge z)]

theorem ray_mem {n j : ℕ} (a : (0, u) ∈ S.locus.ball (2 * n + 1)⁻¹) (b : (0, f) ∈ S.locus.ball (2 * n + 1)⁻¹) (m : j ∈ range (n + 1)) : (0, u + (j : ℚ) • f) ∈ S.locus.ball 1 := by
  simpa using ball_mono (ball_add a (ball_smul b j.cast_nonneg)) (t := 1) (by field_simp; norm_cast; simp at m; omega)

theorem current_symm {g} (s : Nice f) (t : Nice g) (n : Nice u) :
    current h (res (fn (f ·) * theta g * expo (theta u))) = current h (res (fn (g ·) * theta f * expo (theta u))) := by
  obtain ⟨N, l, H⟩ := ((eventually_gt_atTop (Module.finrank ℂ (Ext (AmbientAffineSpace S)))).and (IsVolume.eventually_rate S.locus)).exists
  have key {f g u : AmbientAffineSpace S → ℝ} (s : Nice f) (t : Nice g) (n : Nice u) (a : (0, f) ∈ S.locus.ball (2 * N + 1)⁻¹) (b : (0, g) ∈ S.locus.ball (2 * N + 1)⁻¹)
      (c : (0, u) ∈ S.locus.ball (2 * N + 1)⁻¹) : current h (res (fn (f ·) * theta g * expo (theta u))) =
      ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), (v (0, u + (j : ℚ) • g + (k : ℚ) • f) * (rate N j * rate N k) : ℂ) := by
    rw [res_congr (β := ∑ j ∈ range (N + 1), (rate N j : ℂ) • (fn (f ·) * expo (theta (u + (j : ℚ) • g)))) fun x i => by
      simp [mul_assoc, ← sum_rate_add l (n.smooth i) (t.smooth i), mul_sum], map_sum, map_sum]
    refine sum_congr rfl fun j m => ?_
    have m := ray_mem c b m
    rw [map_smul, map_smul, ← gen, current_gen h s (n.add (t.rat _)) m, tendsto_nhds_unique (h.tendsto (ball_inner m) s.locus) (by simpa using H h _ (ball_inner m) f a 1)]
    simp [mul_sum, mul_left_comm]
  obtain ⟨q, p, a, b, c⟩ := ((eventually_ne_atTop 0).and ((s.narrow (t := (2 * N + 1)⁻¹)).and ((t.narrow (t := (2 * N + 1)⁻¹)).and
    ((eventually_all_finset (range (Module.finrank ℂ (Ext (AmbientAffineSpace S)) + 1))).2 fun j _ => (n.smul j).narrow (t := (2 * N + 1)⁻¹))))).exists
  obtain ⟨w, e⟩ := exists_narrow_sum u p
  simp only [e, mul_sum, mul_smul_comm, map_sum, map_smul]
  refine sum_congr rfl fun j m => congrArg _ ?_
  have := (key (s.rat _) (t.rat _) ((n.smul j).rat _) a b (c j m)).trans (sum_comm.trans (.trans (by congr! 2; rw [add_right_comm]; ring) (key (t.rat _) (s.rat _) ((n.smul j).rat _) b a (c j m)).symm))
  generalize (q : ℚ)⁻¹ • (j : ℝ) • u = w at this
  simpa [fn_rat, theta_rat, p, -Pi.smul_apply] using this

theorem isCurrent : IsCurrent (current h) := by
  refine ⟨fun a => eq_zero_of_exact (fun _ n _ => current_charge h n) fun f g u s t n => ?_, fun a b => ?_⟩
  · have e {g} (t : Smooth g) : res (d (del I g)) = (I / (2 * Real.pi))⁻¹ • (res (theta (g · |>.re)) + I • res (S := S) (theta (g · |>.im))) := by
      simp only [← map_smul, ← map_add]
      refine res_congr fun x i => ?_
      rw [d_congr (α := del I g) (β := del I _ + I • del I _) ((t.smooth i).near.mono fun _ k => del_parts k I),
        d_add (smooth_del _ (Smooth.smooth t.re i)).diff ((smooth_del _ (Smooth.smooth t.im i)).diff.const_smul I)]
      simp [-inv_div, theta, d_smul, smul_comm I]
    have k {f g : AmbientAffineSpace S → ℝ} (s : Nice f) (t : Nice g) := current_symm h s t n
    simp only [map_mul] at k ⊢
    rw [e s, e t, fn_parts f, fn_parts g]
    simp only [map_add, map_smul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, k s.re t.re, k s.re t.im, k s.im t.re, k s.im t.im]; module
  let M : Submodule ℂ (Form S) :=
    { carrier := {a | ∃ C, ∀ f, Smooth f → (∀ x ∈ locus S, ‖f x‖ ≤ 1) → ‖current h (res (fn f) * a)‖ ≤ C}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun f s l => le_of_eq_of_le (by rw [mul_add, map_add]) (norm_add_le_of_le (a f s l) (b f s l))⟩
      smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, fun f s l => le_of_eq_of_le (by simp) (norm_mul_le_of_le (le_refl ‖c‖) (a f s l))⟩ }
  refine (iSup_le (a := M) fun t a ⟨b, z⟩ => ?_) (basic_le b)
  have z := type_le_charge z
  obtain e | n := eq_or_ne (t.1 - t.2 : ℤ) 0
  · refine Submodule.span_le.2 ?_ (mem_span (Q := fun u => (0, u) ∈ S.locus.ball 1) (fun _ h => h.narrow) b (e ▸ z))
    rintro _ ⟨g, u, ⟨t, n, -, m⟩, rfl⟩
    obtain ⟨C, le⟩ := exists_abs_le (Locus.Smooth.mem (D := (0, g)) t.locus)
    exact ⟨_, fun f s l => le_of_eq_of_le (by rw [← current_eq h (s.mul t) n m]; simp [gen, mul_assoc])
      (h.norm_integral_le (ball_inner m) (s.mul t).locus (.const (1 * C)) fun x => norm_mul_le_of_le (l x x.2.1) (by simpa using le x))⟩
  · exact ⟨0, fun f _ _ => by simpa using current_charge h n (mem_charge.2 fun t one => by simp [mem_charge.1 z t one])⟩

theorem cancels_gen {n N : ℕ} {c : Fin n → ℂ} {f u : Fin n → AmbientAffineSpace S → ℝ} (l : Module.finrank ℂ (Ext (AmbientAffineSpace S)) < N) (s : ∀ j, Nice (f j)) (t : ∀ j, Nice (u j))
    (b : ∑ k, c k • gen (f k) (u k) ∈ closed S) (x : S.locus.sphere) : Cancels x (fun p : Fin n × range (N + 1) => c p.1 * rate N p.2) fun p => (0, u p.1 + (p.2 : ℚ) • f p.1) := by
  obtain ⟨α, ⟨b, zero⟩, e : res α = _⟩ := b
  have nice j (i : ℕ) := (t j).add ((s j).rat i)
  refine cancels_of (fun _ => nice ..) fun m φ h _ => ?_
  have sf j {y} (h : Chart φ y) := (((s j).smooth h.mem).comp _ h.smooth).complex
  have su j {y} (h : Chart φ y) := differentiableAt_and_closed_exp_theta (((t j).smooth h.mem).comp _ h.smooth)
  have der {β : Fin n → _} {y} (h : Chart φ y) (s : ∀ j, DifferentiableAt ℝ (β j) y) :
      d (∑ j, c j • (β j * expo (theta (u j ∘ φ)))) y = ∑ j, c j • (d (β j) y * expo (theta (u j ∘ φ)) y) := by
    rw [d_sum fun j => ((s j).mul (su j h).1).const_smul _]; simp [d_smul, d_mul (s _) (su _ h).1, (su _ h).2]
  have first {y} (h : Chart φ y) : ∑ j, c j • (Ext.ι (fderiv ℝ ((f j ∘ φ) · : _ → ℂ) y) * expo (theta (u j ∘ φ)) y) = 0 := by
    simp only [← d_fn (sf _ h).diff, ← der h fun j => (smooth_fn (sf j h)).diff]
    refine (d_congr (h.eventually.mono fun y h => ?_)).trans ((d_pull h.smooth (b.smooth h.mem)).trans ((h.pull_eq (zero.trans (map_zero res).symm)).trans (by simp)))
    simp only [gen, ← map_smul, ← map_sum] at e
    simp only [h.pull_eq e, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, h.pull_fn_mul_exp_theta ((t _).smooth h.mem)]; simp [fn_apply]
  have second := (der h fun j => (smooth_del I (sf j h)).diff).symm.trans <| (d_congr (h.eventually.mono fun y h => by
    have fix j : Ext.scale I (expo (theta (u j ∘ φ)) y) = expo (theta (u j ∘ φ)) y := by
      simp [-map_mul, nilpotentExp_eq theta_pow, theta_eq (((t j).smooth h.mem).comp _ h.smooth), scale_area]
    simpa [del_eq, fix, add_mul, sum_add_distrib, smul_sum, smul_comm I] using congr($(first h) + I • Ext.scale I $(first h)))).trans (d_const 0)
  refine .trans ?_ (smul_eq_zero_of_right (I / (2 * Real.pi)) second)
  rw [smul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  have p {u} (n : Nice u) : Ext.map (fderiv ℝ φ 0) (expo (theta u) (φ 0)) = expo (theta (u ∘ φ)) 0 := by simpa [pull_apply] using h.pull_fn_mul_exp_theta (f := 1) (n.smooth h.mem)
  have := congr(c j • Ext.map (fderiv ℝ φ 0) $(sum_rate_add l ((t j).smooth h.mem) ((s j).smooth h.mem)))
  rw [map_mul, p (t j), ← pull_apply (α := theta _), pull_theta h.analytic ((s j).smooth h.mem), ← sum_coe_sort] at this
  convert this using 1
  · simp only [map_sum, map_smul, p (nice ..), potential_zero₂, smul_sum, mul_smul]
  · rw [theta.eq_1 (f j ∘ φ), Pi.smul_apply, smul_mul_assoc, smul_comm]

end Arakelov.Current
