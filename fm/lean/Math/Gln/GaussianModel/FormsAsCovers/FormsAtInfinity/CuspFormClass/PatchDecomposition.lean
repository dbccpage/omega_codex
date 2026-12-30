import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.TaylorApproximation
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.BandFormNearGraphs

namespace FormsAsCovers.Infinity.True

open Tests Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)
open Grand.Limit (Divisors IsConvex)
open Capelli (Mat)
open Polar (pol convex_divisor_aux_of_bounded)

variable {P : Type} {Y : Space P} {n m l : ℕ} {F : Setup Y} {τ V W E : P → ℝ} {U : Ultrafilter P} {π : Patches P} {y₀ η t c : ℝ}

variable (F W) in
def Level (l : ℕ) (U : Ultrafilter P) : Prop := ∀ᶠ p in U, l * F.z p < W p ∧ W p ≤ (l + 1) * F.z p

theorem Level.pos (h : Level F W l U) : ∀ᶠ p in U, 0 < F.z p := h.mono fun _ h => by linarith

theorem exists_level {L : ℕ} (h : ∀ᶠ p in U, l * F.z p < W p ∧ W p ≤ L * F.z p) : ∃ k ≥ l, k < L ∧ Level F W k U := by
  induction L with
  | zero => obtain ⟨p, a, b⟩ := h.exists; exact ((mul_nonneg l.cast_nonneg (F.nonneg p)).not_gt (by simpa using a.trans_le b)).elim
  | succ L ih =>
    obtain low | up := U.em fun p => W p ≤ L * F.z p
    · exact (ih ((h.and low).mono fun _ h => ⟨h.1.1, h.2⟩)).imp fun _ h => ⟨h.1, by omega, h.2.2⟩
    obtain ⟨p, a, b⟩ := h.exists
    exact ⟨L, Nat.le_of_lt_succ (Nat.cast_lt.1 (lt_of_mul_lt_mul_right (a.trans_le b) (F.nonneg p))), L.lt_succ_self,
      (h.and up).mono fun _ h => ⟨not_le.1 h.2, mod_cast h.1.2⟩⟩

theorem near_of (d : E ∈ Y.Div) (h : ∀ᶠ p in U, F.z p ≤ E p) : ∀ᶠ p in F.near F.z U, 0 < E p := ⟨E, d, h, fun _ _ _ => id⟩

theorem eventually_exp (q : ℕ) (p : 0 < c) : ∀ᶠ l : ℕ in atTop, (l + 2) ^ q * Real.exp (-l / 2) ≤ c := by
  refine (Tendsto.congr (fun l => ?_) (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero q).comp ((tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := 2))).atTop_div_const two_pos)).const_mul (2 ^ q * Real.exp 1))).eventually_le_const (by simpa)
  rw [Function.comp, div_pow, show (-l / 2 : ℝ) = 1 + -((l + 2) / 2) by ring, Real.exp_add]; field_simp

section

variable {A : Norm.Atlas n F.toFibre} {x y : Point n}

theorem converges_same (h : A.Converges U x) (s : Same A.Γ x y) : A.Converges U y := by
  obtain ⟨γ, i, c, d, e, rfl⟩ := s
  have cont : Continuous fun x : Point n => rescale c d (Norm.translate γ.1 x) := by unfold rescale Norm.translate; fun_prop
  exact fun N o => (h _ (cont.tendsto x o)).mono fun p ⟨y, m, a⟩ => ⟨_, m, A.same a ⟨γ, i, c, d, e, rfl⟩⟩

theorem Moderate.same (h : Moderate A.Γ c y) (s : Same A.Γ x y) : Moderate A.Γ c x := by
  obtain ⟨γ, i, _, _, -, rfl⟩ := s
  obtain ⟨δ, j, h⟩ := h
  exact ⟨γ * δ, mul_mem i j, by simpa [Norm.translate, rescale] using h⟩

theorem exists_converges (h : x ∈ A.points E) : ∃ U : Ultrafilter P, A.Converges U x ∧ ∀ᶠ p in U, 0 < E p := by
  obtain ⟨U, i, lim⟩ := mem_closure_iff_ultrafilter.1 h.2
  have : Nonempty P := ⟨(U.nonempty_of_mem i).choose_spec.choose⟩
  choose! φ a b using fun y (h : ∃ p, 0 < E p ∧ A.At p y) => h
  exact ⟨U.map φ, fun N o => show ∀ᶠ y in U, ∃ z ∈ N, A.At (φ y) z from mem_of_superset (inter_mem i (lim o)) fun y h => ⟨y, h.2, b y h.1⟩, mem_of_superset (f := U) i a⟩

theorem mem_of_converges (conv : A.Converges U x) (mem : x ∈ A.Ω) {g : Point n → ℝ} (cont : ContinuousAt g x) {S} (cl : IsClosed S)
    (h : ∀ᶠ p in U, ∀ y ∈ A.Ω, A.At p y → g y ∈ S) : g x ∈ S := by_contra fun no =>
  let ⟨_, h, y, i, a⟩ := (h.and (conv _ (inter_mem (A.isOpen.mem_nhds mem) (cont (cl.isOpen_compl.mem_nhds no))))).exists; i.2 (h y i.1 a)

theorem hasForm_sum {Θ : ℕ → Tests.Poly P} {w : ℕ → ExteriorFockSpace (Idx n)} (h : ∀ i < l, HasForm A x m (Θ i) (w i)) : HasForm A x m (∑ i ∈ range l, Θ i) (∑ i ∈ range l, w i) := by
  rw [sum_range, sum_range]; exact sum_hom_rel .zero fun i _ _ => (h i i.2).add

theorem continuousAt_y (mem : x ∈ A.Ω) : ContinuousAt (fun x => ‖yAt x‖) x := by
  simpa using ((Newton.yC (n := n)).smooth x ⟨(A.ne mem).1, (A.ne mem).2.2⟩).continuousAt.norm

variable (h : IsSlender A.At F.z τ V W y₀ η) (fit : Fit A y₀) (one : y₀ ≤ 1)
include h fit

theorem IsSlender.y_pos (conv : A.Converges U x) (mem : x ∈ A.Ω) (level : Level F W l U) (fin : IsFinite F τ U) : 0 < ‖yAt x‖ := by
  obtain ⟨C, wide⟩ := h.wide
  obtain ⟨k, top⟩ := fin.2
  refine (Real.exp_pos (-|C| * (k + 1))).trans_le (mem_of_converges conv mem (continuousAt_y mem) isClosed_Ici ?_)
  filter_upwards [level, level.pos, top] with p w z top y i a
  replace w : 0 < W p := w.1.trans_le' (by positivity)
  refine (wide p y a (A.ne i).2.2 (fit.small i) w).2.2.trans' (Real.exp_le_exp.2 ?_)
  have := w.trans_le (h.depth p)
  grw [neg_mul, neg_mul, ← (div_le_iff₀ z).2 top.le, ← le_abs_self]

include one

theorem IsSlender.beside (conv : A.Converges U x) (mem : x ∈ A.Ω) (level : Level F W l U) (pos : 0 < ‖yAt x‖) :
    ∃ t, Beside A t x ∧ t ≤ Real.exp (-l / 2) ∧ ‖yAt x‖ ≤ y₀ / 2 := by
  obtain ⟨C, wide⟩ := h.wide
  have py := pos.trans (fit.small mem)
  have all : ∀ᶠ p in U, ∀ y ∈ A.Ω, A.At p y → |Real.log ‖detAt y‖| ≤ 1 ∧ ‖yAt y‖ ≤ y₀ / 2 * Real.exp (-l / 2) ^ 8 := by
    filter_upwards [level, level.pos] with p w z y i a
    refine (wide p y a (A.ne i).2.2 (fit.small i) (w.1.trans_le' (by positivity))).imp_right fun h => h.1.trans ?_
    rw [← Real.exp_nat_mul]; gcongr _ * Real.exp ?_; push_cast; linarith [(lt_div_iff₀ z).2 w.1]
  have le := Set.mem_Iic.1 <| mem_of_converges conv mem (continuousAt_y mem) isClosed_Iic (all.mono fun _ h y i a => (h y i a).2)
  obtain ⟨t, pt, e⟩ : ∃ t > 0, t ^ 8 = ‖yAt x‖ := ⟨_, by positivity, Real.rpow_inv_natCast_pow pos.le (by simp)⟩
  have small : Real.exp (-l / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [l.cast_nonneg (α := ℝ)])
  have lt : t ≤ Real.exp (-l / 2) := le_of_pow_le_pow_left₀ (n := 8) (by simp) (by positivity) (e ▸ le.trans (mul_le_of_le_one_left (by positivity) (by linarith)))
  exact ⟨t, ⟨mem, mem_of_converges conv mem (Newton.contDiff_detAt.continuous.norm.continuousAt.log (norm_ne_zero_iff.2 (A.ne mem).2.2)).abs isClosed_Iic
    (all.mono fun _ h y i a => (h y i a).1), pt, lt.trans small, e.symm⟩, lt, by grw [le, small]; simp⟩

theorem IsSlender.exists_low : ∀ᶠ a : ℕ in atTop, ∀ {U : Ultrafilter P} {x l}, A.Converges U x → x ∈ A.Ω → Level F W l U → (∀ᶠ p in U, 0 < V p) →
    ∃ t, Beside A t x ∧ t ≤ Real.exp (-l / 2) ∧ ‖yAt x‖ ≤ y₀ / 2 ∧ Real.exp (-(l + 2) ^ a) ≤ Thom.rho x := by
  obtain ⟨C, near⟩ := h.near
  filter_upwards [convex_divisor_aux_of_bounded fun L => 4 * L + C + n] with a big U x l conv mem level on
  have low : Real.exp (n - (l + 2) ^ a) ≤ ‖yAt x‖ := mem_of_converges conv mem (continuousAt_y mem) isClosed_Ici <| by
    filter_upwards [level, level.pos, on] with p w z v y i a
    exact (near p y a (A.ne i).2.2 (fit.small i) v).2.trans' (Real.exp_le_exp.2 (by linarith [(div_le_iff₀ z).2 w.2, big (l + 2) (by simp)]))
  obtain ⟨t, b, le, small⟩ := h.beside fit one conv mem level (low.trans_lt' (Real.exp_pos _))
  refine ⟨t, b, le, small, le_of_mul_le_mul_left ?_ (Real.exp_pos n)⟩
  grw [← Real.exp_add, ← sub_eq_add_neg, low, Thom.yAt_le]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp n]) (Thom.rho_nonneg x)

end

variable (F W U π) in
def Tight (i : ℕ) (t ε : ℝ) : Prop := ∀ {g : F.coords} {R}, Sized g R → 0 ≤ F.z * g.1 → F.z * g.1 ≤ W ⊔ 0 → Bounded F (X (π.w i * (F.z * g.1 ⊓ π.e i))) R →
  ‖F.cls (F.near F.z U) (π.cycle (F.z * g.1) i) - t • (F.co (F.near F.z U) g * F.cls (F.near F.z U) (π.Θ i))‖ ≤ R * ε

theorem tight_off {i} (h : ∀ᶠ p in F.near F.z U, π.e i p = 0) (p : 0 ≤ c) : Tight F W U π i 0 c := fun {g R} s pos _ b => by
  have tame : π.w i * (F.z * g.1 ⊓ π.e i) ∈ F.Tame := MvPolynomial.X_mem_supported.1 b.mem
  rw [Patches.cycle, map_mul, Near.Arch.cls_zero (h.mono fun p e => by simp [e, show 0 ≤ F.z p * g.1 p from pos p]) tame]
  simpa using mul_nonneg s.pos.le p

theorem tight_small {i} (h : ‖F.cls (F.near F.z U) (π.Θ i)‖ ≤ c) : Tight F W U π i 0 c := fun _ _ _ b => by
  rw [zero_smul, sub_zero, Patches.cycle, map_mul]; exact norm_mul_le_of_le (b.cls _) h

variable {A : Norm.Atlas (m + 2) F.toFibre} {x : Point (m + 2)} {f : Mat (m + 2) → ℂ} {ω : Point (m + 2) → Jet (m + 2)}

set_option maxHeartbeats 400000 in
theorem tight_at (conv : A.Converges U x) (b : Beside A t x) (on : ∀ᶠ p in U, 0 < F.z p) (inV : ∀ᶠ p in F.near F.z U, 0 < V p) (le : V ≤ W) (pe : ∀ i, 0 ≤ π.e i)
    (real : HasForm A x (m + 1) 0 (Complex.I • thomForm x)) {B S δ C} {h : ℕ → Mat (m + 2) → ℝ} (good : Good A f ω B t x) (pS : 0 < S)
    (sum : HasSum (fun i => π.c i * h i x.1) (f x.1).re) (tail : HasSum (fun i => |π.c (i + l)|) δ) (cov : ∀ i, Covers A V W π C x i (h i))
    (small : (l + 2) ^ C * t ≤ 1) (lc : S * t * rate F ^ (m + 1) ≤ c)
    (moderate : Thom.rho x ≤ t → Moderate A.Γ ((l + 2) ^ C) x → Size (A.short x) (2 * (m + 1)) (thomForm x) S ∧
      (t ^ 6 ≤ Thom.rho x → Size (A.short x) (2 * (m + 1)) (thomForm x) (S * t)) ∧ ∀ i < l, HasForm A x (m + 1) (π.Θ i) (thomForm x) →
        ∃ φ : F.coords, (Around A x fun p y => φ.1 p = h i y.1) ∧
          ∀ g R, Sized g R → ‖(F.co (F.near F.z U) (g * φ) - h i x.1 • F.co (F.near F.z U) g) * F.cls (F.near F.z U) (π.Θ i)‖ ≤ R * c) :
    ∃ s : ℕ → ℝ, (∀ i, |s i| ≤ 1) ∧ (∀ i < l, Tight F W U π i (s i) c) ∧ ∀ {Q v ε}, HasForm A x (m + 1) Q v → Size (A.short x) (2 * (m + 1)) ((ω x).1 - v) ε →
      ‖F.cls (F.near F.z U) (Q - ∑ i ∈ range l, (π.c i * s i) • π.Θ i)‖ ≤ (ε + (B * t + (δ * S + B / S))) * rate F ^ (m + 1) := by
  have pt := b.pos; have := rate_pos (F := F); have := good.value.nonneg; have pδ := tail.nonneg fun _ => abs_nonneg _; have := Thom.rho_nonneg x
  have pc : 0 ≤ c := lc.trans' (by positivity)
  have active (i) (lt : i < l) : (∀ᶠ p in F.near F.z U, π.e i p = 0) ∨
      (∀ c : ℂ, HasForm A x (m + 1) (c.re • π.Θ i) (c • thomForm x)) ∧ Thom.rho x ≤ t ∧ Moderate A.Γ ((l + 2) ^ C) x :=
    (cov i).active.imp (fun h => inV.mp (h.near conv b.mem)) <| .imp_right <| .imp (fun h => le_of_pow_le_pow_left₀ four_ne_zero pt.le (by
      grw [h, b.eq, lt, pow_succ' t 7, ← mul_assoc, small, one_mul]; exact pow_le_pow_of_le_one pt.le b.one (by simp))) fun h => Moderate.mono h (by grw [lt])
  obtain edge | core := le_total (t ^ 6) (Thom.rho x)
  · refine ⟨0, by simp, fun i lt => (active i lt).elim (tight_off · pc) fun a => tight_small
      ((HasForm.norm_le conv b.mem on (by simpa using a.1 1) ((moderate a.2.1 a.2.2).2.1 edge)).trans lc), fun {Q v ε} form size => ?_⟩
    simpa using form.norm_le conv b.mem on (sub_sub_cancel (ω x).1 v ▸ ((good.edge edge).sub size).of_le (by linarith [show 0 ≤ δ * S + B / S by positivity]))
  have inside (i) (lt : i < l) := (cov i).core (by
    grw [core, lt, pow_succ' t 5, ← mul_assoc, small, one_mul, b.eq, ← pow_mul]; exact pow_le_pow_of_le_one pt.le b.one (by simp))
  have zero (i) (lt : i < l) (off : ∀ᶠ p in F.near F.z U, π.e i p = 0) : h i x.1 = 0 := by_contra fun ne => by
    obtain ⟨p, a, v, e⟩ := (((Around.near (A := A) ((Eventually.and (inside i lt) (((cov i).smooth.continuous.comp continuous_fst).continuousAt.eventually_ne ne)).mono
      fun y h p a v => h.1 p a v h.2) conv b.mem).and (inV.and off)).filter_mono (le_near on)).exists
    linarith [a v, le p]
  refine ⟨(h · x.1), fun i => (cov i).abs_le, fun i lt => ?_, fun {Q v ε} form size => ?_⟩
  · obtain off | a := active i lt
    · simp only [zero i lt off]; exact tight_off off pc
    obtain ⟨φ, eq, norm⟩ := (moderate a.2.1 a.2.2).2.2 i lt (by simpa using a.1 1)
    intro g R size pos top bdd
    rw [Patches.cycle, map_mul, Near.Arch.cls_congr _ (MvPolynomial.X_mem_supported.1 bdd.mem) (g * φ).2.one, ← smul_mul_assoc, ← sub_mul]
    · exact norm g R size
    refine inV.mp (Around.near (A := A) ?_ conv b.mem)
    filter_upwards [eq, inside i lt, (cov i).weight] with y eq inside weight p a v
    have w := v.trans_le (le p)
    change π.w i p * min (F.z p * g.1 p) _ = F.z p * (g.1 p * φ.1 p)
    obtain e | ne := eq_or_ne (h i y.1) 0
    · obtain k | k := (show 0 ≤ π.e i p from pe i p).eq_or_lt
      · simp [eq p a, e, ← k, show 0 ≤ F.z p * g.1 p from pos p]
      · simp [eq p a, weight p a k, e]
    have k := inside p a v ne
    rw [eq p a, weight p a (w.trans_le k), min_eq_left (by exact (top p).trans (max_le k (pe i p)))]; ring
  obtain ⟨close, S', size', le'⟩ := good.core core
  have patches : HasForm A x (m + 1) (∑ i ∈ range l, (π.c i * h i x.1) • π.Θ i) (∑ i ∈ range l, ((π.c i * h i x.1 : ℝ) : ℂ) • thomForm x) :=
    hasForm_sum fun i lt => (active i lt).elim (fun off => by simpa [zero i lt off] using HasForm.zero) fun a => a.1 (π.c i * h i x.1 : ℝ)
  have rest : ‖(f x.1).re - ∑ i ∈ range l, π.c i * h i x.1‖ ≤ δ :=
    ((hasSum_nat_add_iff' l).2 sum).norm_le_of_bounded tail fun i => (abs_mul ..).trans_le (mul_le_of_le_one_right (abs_nonneg _) (cov _).abs_le)
  replace rest : Size (A.short x) (2 * (m + 1)) ((((f x.1).re - ∑ i ∈ range l, π.c i * h i x.1 : ℝ) : ℂ) • thomForm x) (δ * S + B / S) := by
    by_cases k : Size (A.short x) (2 * (m + 1)) (thomForm x) S
    · exact (k.smul _).of_le (le_add_of_le_of_nonneg (by grw [Complex.norm_real, rest]) (by positivity))
    have big : S ≤ S' := le_of_not_ge (mt size'.of_le k)
    have := pS.trans_le big
    rw [sum_eq_zero fun i lt => by rw [zero i (mem_range.1 lt) ((active i (mem_range.1 lt)).resolve_right fun a => k (moderate a.2.1 a.2.2).1), mul_zero], sub_zero]
    exact (size'.smul _).of_le (le_add_of_nonneg_of_le (by positivity) (by grw [Complex.norm_real, Real.norm_eq_abs, Complex.abs_re_le_norm, big, ← le']; exact le_of_eq (by field_simp)))
  refine (hasForm_sub form (add_zero (_ : Tests.Poly P) ▸ patches.add (smul_zero (A := Tests.Poly P) (f x.1).im ▸ hasForm_smul real (f x.1).im))).norm_le conv b.mem on ?_
  convert size.neg.plus (close.plus rest) using 1
  rw [← sum_smul, ← Complex.ofReal_sum, Complex.ofReal_sub]
  linear_combination (norm := module) (-(f x.1).re_add_im) • thomForm x

variable (U A ω) in
def Approx (Q : Tests.Poly P) (ε : ℝ) : Prop :=
  ∀ y ∈ A.Ω, A.Converges U y → ∃ v, HasForm A y (m + 1) Q v ∧ Size (A.short y) (2 * (m + 1)) ((ω y).1 - v) ε

set_option maxHeartbeats 400000 in
theorem eventually_tight [Divisors P] (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) (h : IsSlender A.At F.z τ V W y₀ η) (fit : Fit A y₀) (one : y₀ ≤ 1) {b C}
    (shape : IsShape y₀ A f ω b) (dV : V ∈ Y.Div) (pe : ∀ i, 0 ≤ π.e i) (real : ∀ x ∈ A.Ω, HasForm A x (m + 1) 0 (Complex.I • thomForm x))
    (rapid : ∀ q : ℕ, Summable fun i : ℕ => |π.c i| * (i + 2) ^ q)
    (covers : ∀ x ∈ A.points V, ∃ h : ℕ → Mat _ → ℝ, HasSum (fun i => π.c i * h i x.1) (f x.1).re ∧ ∀ i, Covers A V W π C x i (h i)) (q : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ {U : Ultrafilter P} {x}, A.Converges U x → x ∈ A.Ω → Level F W l U → (∀ᶠ p in U, F.z p ≤ 2 * V p) →
      ∃ s : ℕ → ℝ, (∀ i, |s i| ≤ 1) ∧ (∀ i < l, Tight F W U π i (s i) ((l + 2) ^ q)⁻¹) ∧ ∀ {Q ε}, Approx U A ω Q ε →
        ‖F.cls (F.near F.z U) (Q - ∑ i ∈ range l, (π.c i * s i) • π.Θ i)‖ ≤ ε * rate F ^ (m + 1) + ((l + 2) ^ q : ℝ)⁻¹ := by
  obtain ⟨a, low, lC⟩ := ((h.exists_low fit one).and (eventually_gt_atTop C)).exists
  obtain ⟨e, thom⟩ := fit.exists_thom
  obtain ⟨k, frame⟩ := fit.crude.frame
  have := rate_pos (F := F); have := linearApproxConst_pos (m := m) (F := F)
  obtain ⟨u, u₁, u₂, u₃⟩ := ((convex_divisor_aux_of_bounded fun L => 2 * ((L ^ a) ^ b) ^ e).and ((convex_divisor_aux_of_bounded fun L => ((L ^ a) ^ b) ^ e * (1 + ((L ^ a) ^ b) ^ e)).and
    (convex_divisor_aux_of_bounded fun L => (L ^ a) ^ b * (3 * rate F ^ (m + 1) * L ^ q)))).exists
  obtain ⟨r, r₀, r₁, r₂, r₃⟩ := ((convex_divisor_aux_of_bounded (· ^ C)).and ((convex_divisor_aux_of_bounded fun L => L ^ u * (3 * rate F ^ (m + 1) * L ^ q)).and ((convex_divisor_aux_of_bounded (· ^ u)).and
    (convex_divisor_aux_of_bounded fun L => (L * (L ^ a) ^ b) ^ C * ((m + 2 : ℕ) * (L ^ a) ^ b) * L ^ u * (2 * ((L ^ a) ^ b) ^ 3 * (1 + Fintype.card (Idx (m + 2)) * ((L ^ a) ^ b) ^ k) ^ 2) *
      linearApproxConst m F * L ^ q)))).exists
  filter_upwards [eventually_exp r one_pos, (tendsto_sum_nat_add fun i => |π.c i| * (i + 2) ^ r).eventually_le_const one_pos] with l small tail U x conv mem level on
  have inV : ∀ᶠ p in F.near F.z U, 0 < V p := (near_of (Y.Div.smul_mem 2 dV) on).mono (by simp)
  obtain ⟨t, beside, lt, -, low⟩ := low conv mem level (le_near level.pos inV)
  have two : (2 : ℝ) ≤ l + 2 := by simp
  obtain ⟨y, same, p, good, bounds⟩ := shape.good beside (two.trans (le_self_pow₀ (by linarith) (by omega))) low
  replace conv := converges_same conv same; replace beside := beside.same fit same
  obtain ⟨w, sum, cov⟩ := covers y (conv.mem_points beside.mem (le_near level.pos inV))
  have pt := beside.pos
  replace lt : t ≤ 1 / (l + 2) ^ r := lt.trans ((le_div_iff₀' (by positivity)).2 small)
  have light : Summable fun i => |π.c (i + l)| := (summable_nat_add_iff (f := (|π.c ·|)) l).2 (by simpa using rapid 0)
  replace tail : ∑' i, |π.c (i + l)| ≤ 1 / (l + 2) ^ r := (le_div_iff₀ (by positivity)).2 <| tail.trans' <|
    hasSum_le (fun i => by gcongr; omega) (light.hasSum.mul_right _) ((summable_nat_add_iff (f := fun i => |π.c i| * (i + 2) ^ r) l).2 (rapid r)).hasSum
  refine (tight_at (S := (l + 2) ^ u) conv beside level.pos inV h.le pe (real y beside.mem) good (by positivity) sum light.hasSum cov
    (by grw [lt, r₀ _ two]; exact le_of_eq (by field_simp)) (by grw [lt, ← r₁ _ two]; field_simp; simp) fun ρ mod => ?_).imp fun s => .imp_right <| .imp_right fun k Q ε close => ?_
  swap
  · obtain ⟨v, form, size⟩ := close y beside.mem conv
    refine (k form size).trans ?_
    grw [tail, ← r₁ _ two, lt, ← r₂ _ two]; nth_grw 1 4 [← u₃ _ two]; exact le_of_eq (by field_simp; ring)
  replace bounds := bounds (rho_same same ▸ ρ.trans beside.one) ((mod.same same).mono (pow_le_pow_right₀ (by linarith) lC.le))
  obtain ⟨size, edge⟩ := thom beside bounds p (ρ.trans beside.one)
  replace size := size.of_le (u₁ _ two)
  refine ⟨size, fun k => (edge k).of_le (by grw [ρ, ← u₂ _ two]; linarith), fun i li form => ?_⟩
  obtain ⟨_, fr⟩ := frame _ y beside.mem bounds
  refine (exists_weight hY conv beside.mem level.pos (cov i).smooth ((cov i).two bounds) bounds fr form size).imp fun φ => .imp_right fun k g R s => (k g R s).trans ?_
  have β : Newton.len (Newton.βC · y) ≤ t :=
    ρ.trans' (le_mul_of_one_le_right (Thom.len_nonneg _) (p ▸ (pi_norm_le_iff_of_nonneg (Thom.len_nonneg _)).2 (Newton.norm_le_len _)))
  have := s.pos
  grw [Thom.α_le beside.inDom ((norm_fst_le y).trans bounds.norm), β, li, lt, ← r₃ _ two]
  exact le_of_eq (by field_simp)

end FormsAsCovers.Infinity.True
