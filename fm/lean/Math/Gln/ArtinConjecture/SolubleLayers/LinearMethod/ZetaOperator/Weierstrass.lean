import Mathlib
noncomputable section
open Filter Topology Polynomial PeriodPair
namespace ArtinSoluble.L.Op.WeierstrassTaylor
variable {L : PeriodPair} {f g : ℂ → ℂ} {z l ω c d : ℂ}

def Gen (P : ℂ → Prop) : Prop := ∀ z, ∀ᶠ w in 𝓝[≠] z, P w

theorem tendsto_shift (z l : ℂ) : Tendsto (· + l) (𝓝[≠] z) (𝓝[≠] (z + l)) := ((Homeomorph.addRight l).map_punctured_nhds_eq z).le

theorem tendsto_scale (z : ℂ) (h : c ≠ 0) : Tendsto (c * ·) (𝓝[≠] z) (𝓝[≠] (c * z)) :=
  ((Homeomorph.mulLeft₀ c h).map_punctured_nhds_eq z).le

namespace Gen
variable {P Q : ℂ → Prop} (h : Gen P)
include h

theorem mono (k : ∀ w, P w → Q w) : Gen Q := fun z => (h z).mono k
theorem and (k : Gen Q) : Gen fun w => P w ∧ Q w := fun z => (h z).and (k z)
theorem shift (l : ℂ) : Gen fun w => P (w + l) := fun z => (tendsto_shift z l).eventually (h _)
theorem scale (hc : c ≠ 0) : Gen fun w => P (c * w) := fun z => (tendsto_scale z hc).eventually (h _)
theorem neg : Gen fun w => P (-w) := by simpa using h.scale (c := -1) (by simp)

end Gen

theorem gen_eq (hf : Meromorphic f) (hg : Meromorphic g) (e : f =ᶠ[𝓝[≠] z] g) : Gen fun w => f w = g w := fun y => by
  have := (hf.sub hg).meromorphicOn (s := .univ) |>.meromorphicOrderAt_ne_top_of_isPreconnected (x := y) (y := z)
    isPreconnected_univ trivial trivial
  simp only [ne_eq, not_imp_not, meromorphicOrderAt_eq_top_iff, Pi.sub_apply, sub_eq_zero] at this
  exact this e

theorem gen_notMem (L : PeriodPair) : Gen (· ∉ L.lattice) := fun z =>
  eventually_nhdsWithin_iff.2 (mem_of_superset (L.compl_lattice_sdiff_singleton_mem_nhds z) fun _ a b c => a ⟨c, b⟩)

theorem lim (h : ContinuousAt f z) : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := h.mono_left nhdsWithin_le_nhds

theorem lim_eval (h : AnalyticAt ℂ f z) (Q : ℂ[X]) : Tendsto (fun w => Q.eval (f w)) (𝓝[≠] z) (𝓝 (Q.eval (f z))) :=
  lim (Q.continuousAt.comp h.continuousAt)

def Reg (f : ℂ → ℂ) (z : ℂ) : Prop := ∃ c, Tendsto f (𝓝[≠] z) (𝓝 c)

theorem reg (h : AnalyticAt ℂ f z) : Reg f z := ⟨_, lim h.continuousAt⟩
theorem Reg.const (c : ℂ) : Reg (fun _ => c) z := ⟨_, tendsto_const_nhds⟩
theorem Reg.add : Reg f z → Reg g z → Reg (fun w => f w + g w) z := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩
theorem Reg.sub : Reg f z → Reg g z → Reg (fun w => f w - g w) z := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.sub k⟩
theorem Reg.mul : Reg f z → Reg g z → Reg (fun w => f w * g w) z := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩

theorem reg_shift : Reg (fun w => f (w + l)) z ↔ Reg f (z + l) := exists_congr fun _ => by
  rw [← show map (· + l) (𝓝[≠] z) = 𝓝[≠] (z + l) from (Homeomorph.addRight l).map_punctured_nhds_eq z]; rfl

theorem reg_scale (h : c ≠ 0) : Reg (fun w => f (c * w)) z ↔ Reg f (c * z) := exists_congr fun _ => by
  rw [← show map (c * ·) (𝓝[≠] z) = 𝓝[≠] (c * z) from (Homeomorph.mulLeft₀ c h).map_punctured_nhds_eq z]; rfl

theorem gen_ne (hf : Meromorphic f) (h : ¬ Reg f z) {Q : ℂ[X]} (hQ : Q ≠ 0) : Gen fun w => Q.eval (f w) ≠ 0 := fun y => by
  have (c : ℂ) : ∀ᶠ w in 𝓝[≠] y, f w - c ≠ 0 := ((hf y).sub (.const c y)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    fun e => h ⟨c, tendsto_nhds_of_eventually_eq (gen_eq hf (.const c) (e.mono fun _ => sub_eq_zero.1) z)⟩
  exact ((finite_setOf_isRoot hQ).eventually_all.2 fun c _ => this c).mono fun w h e => h _ e (sub_self _)

theorem lowest (hg : Meromorphic g) (h : ¬ Reg g z) {P Q : ℂ[X]} (hQ : Q ≠ 0) (e : Gen fun w => P.eval (g w) = f w * Q.eval (g w)) :
    ∃ P Q : ℂ[X], (∀ x, P.eval x = 0 → Q.eval x ≠ 0) ∧ Gen fun w => P.eval (g w) = f w * Q.eval (g w) := by
  obtain ⟨P, Q, R, c, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' P Q hQ
  refine ⟨P, Q, fun x a b => not_isUnit_X_sub_C x (c (dvd_iff_isRoot.2 a) (dvd_iff_isRoot.2 b)),
    (e.and (gen_ne hg h (left_ne_zero_of_mul hQ))).mono fun w ⟨e, h⟩ => mul_left_cancel₀ h ?_⟩
  simpa only [eval_mul, mul_left_comm] using e

theorem frac_val {P Q : ℂ[X]} (e : Gen fun w => P.eval (g w) = f w * Q.eval (g w)) (hg : AnalyticAt ℂ g z)
    (hf : Tendsto f (𝓝[≠] z) (𝓝 c)) : P.eval (g z) = c * Q.eval (g z) :=
  tendsto_nhds_unique_of_eventuallyEq (lim_eval hg P) (hf.mul (lim_eval hg Q)) (e z)

theorem frac_reg {P Q : ℂ[X]} (e : Gen fun w => P.eval (g w) = f w * Q.eval (g w)) (hg : AnalyticAt ℂ g z)
    (h : Q.eval (g z) ≠ 0) : Reg f z :=
  ⟨_, ((lim_eval hg P).div (lim_eval hg Q) h).congr'
    (((e z).and ((lim_eval hg Q).eventually_ne h)).mono fun _ h => div_eq_of_eq_mul h.2 h.1)⟩

structure IsEll (L : PeriodPair) (f : ℂ → ℂ) : Prop where
  mero : Meromorphic f
  per : ∀ l ∈ L.lattice, Gen fun w => f (w + l) = f w

theorem ell_const (c : ℂ) : IsEll L fun _ => c := ⟨.const c, fun _ _ _ => by simp⟩

theorem ell_wp : IsEll L ℘[L] := ⟨L.meromorphic_weierstrassP, fun l h _ => .of_forall (L.weierstrassP_add_coe · ⟨l, h⟩)⟩

theorem reg_wp : Reg ℘[L] z ↔ z ∉ L.lattice := by
  refine ⟨fun h hz => ?_, fun h => reg (L.analyticOnNhd_weierstrassP z h)⟩
  have := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (L.meromorphic_weierstrassP z)).1 h
  rw [L.order_weierstrassP z hz] at this
  exact absurd this (by decide)

theorem reg_eval (h : z ∉ L.lattice) (Q : ℂ[X]) : Reg (fun w => Q.eval (℘[L] w)) z :=
  ⟨_, lim_eval (L.analyticOnNhd_weierstrassP z h) Q⟩

theorem tendsto_wp : Tendsto (fun w => w ^ 2 * ℘[L] w) (𝓝[≠] 0) (𝓝 1) := by
  have : Tendsto (fun w => w ^ 2 * L.weierstrassPExcept 0 w + 1) (𝓝[≠] 0) (𝓝 1) := by
    simpa using ((lim (continuousAt_pow 0 2)).mul (lim (L.analyticAt_weierstrassPExcept 0).continuousAt)).add_const 1
  refine tendsto_nhdsWithin_congr (fun w (h : w ≠ 0) => ?_) this
  simp [← L.weierstrassPExcept_add 0, mul_add, h]

namespace IsEll
variable (h : IsEll L f)
include h

theorem add (k : IsEll L g) : IsEll L fun w => f w + g w :=
  ⟨h.mero.add k.mero, fun l hl => ((h.per l hl).and (k.per l hl)).mono fun _ e => by simp only [e]⟩

theorem mul (k : IsEll L g) : IsEll L fun w => f w * g w :=
  ⟨h.mero.mul k.mero, fun l hl => ((h.per l hl).and (k.per l hl)).mono fun _ e => by simp only [e]⟩

theorem sub (k : IsEll L g) : IsEll L fun w => f w - g w := by simpa [sub_eq_add_neg] using h.add (k.mul (ell_const (-1)))

theorem inv : IsEll L fun w => (f w)⁻¹ := ⟨fun z => (h.mero z).inv, by simpa using h.per⟩

theorem poly (Q : ℂ[X]) : IsEll L fun w => Q.eval (f w) := by
  induction Q using Polynomial.induction_on with
  | C c => simpa using ell_const c
  | add _ _ a b => simpa using a.add b
  | monomial n c a => simpa [pow_succ, mul_assoc] using a.mul h

theorem shift (c : ℂ) : IsEll L fun w => f (w + c) :=
  ⟨fun z => (h.mero _).comp_analyticAt (g := (· + c)) (by fun_prop), fun l hl => by
    simpa only [add_right_comm] using (h.per l hl).shift c⟩

theorem scale (h0 : c ≠ 0) (hc : ∀ l ∈ L.lattice, c * l ∈ L.lattice) : IsEll L fun w => f (c * w) :=
  ⟨fun z => (h.mero _).comp_analyticAt (g := (c * ·)) (by fun_prop), fun l hl => by
    simpa only [mul_add] using (h.per _ (hc l hl)).scale h0⟩

theorem neg : IsEll L fun w => f (-w) := by simpa using h.scale (c := -1) (by simp) (by simp)

theorem deriv : IsEll L (deriv f) := ⟨h.mero.deriv, fun l hl z =>
  (EventuallyEq.nhdsNE_deriv (h.per l hl z)).mono fun w e => by rw [← e, deriv_comp_add_const]⟩

theorem tendsto (hl : l - z ∈ L.lattice) (t : Tendsto f (𝓝[≠] l) (𝓝 c)) : Tendsto f (𝓝[≠] z) (𝓝 c) := by
  rw [← add_sub_cancel z l] at t
  exact (t.comp (tendsto_shift _ _)).congr' (h.per _ hl z)

theorem liouville (r : ∀ z, Reg f z) : ∃ c, Gen fun w => f w = c := by
  choose F t using r
  have an (z) : AnalyticAt ℂ F z ∧ f =ᶠ[𝓝[≠] z] F :=
    have e : f =ᶠ[𝓝[≠] z] F := (h.mero z).eventually_analyticAt.mono fun w a => tendsto_nhds_unique (lim a.continuousAt) (t w)
    ⟨((h.mero z).congr e).analyticAt (continuousAt_iff_punctured_nhds.2 ((t z).congr' e)), e⟩
  have d : Differentiable ℂ F := fun z => (an z).1.differentiableAt
  have := IsZLattice.isCompact_range_of_periodic L.lattice F d.continuous fun z l hl =>
    tendsto_nhds_unique (h.tendsto (by simpa) (t (z + l))) (t z)
  exact ⟨F 0, fun z => (an z).2.mono fun w e => e.trans (d.apply_eq_apply_of_bounded this.isBounded _ _)⟩

theorem even_poly (ev : ∀ w, f (-w) = f w) (r : ∀ z ∉ L.lattice, Reg f z) : ∃ A : ℂ[X], Gen fun w => A.eval (℘[L] w) = f w := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Reg (fun w => w ^ n * f w) 0 := (h.mero 0).imp fun n a => by simpa using reg a
  induction n generalizing f with
  | zero =>
    obtain ⟨c, e⟩ := h.liouville fun z => (em _).elim
      (fun hz => hn.imp fun c t => h.tendsto (l := 0) (by simpa using hz) (by simpa using t)) (r z)
    exact ⟨C c, e.mono (by simp +contextual)⟩
  | succ n ih =>
    obtain ⟨c, t⟩ := hn
    obtain ⟨A, tA⟩ : ∃ A : ℂ[X], Tendsto (fun w => w ^ (n + 1) * (f w - A.eval (℘[L] w))) (𝓝[≠] 0) (𝓝 0) := by
      obtain ⟨m, e⟩ | o := (n + 1).even_or_odd
      · refine ⟨C c * X ^ m, ?_⟩
        convert t.sub (((tendsto_wp (L := L)).pow m).const_mul c) using 2 <;> simp [e]; ring
      · have s : Tendsto (fun w : ℂ => -w) (𝓝[≠] 0) (𝓝[≠] 0) := by simpa using tendsto_scale (c := -1) 0
        obtain rfl : c = 0 := by simpa [ev, o.neg_pow, ← two_mul] using t.add (t.comp s)
        exact ⟨0, by simpa using t⟩
    have k := h.sub (ell_wp.poly A)
    obtain ⟨B, e⟩ := ih k (by simp [ev]) (fun z hz => (r z hz).sub (reg_eval hz A)) <| by
      have a : MeromorphicAt (fun w => w ^ (n + 1) * (f w - A.eval (℘[L] w))) 0 := ((MeromorphicAt.id 0).pow _).mul (k.mero 0)
      refine ⟨_, tendsto_nhdsWithin_congr (fun w (h : w ≠ 0) => ?_)
        ((a.update 0 0).analyticAt (continuousAt_update_same.2 tA)).differentiableAt.hasDerivAt.tendsto_slope⟩
      simp [slope, h, pow_succ', mul_assoc]
    exact ⟨A + B, e.mono (by simp +contextual)⟩

theorem exists_den : ∃ Q : ℂ[X], (Q ≠ 0 ∧ ∀ x, Q.eval x = 0 → ∃ z ∉ L.lattice, ¬ Reg f z ∧ ℘[L] z = x) ∧
    ∀ z ∉ L.lattice, Reg (fun w => f w * Q.eval (℘[L] w)) z := by
  have key {S : Set ℂ} (hS : IsCompact S) : ∃ Q : ℂ[X], (Q ≠ 0 ∧ ∀ x, Q.eval x = 0 → ∃ z ∉ L.lattice, ¬ Reg f z ∧ ℘[L] z = x) ∧
      ∀ z ∈ S, z ∉ L.lattice → Reg (fun w => f w * Q.eval (℘[L] w)) z := by
    refine hS.induction_on ⟨1, by simp⟩ (fun s t st ⟨Q, a, b⟩ => ⟨Q, a, fun z hz => b z (st hz)⟩) ?_ fun z _ => ?_
    · rintro s t ⟨P, a, b⟩ ⟨Q, c, d⟩
      refine ⟨P * Q, ⟨mul_ne_zero a.1 c.1, fun x e => (root_mul.1 e).elim (a.2 x) (c.2 x)⟩, ?_⟩
      rintro z (m | m) hz
      · simpa [mul_assoc] using (b z m hz).mul (reg_eval hz Q)
      · simpa [mul_left_comm] using (reg_eval hz P).mul (d z m hz)
    · obtain ⟨Q, a, b⟩ : ∃ Q : ℂ[X], (Q ≠ 0 ∧ ∀ x, Q.eval x = 0 → ∃ z ∉ L.lattice, ¬ Reg f z ∧ ℘[L] z = x) ∧
          (z ∉ L.lattice → Reg (fun w => f w * Q.eval (℘[L] w)) z) := by
        by_cases! r : z ∉ L.lattice → Reg f z
        · exact ⟨1, by simpa⟩
        obtain ⟨n, a⟩ := h.mero z
        refine ⟨(X - C (℘[L] z)) ^ n, ⟨pow_ne_zero _ (X_sub_C_ne_zero _), fun x e => ⟨z, r.1, r.2, ?_⟩⟩, fun hz =>
          ⟨_, tendsto_nhdsWithin_congr (fun w hw => ?_) ((lim a.continuousAt).mul
            ((L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt.tendsto_slope.pow n))⟩⟩
        · simp [sub_eq_zero] at e; exact e.1.symm
        · have : w - z ≠ 0 := sub_ne_zero.2 hw
          simp [slope, mul_pow]; field_simp
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 (h.mero z).eventually_analyticAt), Q, a, fun w m hw => ?_⟩
      obtain rfl | e := eq_or_ne w z
      exacts [b hw, (reg (m e)).mul (reg_eval hw Q)]
  obtain ⟨Q, a, b⟩ := key (ZSpan.fundamentalDomain_isBounded L.basis).isCompact_closure
  refine ⟨Q, a, fun z hz => ?_⟩
  have m : ZSpan.fract L.basis z - z ∈ L.lattice := by
    rw [ZSpan.fract, sub_sub_cancel_left, neg_mem_iff, L.lattice_eq_span_range_basis]; exact Subtype.prop _
  exact (b _ (subset_closure (ZSpan.fract_mem_fundamentalDomain _ z)) fun e => hz (by simpa using sub_mem e m)).imp
    fun _ => (h.mul (ell_wp.poly Q)).tendsto m

end IsEll

theorem wp_surj (L : PeriodPair) (x : ℂ) : ∃ z ∉ L.lattice, ℘[L] z = x := by
  by_contra! h
  have k := ((ell_wp (L := L)).sub (ell_const x)).inv
  obtain ⟨c, e⟩ := k.liouville fun z => by
    by_cases hz : z ∈ L.lattice
    · have s := lim (continuousAt_pow 0 2)
      refine ⟨_, k.tendsto (l := 0) (by simpa) (tendsto_nhdsWithin_congr (fun w (h : w ≠ 0) => ?_)
        (s.div ((tendsto_wp (L := L)).sub (s.mul_const x)) (by simp)))⟩
      rw [Pi.div_apply, ← mul_sub, div_mul_cancel_left₀ (by simpa)]
    · exact reg (((L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const).inv (sub_ne_zero.2 (h z hz)))
  exact reg_wp.1 ⟨c⁻¹ + x, tendsto_nhds_of_eventually_eq ((e 0).mono fun w e => by simp [← e])⟩ L.lattice.zero_mem

structure Half (L : PeriodPair) (ω : ℂ) : Prop where
  ne : ω ∉ L.lattice
  two : 2 * ω ∈ L.lattice

namespace Half
variable (h : Half L ω)
include h

theorem even (w : ℂ) : ℘[L] (-w + ω) = ℘[L] (w + ω) := by
  rw [← L.weierstrassP_neg, ← L.weierstrassP_add_coe _ ⟨_, h.two⟩]; congr 1; ring

theorem deriv : ℘'[L] ω = 0 := by
  simpa [two_mul, CharZero.eq_neg_self_iff] using L.derivWeierstrassP_add_coe (-ω) ⟨_, h.two⟩

theorem inj (hz : z ∉ L.lattice) (eq : ℘[L] z = ℘[L] ω) : z + ω ∈ L.lattice := by
  obtain ⟨Q, a, b⟩ := ((ell_wp (L := L)).shift ω).exists_den
  obtain ⟨P, e⟩ := ((ell_wp.shift ω).mul (ell_wp.poly Q)).even_poly (by simp [h.even]) b
  obtain ⟨P, Q, c, e⟩ := lowest L.meromorphic_weierstrassP (z := 0) (by simp [reg_wp]) a.1 e
  by_contra n
  obtain ⟨x, t⟩ := reg_shift.2 (reg_wp.2 n)
  have v := frac_val e (L.analyticOnNhd_weierstrassP z hz) t
  rw [eq] at v
  exact reg_wp.1 (reg_shift.1 (frac_reg e (L.analyticOnNhd_weierstrassP ω h.ne) fun q => c _ (by simp [v, q]) q)) (two_mul ω ▸ h.two)

end Half

theorem exists_halves (L : PeriodPair) : ∃ a b c, Half L a ∧ Half L b ∧ Half L c ∧ ℘[L] a ≠ ℘[L] b ∧ ℘[L] a ≠ ℘[L] c ∧ ℘[L] b ≠ ℘[L] c ∧
    ∀ z ∉ L.lattice, ℘'[L] z ^ 2 = 4 * (℘[L] z - ℘[L] a) * (℘[L] z - ℘[L] b) * (℘[L] z - ℘[L] c) := by
  obtain ⟨a, b, ha, hb, n⟩ : ∃ a b, Half L a ∧ Half L b ∧ a + b ∉ L.lattice :=
    ⟨_, _, ⟨L.ω₁_div_two_notMem_lattice, by simp [two_mul, ω₁_mem_lattice]⟩,
      ⟨L.ω₂_div_two_notMem_lattice, by simp [two_mul, ω₂_mem_lattice]⟩, by
      simpa [inv_mul_eq_div] using (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)⟩
  have hc : Half L (a + b) := ⟨n, mul_add 2 a b ▸ add_mem ha.two hb.two⟩
  have ab : ℘[L] a ≠ ℘[L] b := mt (hb.inj ha.ne) n
  have ac : ℘[L] a ≠ ℘[L] (a + b) := fun e => hb.ne (by convert sub_mem (hc.inj ha.ne e) ha.two using 1; ring)
  have bc : ℘[L] b ≠ ℘[L] (a + b) := fun e => ha.ne (by convert sub_mem (hc.inj hb.ne e) hb.two using 1; ring)
  refine ⟨a, b, _, ha, hb, hc, ab, ac, bc, fun z hz => ?_⟩
  have r {a} (h : Half L a) := h.deriv ▸ L.derivWeierstrassP_sq a h.ne
  have ra := r ha; have rb := r hb; have rc := r hc
  rw [L.derivWeierstrassP_sq z hz]
  generalize ℘[L] a = A, ℘[L] b = B, ℘[L] (a + b) = C, ℘[L] z = x at *
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ab) (sub_ne_zero.2 ac)) (sub_ne_zero.2 bc))
  linear_combination (C - B) * (x - B) * (x - C) * ra + (A - C) * (x - A) * (x - C) * rb + (B - A) * (x - A) * (x - B) * rc

theorem IsEll.exists_poly (h : IsEll L f) (r : ∀ z ∉ L.lattice, Reg f z) :
    ∃ A B : ℂ[X], Gen fun w => f w = A.eval (℘[L] w) + ℘'[L] w * B.eval (℘[L] w) := by
  have r' (z) (hz : z ∉ L.lattice) : Reg (fun w => f (-w)) z := by
    simpa using (reg_scale (by simp)).2 (r (-1 * z) (by simpa))
  obtain ⟨A, eA⟩ := (h.add h.neg).even_poly (by simp [add_comm]) fun z hz => (r z hz).add (r' z hz)
  obtain ⟨B, eB⟩ := ((h.sub h.neg).mul (g := ℘'[L]) (L.deriv_weierstrassP ▸ ell_wp.deriv)).even_poly (fun w => by simp; ring)
    fun z hz => ((r z hz).sub (r' z hz)).mul (reg (L.analyticOnNhd_derivWeierstrassP z hz))
  have root {a} (k : Half L a) : X - C (℘[L] a) ∣ B := by
    obtain ⟨c, t⟩ := (r a k.ne).sub (r' a k.ne)
    simpa [k.deriv, dvd_iff_isRoot] using tendsto_nhds_unique_of_eventuallyEq (lim_eval (L.analyticOnNhd_weierstrassP a k.ne) B)
      (t.mul (lim (L.analyticOnNhd_derivWeierstrassP a k.ne).continuousAt)) (eB a)
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc, sq⟩ := exists_halves L
  have cop {x y : ℂ} (h : x ≠ y) := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h).isUnit
  obtain ⟨B, rfl⟩ := ((cop ac).mul_left (cop bc)).mul_dvd ((cop ab).mul_dvd (root ha) (root hb)) (root hc)
  have ne := gen_ne L.meromorphic_weierstrassP (z := 0) (by simp [reg_wp])
    (Q := C 4 * (X - C (℘[L] a)) * (X - C (℘[L] b)) * (X - C (℘[L] c))) (by simp [X_sub_C_ne_zero])
  refine ⟨C 2⁻¹ * A, C 8⁻¹ * B, (eA.and (eB.and (ne.and (gen_notMem L)))).mono fun w ⟨eA, eB, ne, hw⟩ => ?_⟩
  simp only [eval_mul, eval_sub, eval_C, eval_X] at eB ne ⊢
  rw [← sq w hw] at ne
  apply mul_left_cancel₀ (ne_zero_pow two_ne_zero ne)
  linear_combination -℘'[L] w * eA / 2 - eB / 2 - B.eval (℘[L] w) * sq w hw / 8

end ArtinSoluble.L.Op.WeierstrassTaylor
