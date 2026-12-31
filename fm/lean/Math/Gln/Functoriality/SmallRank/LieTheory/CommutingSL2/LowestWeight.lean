import Mathlib
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
structure Tw (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  a0 : Module.End ℂ V
  ap : Module.End ℂ V
  am : Module.End ℂ V
  b0 : Module.End ℂ V
  bp : Module.End ℂ V
  bm : Module.End ℂ V
  a0p : a0 * ap - ap * a0 = ap
  a0m : a0 * am - am * a0 = -am
  raisingLoweringCommutator : ap * am - am * ap = a0 + a0
  b0p : b0 * bp - bp * b0 = bp
  b0m : b0 * bm - bm * b0 = -bm
  bracket_bp_bm : bp * bm - bm * bp = b0 + b0
  c00 : a0 * b0 = b0 * a0
  c0p : a0 * bp = bp * a0
  c0m : a0 * bm = bm * a0
  cp0 : ap * b0 = b0 * ap
  cpp : ap * bp = bp * ap
  cpm : ap * bm = bm * ap
  cm0 : am * b0 = b0 * am
  cmp : am * bp = bp * am
  cmm : am * bm = bm * am
  ad0 : ∀ x y, ⟪a0 x, y⟫_ℂ = ⟪x, b0 y⟫_ℂ
  adp : ∀ x y, ⟪ap x, y⟫_ℂ = ⟪x, bm y⟫_ℂ
  adm : ∀ x y, ⟪am x, y⟫_ℂ = ⟪x, bp y⟫_ℂ
  casimirA : a0 * a0 + a0 * a0 + ap * am + am * ap = 0
  casimirB : b0 * b0 + b0 * b0 + bp * bm + bm * bp = 0
namespace Tw
variable (T : Tw V)
def j0 : Module.End ℂ V := T.a0 + T.b0
def jp : Module.End ℂ V := T.ap + T.bp
def jm : Module.End ℂ V := T.am + T.bm
def c0 : Module.End ℂ V := T.a0 - T.b0
def cp : Module.End ℂ V := T.ap - T.bp
def cm : Module.End ℂ V := T.am - T.bm
theorem commutator_j0_jp : T.j0 * T.jp - T.jp * T.j0 = T.jp := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) T.a0p + T.b0p + T.c0p - T.cp0
theorem commutator_j0_jm : T.j0 * T.jm - T.jm * T.j0 = -T.jm := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) T.a0m + T.b0m + T.c0m - T.cm0
theorem lie_jp_jm : T.jp * T.jm - T.jm * T.jp = T.j0 + T.j0 := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) T.raisingLoweringCommutator + T.bracket_bp_bm + T.cpm - T.cmp
theorem lie_j0_cp : T.j0 * T.cp - T.cp * T.j0 = T.cp := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) T.a0p - T.b0p - T.c0p - T.cp0
theorem commute_j0_c0 : T.j0 * T.c0 = T.c0 * T.j0 := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) -T.c00 - T.c00
theorem lie_j0_cm : T.j0 * T.cm - T.cm * T.j0 = -T.cm := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) T.a0m - T.b0m - T.c0m - T.cm0
theorem commute_jp_cp : T.jp * T.cp = T.cp * T.jp := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) -T.cpp - T.cpp
theorem lie_jp_cm : T.jp * T.cm - T.cm * T.jp = T.c0 + T.c0 := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) T.raisingLoweringCommutator - T.bracket_bp_bm - T.cpm - T.cmp
theorem lie_cp_cm : T.cp * T.cm - T.cm * T.cp = T.j0 + T.j0 := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) T.raisingLoweringCommutator + T.bracket_bp_bm - T.cpm + T.cmp
theorem mixed_casimir_eq_zero : T.j0 * T.c0 + T.j0 * T.c0 + T.jp * T.cm + T.jm * T.cp = 0 := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) T.casimirA - T.casimirB - T.c00 - T.c00 - T.cpm - T.cmp
theorem casimir_c_add_casimir_j_eq_zero : (T.c0 * T.c0 + T.c0 * T.c0 + T.cp * T.cm + T.cm * T.cp) +
    (T.j0 * T.j0 + T.j0 * T.j0 + T.jp * T.jm + T.jm * T.jp) = 0 := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) 2 • T.casimirA + 2 • T.casimirB
theorem v1 {A B C : Module.End ℂ V} (h : A * B - B * A = C) (x : V) : A (B x) = B (A x) + C x := by
  have := LinearMap.congr_fun h x
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
  rw [← this]; abel
theorem v2 {A B : Module.End ℂ V} (h : A * B = B * A) (x : V) : A (B x) = B (A x) := LinearMap.congr_fun h x
theorem ad_j0 (x y) : ⟪T.j0 x, y⟫_ℂ = ⟪x, T.j0 y⟫_ℂ := by
  have h : ⟪T.b0 x, y⟫_ℂ = ⟪x, T.a0 y⟫_ℂ := by rw [← inner_conj_symm, ← T.ad0, inner_conj_symm]
  simp only [j0, LinearMap.add_apply, inner_add_left, inner_add_right, T.ad0, h]; ring
theorem ad_c0 (x y) : ⟪T.c0 x, y⟫_ℂ = -⟪x, T.c0 y⟫_ℂ := by
  have h : ⟪T.b0 x, y⟫_ℂ = ⟪x, T.a0 y⟫_ℂ := by rw [← inner_conj_symm, ← T.ad0, inner_conj_symm]
  simp only [c0, LinearMap.sub_apply, inner_sub_left, inner_sub_right, T.ad0, h]; ring
theorem inner_jm_left (x y) : ⟪T.jm x, y⟫_ℂ = ⟪x, T.jp y⟫_ℂ := by
  have h : ⟪T.bm x, y⟫_ℂ = ⟪x, T.ap y⟫_ℂ := by rw [← inner_conj_symm, ← T.adp, inner_conj_symm]
  simp only [jm, jp, LinearMap.add_apply, inner_add_left, inner_add_right, T.adm, h]; ring
theorem ad_cm (x y) : ⟪T.cm x, y⟫_ℂ = -⟪x, T.cp y⟫_ℂ := by
  have h : ⟪T.bm x, y⟫_ℂ = ⟪x, T.ap y⟫_ℂ := by rw [← inner_conj_symm, ← T.adp, inner_conj_symm]
  simp only [cm, cp, LinearMap.sub_apply, inner_sub_left, inner_sub_right, T.adm, h]; ring
theorem inner_cp_left (x y) : ⟪T.cp x, y⟫_ℂ = -⟪x, T.cm y⟫_ℂ := by
  rw [← inner_conj_symm (T.cp x) y, show ⟪y, T.cp x⟫_ℂ = -⟪T.cm y, x⟫_ℂ by rw [ad_cm, neg_neg], map_neg, inner_conj_symm]
structure HasHighestWeight₂ (x : V) (m : ℝ) : Prop where
  up : T.jp x = 0
  wt : T.j0 x = (m : ℂ) • x
variable {T} {v : V} {m : ℝ}
theorem ns (x : V) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; simp
theorem HasHighestWeight₂.nm (h : T.HasHighestWeight₂ v m) : ‖T.jm v‖ ^ 2 = 2 * m * ‖v‖ ^ 2 := by
  have e : ⟪T.jm v, T.jm v⟫_ℂ = 2 * m * ⟪v, v⟫_ℂ := by
    rw [inner_jm_left, v1 T.lie_jp_jm, h.up, map_zero, zero_add, LinearMap.add_apply, h.wt, inner_add_right, inner_smul_right]
    ring
  rw [ns, ns] at e
  exact_mod_cast e
theorem HasHighestWeight₂.nonneg (h : T.HasHighestWeight₂ v m) (v0 : v ≠ 0) : 0 ≤ m := by
  have := h.nm
  have p : 0 < ‖v‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖T.jm v‖]
def low (T : Tw V) (v : V) (m : ℝ) : V :=
  T.cm v + (((m + 1) * (4 * m + 2) : ℝ) : ℂ)⁻¹ • T.jm (T.jm (T.cp v))
section calc1
variable (h : T.HasHighestWeight₂ v m)
include h
theorem a_up : T.jp (T.cp v) = 0 := by rw [v2 T.commute_jp_cp, h.up, map_zero]
theorem a_wt : T.j0 (T.cp v) = ((m + 1 : ℝ) : ℂ) • T.cp v := by
  rw [v1 T.lie_j0_cp, h.wt, map_smul]; push_cast; module
theorem b_wt : T.j0 (T.c0 v) = (m : ℂ) • T.c0 v := by rw [v2 T.commute_j0_c0, h.wt, map_smul]
theorem c_wt : T.j0 (T.cm v) = ((m - 1 : ℝ) : ℂ) • T.cm v := by
  rw [v1 T.lie_j0_cm, h.wt, map_smul, LinearMap.neg_apply]; push_cast; module
theorem c_up : T.jp (T.cm v) = T.c0 v + T.c0 v := by
  rw [v1 T.lie_jp_cm, h.up, map_zero, zero_add, LinearMap.add_apply]
theorem e1 : (((2 * m + 2 : ℝ)) : ℂ) • T.c0 v + T.jm (T.cp v) = 0 := by
  have := LinearMap.congr_fun T.mixed_casimir_eq_zero v
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at this
  rw [b_wt h, c_up h] at this
  rw [← this]; push_cast; module
theorem m1_wt : T.j0 (T.jm (T.cp v)) = (m : ℂ) • T.jm (T.cp v) := by
  rw [v1 T.commutator_j0_jm, a_wt h, map_smul, LinearMap.neg_apply]; push_cast; module
theorem m1_up : T.jp (T.jm (T.cp v)) = (((2 * m + 2 : ℝ)) : ℂ) • T.cp v := by
  rw [v1 T.lie_jp_jm, a_up h, map_zero, zero_add, LinearMap.add_apply, a_wt h]; push_cast; module
theorem m2_wt : T.j0 (T.jm (T.jm (T.cp v))) = ((m - 1 : ℝ) : ℂ) • T.jm (T.jm (T.cp v)) := by
  rw [v1 T.commutator_j0_jm, m1_wt h, map_smul, LinearMap.neg_apply]; push_cast; module
theorem m2_up : T.jp (T.jm (T.jm (T.cp v))) = (((4 * m + 2 : ℝ)) : ℂ) • T.jm (T.cp v) := by
  rw [v1 T.lie_jp_jm, m1_up h, map_smul, LinearMap.add_apply, m1_wt h]; push_cast; module
theorem hasHighestWeight_low (m0 : 0 ≤ m) : T.HasHighestWeight₂ (low T v m) (m - 1) where
  up := by
    have n1 : ((m + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : m + 1 ≠ 0)
    have n2 : ((4 * m + 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 4 * m + 2 ≠ 0)
    have n3 : ((2 : ℂ)) ≠ 0 := two_ne_zero
    rw [low, map_add, map_smul, c_up h, m2_up h, smul_smul]
    have e := e1 h
    have f : T.jm (T.cp v) = -(((2 * m + 2 : ℝ)) : ℂ) • T.c0 v := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right e
    rw [f, smul_smul, ← one_smul ℂ (T.c0 v), smul_smul, ← add_smul, ← add_smul]
    convert zero_smul ℂ (T.c0 v)
    push_cast at n1 n2 ⊢
    have key : ∀ p q : ℂ, p ≠ 0 → q ≠ 0 → 1 + 1 + ((p * q)⁻¹ * q) * (-(2 * p)) = 0 := fun p q a b => by field_simp; ring
    linear_combination key _ _ n1 n2
  wt := by
    rw [low, map_add, map_smul, c_wt h, m2_wt h, smul_add, smul_comm]
end calc1
theorem fin_alg {m W N B C : ℝ} (m0 : 0 ≤ m) (N0 : 0 < N) (i : (2 * m + 2) ^ 2 * B = (2 * m + 2) * W)
    (ii : C * ((m + 1) * (2 * m + 1)) = W) (iii : W - C = 2 * m * N) (iv : 2 * B + C + W = 2 * m * (m + 1) * N) :
    m = 1 ∨ (m = 0 ∧ W = 0) := by
  have h1 : 0 < 2 * m + 2 := by positivity
  have hB : (2 * m + 2) * B = W := mul_left_cancel₀ h1.ne' (by linear_combination i)
  have h2 : 0 < m + 1 := by positivity
  have h3 : 0 < 2 * m + 1 := by positivity
  have v : W * (2 * m + 3) = 2 * m * (m + 1) * (2 * m + 1) * N := by
    have : (m + 1) * (W * (2 * m + 3)) = (m + 1) * (2 * m * (m + 1) * (2 * m + 1) * N) := by
      linear_combination ((m + 1) * (2 * m + 1)) * iv - (2 * m + 1) * hB - ii
    exact mul_left_cancel₀ h2.ne' this
  have vi : W * m * (2 * m + 3) = 2 * m * (m + 1) * (2 * m + 1) * N := by
    linear_combination ((m + 1) * (2 * m + 1)) * iii + ii
  have z : m * (m - 1) * (2 * (m + 1) * (2 * m + 1) * N) = 0 := by linear_combination vi - m * v
  have nz : 2 * (m + 1) * (2 * m + 1) * N ≠ 0 := by positivity
  rcases mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_right nz) with e | e
  · refine Or.inr ⟨e, ?_⟩
    subst e
    linarith
  · exact Or.inl (by linarith)
section calc2
variable (h : T.HasHighestWeight₂ v m) (m0 : 0 ≤ m) (v0 : v ≠ 0) (u0 : low T v m = 0)
include h m0 v0 u0
theorem stop : m = 1 ∨ (m = 0 ∧ T.cp v = 0) := by
  have n1 : ⟪T.jm (T.cp v), T.jm (T.cp v)⟫_ℂ = (((2 * m + 2 : ℝ)) : ℂ) * ⟪T.cp v, T.cp v⟫_ℂ := by
    rw [inner_jm_left, m1_up h, inner_smul_right]
  have n2 : ⟪T.jm (T.jm (T.cp v)), T.jm (T.jm (T.cp v))⟫_ℂ =
      (((4 * m + 2 : ℝ)) : ℂ) * ⟪T.jm (T.cp v), T.jm (T.cp v)⟫_ℂ := by
    rw [inner_jm_left, m2_up h, inner_smul_right]
  have eb := e1 h
  have fb : T.jm (T.cp v) = -((((2 * m + 2 : ℝ)) : ℂ) • T.c0 v) := eq_neg_of_add_eq_zero_right eb
  have fc : T.cm v = -(((((m + 1) * (4 * m + 2) : ℝ) : ℂ)⁻¹) • T.jm (T.jm (T.cp v))) := eq_neg_of_add_eq_zero_left u0
  have i : (2 * m + 2) ^ 2 * ‖T.c0 v‖ ^ 2 = (2 * m + 2) * ‖T.cp v‖ ^ 2 := by
    have : ⟪T.jm (T.cp v), T.jm (T.cp v)⟫_ℂ = (((2 * m + 2 : ℝ)) : ℂ) ^ 2 * ⟪T.c0 v, T.c0 v⟫_ℂ := by
      rw [fb, inner_neg_neg, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring
    rw [this, ns, ns] at n1
    exact_mod_cast n1
  have ii : ‖T.cm v‖ ^ 2 * ((m + 1) * (2 * m + 1)) = ‖T.cp v‖ ^ 2 := by
    have e : ‖T.cm v‖ ^ 2 = ((m + 1) * (4 * m + 2))⁻¹ ^ 2 * ‖T.jm (T.jm (T.cp v))‖ ^ 2 := by
      rw [fc, norm_neg, norm_smul, mul_pow]
      congr 2
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [ns, ns] at n1 n2
    have n1' : ‖T.jm (T.cp v)‖ ^ 2 = (2 * m + 2) * ‖T.cp v‖ ^ 2 := by exact_mod_cast n1
    have n2' : ‖T.jm (T.jm (T.cp v))‖ ^ 2 = (4 * m + 2) * ‖T.jm (T.cp v)‖ ^ 2 := by exact_mod_cast n2
    rw [e, n2', n1']
    field_simp
    ring
  have iii : ‖T.cp v‖ ^ 2 - ‖T.cm v‖ ^ 2 = 2 * m * ‖v‖ ^ 2 := by
    have e : ⟪T.cp v, T.cp v⟫_ℂ - ⟪T.cm v, T.cm v⟫_ℂ = 2 * m * ⟪v, v⟫_ℂ := by
      rw [inner_cp_left, ad_cm, neg_sub_neg, ← inner_sub_right, ← Module.End.mul_apply, ← Module.End.mul_apply,
        ← LinearMap.sub_apply, T.lie_cp_cm, LinearMap.add_apply, h.wt, inner_add_right, inner_smul_right]
      ring
    rw [ns, ns, ns] at e
    exact_mod_cast e
  have iv : 2 * ‖T.c0 v‖ ^ 2 + ‖T.cm v‖ ^ 2 + ‖T.cp v‖ ^ 2 = 2 * m * (m + 1) * ‖v‖ ^ 2 := by
    have e := congrArg (fun x => ⟪v, x⟫_ℂ) (LinearMap.congr_fun T.casimir_c_add_casimir_j_eq_zero v)
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, inner_zero_right, inner_add_right,
      h.up, map_zero, h.wt, map_smul, inner_smul_right] at e
    have a1 : ⟪v, T.c0 (T.c0 v)⟫_ℂ = -⟪T.c0 v, T.c0 v⟫_ℂ := by rw [ad_c0, neg_neg]
    have a2 : ⟪v, T.cp (T.cm v)⟫_ℂ = -⟪T.cm v, T.cm v⟫_ℂ := by rw [ad_cm, neg_neg]
    have a3 : ⟪v, T.cm (T.cp v)⟫_ℂ = -⟪T.cp v, T.cp v⟫_ℂ := by rw [inner_cp_left, neg_neg]
    have a4 : ⟪v, T.jp (T.jm v)⟫_ℂ = ⟪T.jm v, T.jm v⟫_ℂ := by rw [inner_jm_left]
    rw [a1, a2, a3, a4, ns, ns, ns, ns, ns] at e
    have b := h.nm
    have e' : -(‖T.c0 v‖ ^ 2) + -(‖T.c0 v‖ ^ 2) + -(‖T.cm v‖ ^ 2) + -(‖T.cp v‖ ^ 2) +
      (m * (m * (‖v‖ ^ 2)) + m * (m * (‖v‖ ^ 2)) + (‖T.jm v‖ ^ 2) + 0) = 0 := by exact_mod_cast e
    linear_combination -e' + b
  have t := fin_alg m0 (by positivity : 0 < ‖v‖ ^ 2) i ii iii iv
  rcases t with t | ⟨t1, t2⟩
  · exact Or.inl t
  · exact Or.inr ⟨t1, by simpa using t2⟩
end calc2
structure Sl2Killed (T : Tw V) (x : V) : Prop where
  j0 : T.j0 x = 0
  jp : T.jp x = 0
  jm : T.jm x = 0
  c0 : T.c0 x = 0
  cp : T.cp x = 0
  cm : T.cm x = 0
theorem descent (P : Submodule ℂ V) (s1 : ∀ x ∈ P, T.jm x ∈ P) (s2 : ∀ x ∈ P, T.cp x ∈ P) (s3 : ∀ x ∈ P, T.cm x ∈ P) (n : ℕ) :
    ∀ (v : V) (m : ℝ), v ∈ P → v ≠ 0 → T.HasHighestWeight₂ v m → m < n → ∃ v' ∈ P, v' ≠ 0 ∧ (T.HasHighestWeight₂ v' 1 ∨ T.Sl2Killed v') := by
  induction n with
  | zero =>
    intro v m _ v0 h hm
    have := h.nonneg v0
    norm_num at hm
    linarith
  | succ n ih =>
    intro v m vP v0 h hm
    have m0 := h.nonneg v0
    by_cases u0 : low T v m = 0
    · rcases stop h m0 v0 u0 with e | ⟨e, a0⟩
      · exact ⟨v, vP, v0, Or.inl (e ▸ h)⟩
      · subst e
        have hj : T.jm v = 0 := by
          have := h.nm
          simpa using this
        have hc : T.cm v = 0 := by simpa [low, a0] using u0
        have hb : T.c0 v = 0 := by
          have := e1 h
          rw [a0, map_zero, add_zero] at this
          simpa using this
        exact ⟨v, vP, v0, Or.inr ⟨by simpa using h.wt, h.up, hj, hb, a0, hc⟩⟩
    · refine ih _ (m - 1) ?_ u0 (hasHighestWeight_low h m0) ?_
      · exact P.add_mem (s3 _ vP) (P.smul_mem _ (s1 _ (s1 _ (s2 _ vP))))
      · push_cast at hm; linarith
theorem exists_hasHighestWeight_mem (F : Submodule ℂ V) [FiniteDimensional ℂ F] (x0 : ∃ x ∈ F, x ≠ 0) (s0 : ∀ y ∈ F, T.j0 y ∈ F)
    (s1 : ∀ y ∈ F, T.jp y ∈ F) : ∃ y ∈ F, ∃ m : ℝ, y ≠ 0 ∧ T.HasHighestWeight₂ y m := by
  obtain ⟨x, xF, x0⟩ := x0
  have : Nontrivial F := ⟨⟨x, xF⟩, 0, fun e => x0 (congrArg Subtype.val e)⟩
  let A : Module.End ℂ F := (T.j0).restrict s0
  have hfin : {μ | A.HasEigenvalue μ}.Finite := Module.End.finite_hasEigenvalue A
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A
  obtain ⟨μ, hμ, mx⟩ := Set.exists_max_image _ (fun μ : ℂ => μ.re) hfin ⟨μ, hμ⟩
  obtain ⟨y, hy⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  have e : T.j0 y.1 = μ • y.1 := congrArg Subtype.val hy.apply_eq_smul
  have y0 : y.1 ≠ 0 := fun h => hy.2 (Subtype.ext h)
  have up : T.jp y.1 = 0 := by
    by_contra h
    have e2 : T.j0 (T.jp y.1) = (μ + 1) • T.jp y.1 := by
      rw [v1 T.commutator_j0_jp, e, map_smul]; module
    have : A.HasEigenvalue (μ + 1) := Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨_, s1 _ y.2⟩)
      ⟨Module.End.mem_eigenspace_iff.2 (Subtype.ext e2), fun h' => h (congrArg Subtype.val h')⟩
    have := mx _ this
    simp at this
    linarith
  have im : μ = (μ.re : ℂ) := by
    have a := T.ad_j0 y.1 y.1
    rw [e, inner_smul_left, inner_smul_right, ns] at a
    have n0 : ((‖y.1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : ‖y.1‖ ^ 2 ≠ 0)
    have := mul_right_cancel₀ n0 a
    exact (Complex.conj_eq_iff_real.1 this).choose_spec ▸ by simp
  exact ⟨y.1, y.2, μ.re, y0, up, by rw [← im]; exact e⟩
theorem one_or_killed (P : Submodule ℂ V) (s1 : ∀ x ∈ P, T.jm x ∈ P) (s2 : ∀ x ∈ P, T.cp x ∈ P) (s3 : ∀ x ∈ P, T.cm x ∈ P)
    (fin : ∀ x ∈ P, ∃ F : Submodule ℂ V, FiniteDimensional ℂ F ∧ x ∈ F ∧ F ≤ P ∧ (∀ y ∈ F, T.j0 y ∈ F) ∧ ∀ y ∈ F, T.jp y ∈ F)
    {x : V} (xP : x ∈ P) (x0 : x ≠ 0) : ∃ v ∈ P, v ≠ 0 ∧ (T.HasHighestWeight₂ v 1 ∨ T.Sl2Killed v) := by
  obtain ⟨F, fd, xF, FP, f0, f1⟩ := fin x xP
  obtain ⟨y, yF, m, y0, h⟩ := exists_hasHighestWeight_mem F ⟨x, xF, x0⟩ f0 f1
  obtain ⟨n, hn⟩ := exists_nat_gt m
  exact descent P s1 s2 s3 n y m (FP yF) y0 h hn
end Tw
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
abbrev M2 := Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ
namespace Tw
variable (T : Tw V)
def tt (Z : M2) : ℂ := Z 0 0 - Z 1 1
def CompactPartAction (Z : M2) : Module.End ℂ V := tt Z • T.j0 + Z 0 1 • T.jp + Z 1 0 • T.jm
def NoncompactPartAction (Z : M2) : Module.End ℂ V := tt Z • T.c0 + Z 0 1 • T.cp + Z 1 0 • T.cm
def LoweringPolynomialOperator (Z : M2) : Module.End ℂ V := Z 0 1 • 1 - (tt Z / 2) • T.jm - (Z 1 0 / 2) • (T.jm * T.jm)
theorem s2 (g : Fin (1 + 1) → ℂ) : ∑ j, g j = g 0 + g 1 := Fin.sum_univ_two g
theorem lie_jm_c0 : T.jm * T.c0 - T.c0 * T.jm = T.cm := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring))
    -T.cm0 - T.c0m - T.a0m + T.b0m
theorem commute_jm_cm : T.jm * T.cm = T.cm * T.jm := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring)) -T.cmm - T.cmm
theorem lie_cp_jm : T.cp * T.jm - T.jm * T.cp = T.c0 + T.c0 := by
  linear_combination (norm := (simp only [Tw.j0, Tw.jp, Tw.jm, Tw.c0, Tw.cp, Tw.cm]; noncomm_ring))
    T.raisingLoweringCommutator + T.cpm + T.cmp - T.bracket_bp_bm
structure Gd (T : Tw V) (f : V) : Prop where
  hw : T.HasHighestWeight₂ f 1
  lw : low T f 1 = 0
variable {T} {f : V} (h : T.Gd f)
include h
theorem e_up : T.jp f = 0 := h.hw.up
theorem e_wt : T.j0 f = f := by have := h.hw.wt; simpa using this
theorem e_cm : T.cm f = -(1 / 12 : ℂ) • T.jm (T.jm (T.cp f)) := by
  have := h.lw
  rw [low] at this
  rw [eq_neg_of_add_eq_zero_left this, neg_smul]
  norm_num
theorem e_c0 : T.c0 f = -(1 / 4 : ℂ) • T.jm (T.cp f) := by
  have := e1 h.hw
  have e := eq_neg_of_add_eq_zero_right this
  rw [e]; push_cast; module
theorem e_t1 : T.cp (T.jm f) = (1 / 2 : ℂ) • T.jm (T.cp f) := by
  rw [v1 T.lie_cp_jm, LinearMap.add_apply, e_c0 h]; module
theorem e_t2 : T.c0 (T.jm f) = -(1 / 6 : ℂ) • T.jm (T.jm (T.cp f)) := by
  have := v1 T.lie_jm_c0 f
  have e : T.c0 (T.jm f) = T.jm (T.c0 f) - T.cm f := by rw [this]; abel
  rw [e, e_c0 h, e_cm h, map_smul]; module
theorem e_t3 : T.cm (T.jm f) = -(1 / 12 : ℂ) • T.jm (T.jm (T.jm (T.cp f))) := by
  rw [← v2 T.commute_jm_cm, e_cm h, map_smul]
theorem e_t4 : T.cp (T.jm (T.jm f)) = (1 / 6 : ℂ) • T.jm (T.jm (T.cp f)) := by
  rw [v1 T.lie_cp_jm, e_t1 h, map_smul, LinearMap.add_apply, e_t2 h]; module
theorem e_t5 : T.c0 (T.jm (T.jm f)) = -(1 / 12 : ℂ) • T.jm (T.jm (T.jm (T.cp f))) := by
  have := v1 T.lie_jm_c0 (T.jm f)
  have e : T.c0 (T.jm (T.jm f)) = T.jm (T.c0 (T.jm f)) - T.cm (T.jm f) := by rw [this]; abel
  rw [e, e_t2 h, e_t3 h, map_smul]; module
theorem e_t6 : T.cm (T.jm (T.jm f)) = -(1 / 12 : ℂ) • T.jm (T.jm (T.jm (T.jm (T.cp f)))) := by
  rw [← v2 T.commute_jm_cm, e_t3 h, map_smul]
theorem e_m1 : T.jp (T.jm f) = f + f := by
  rw [v1 T.lie_jp_jm, e_up h, map_zero, zero_add, LinearMap.add_apply, e_wt h]
theorem e_w1 : T.j0 (T.jm f) = 0 := by
  rw [v1 T.commutator_j0_jm, e_wt h, LinearMap.neg_apply, add_neg_cancel]
theorem e_m2 : T.jp (T.jm (T.jm f)) = T.jm f + T.jm f := by
  rw [v1 T.lie_jp_jm, e_m1 h, map_add, LinearMap.add_apply, e_w1 h]; abel
theorem e_w2 : T.j0 (T.jm (T.jm f)) = -T.jm (T.jm f) := by
  rw [v1 T.commutator_j0_jm, e_w1 h, map_zero, zero_add, LinearMap.neg_apply]
theorem e_m3 : T.jm (T.jm (T.jm f)) = 0 := by
  have z : T.jp (T.jm (T.jm (T.jm f))) = 0 := by
    rw [v1 T.lie_jp_jm, e_m2 h, map_add, LinearMap.add_apply, e_w2 h]; abel
  have : ⟪T.jm (T.jm (T.jm f)), T.jm (T.jm (T.jm f))⟫_ℂ = 0 := by rw [inner_jm_left, z, inner_zero_right]
  exact inner_self_eq_zero.1 this
theorem compactPartAction_Ph (X Z : M2) : T.CompactPartAction X (T.LoweringPolynomialOperator Z f) = T.LoweringPolynomialOperator (X * Z - Z * X) f := by
  have e : ∀ Z : M2, T.LoweringPolynomialOperator Z f = Z 0 1 • f - (tt Z / 2) • T.jm f - (Z 1 0 / 2) • T.jm (T.jm f) := fun Z => by
    simp [LoweringPolynomialOperator]
  simp only [e, CompactPartAction, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_smul, e_up h, e_wt h, e_m1 h, e_w1 h, e_m2 h,
    e_w2 h, e_m3 h, tt, Matrix.sub_apply, Matrix.mul_apply, s2]
  module
theorem noncompactPartAction_Ph (Z Z' : M2) : T.NoncompactPartAction Z (T.LoweringPolynomialOperator Z' f) = (Z 0 1 * Z' 0 1) • T.cp f - ((tt Z * Z' 0 1 + Z 0 1 * tt Z') / 4) • T.jm (T.cp f) +
    ((tt Z * tt Z' - Z 0 1 * Z' 1 0 - Z 1 0 * Z' 0 1) / 12) • T.jm (T.jm (T.cp f)) +
    ((tt Z * Z' 1 0 + Z 1 0 * tt Z') / 24) • T.jm (T.jm (T.jm (T.cp f))) +
    ((Z 1 0 * Z' 1 0) / 24) • T.jm (T.jm (T.jm (T.jm (T.cp f)))) := by
  have e : T.LoweringPolynomialOperator Z' f = Z' 0 1 • f - (tt Z' / 2) • T.jm f - (Z' 1 0 / 2) • T.jm (T.jm f) := by
    simp [LoweringPolynomialOperator]
  rw [e]
  simp only [NoncompactPartAction, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_smul, e_cm h, e_c0 h, e_t1 h, e_t2 h, e_t3 h,
    e_t4 h, e_t5 h, e_t6 h]
  module
theorem P_sym (Z Z' : M2) : T.NoncompactPartAction Z (T.LoweringPolynomialOperator Z' f) = T.NoncompactPartAction Z' (T.LoweringPolynomialOperator Z f) := by
  rw [noncompactPartAction_Ph h, noncompactPartAction_Ph h]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · rw [mul_comm]
        · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  · congr 1; ring
theorem jm_apply_ne_zero (f0 : f ≠ 0) : T.jm f ≠ 0 := fun e => by
  have := h.hw.nm
  rw [e] at this
  simp at this
  exact f0 this
end Tw
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
