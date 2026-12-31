import Gln.GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Restrictions

noncomputable section
namespace FormsAsCovers.Boundary
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
variable {P : Type} {T : Sheaves P} {τ u v : P → ℝ} {l m : Multiset (P → ℝ)} {M : T.Ob} {Q : T.Ob → Prop} {x y : T.Ring} {a b : ℝ} {R : ℕ}

theorem eff_nsmul (e : T.Eff u) (k : ℕ) : T.Eff (k • u) := ⟨nsmul_mem e.1 k, nsmul_nonneg e.2 k⟩

theorem mass_third (e : T.Eff u) (M) : T.mass (T.cone u M) ≤ T.mass M + T.mass (T.twist (-u) M) :=
  have ⟨_, x, m, _⟩ := T.rotate (T.ext_cone e M); m ▸ T.mass_ext x

theorem liesOn_zero : T.LiesOn 0 M ↔ T.mass M = 0 := ⟨(·.mass_eq le_rfl), (thick_liesOn 0).zero⟩

variable (T Q) in
def Gains (x : T.Ring) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ c ≥ 0, ∀ χ : T.Ob → ℝ, (∀ M, Q M → |χ M| ≤ c * T.mass M) → ∀ M, Q M → |T.act x χ M| ≤ a * c * T.mass M

theorem Gains.mono (h : Gains T Q x a) (le : a ≤ b) : Gains T Q x b :=
  ⟨h.1.trans le, fun c p χ k M q => (h.2 c p χ k M q).trans (by have := T.mass_nonneg M; gcongr)⟩

theorem Gains.add (h : Gains T Q x a) (k : Gains T Q y b) : Gains T Q (x + y) (a + b) := ⟨add_nonneg h.1 k.1, fun c p χ l M q => by
  grw [map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, h.2 c p χ l M q, k.2 c p χ l M q, add_mul, add_mul]⟩

theorem Gains.mul (h : Gains T Q x a) (k : Gains T Q y b) : Gains T Q (x * y) (a * b) := ⟨mul_nonneg h.1 k.1, fun c p χ l => by
  rw [map_mul, mul_assoc]; exact h.2 _ (mul_nonneg k.1 p) _ (k.2 c p χ l)⟩

theorem gains_const (r : ℝ) : Gains T Q (algebraMap ℝ _ r) |r| := ⟨abs_nonneg r, fun c _ χ l M q => by
  grw [AlgHom.commutes, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, abs_mul, l M q, mul_assoc]⟩

theorem gains_prod {f : (P → ℝ) → T.Ring} (h : ∀ u ∈ l, Gains T Q (f u) a) : Gains T Q (l.map f).prod (a ^ l.card) := by
  induction l using Multiset.induction with
  | empty => simpa only [map_one, abs_one] using! gains_const (T := T) (Q := Q) 1
  | cons u l ih => rw [Multiset.forall_mem_cons] at h; simpa [pow_succ'] using h.1.mul (ih h.2)

variable (P) in
theorem exists_gains (L : Polynomial ℝ) (a : ℝ) : ∃ b, ∀ {T : Sheaves P} {Q x}, Gains T Q x a → Gains T Q (Polynomial.aeval x L) b := by
  induction L using Polynomial.induction_on with
  | C r => exact ⟨|r|, fun _ => by rw [Polynomial.aeval_C]; exact gains_const r⟩
  | add _ _ h k => exact ⟨_, fun g => by rw [map_add]; exact (h.choose_spec g).add (k.choose_spec g)⟩
  | monomial _ _ h => exact ⟨_, fun g => by rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]; exact (h.choose_spec g).mul g⟩

namespace Cones
variable (Y : Cones T τ)

def Has (M : T.Ob) : Prop := ∃ (l : _) (R : ℕ), Y.Dies (R • τ) l ∧ ∃ u ∈ T.Div, T.twist u (Y.obj l) = M

def TwistMassLeCost (a : ℝ) (u : P → ℝ) : Prop := u ∈ T.Div ∧ ∀ M, Y.Has M → T.mass (T.twist (-u) M) ≤ a * T.mass M

theorem has_obj (h : Y.Dies (R • τ) l) : Y.Has (Y.obj l) := ⟨l, R, h, 0, zero_mem _, T.twist_zero _⟩

variable {Y} in
theorem TwistMassLeCost.gains (h : Y.TwistMassLeCost a u) (p : 0 ≤ a) : Gains T Y.Has (T.shift (-u)) a := ⟨p, fun c q χ b M m => by
  have ⟨l, R, k, v, d, e⟩ := m
  grw [act_shift (neg_mem h.1), b _ ⟨l, R, k, _, add_mem (neg_mem h.1) d, e ▸ T.twist_add (neg_mem h.1) d _⟩, h.2 M m, mul_left_comm, mul_assoc]⟩

theorem mass_zero (h : Y.Dies 0 l) : T.mass (Y.obj l) = 0 := by
  have e := (Y.eff h).1
  rw [← zero_nsmul τ] at h e
  exact (T.mass_nonneg _).antisymm' ((Y.mass h).trans_eq (T.kills_zero.1 (by rw [Y.cone h e]; simpa using T.kills_cone e (Y.obj l))))

variable (e : T.Eff τ)
include e

theorem vanishes_two_mul_smul_of_forall_eff (k : ℕ) (h : ∀ u ∈ l, T.Eff u) : Y.Dies ((2 * k) • τ) (k • τ ::ₘ l) := mul_smul 2 k τ ▸ Y.self (eff_nsmul e k) h

theorem mass_obj_le_pow (p : 0 ≤ a) (d : Y.TwistMassLeCost a τ) (b : T.mass (Y.obj {τ}) ≤ 1) (k : ℕ) (h : ∀ u ∈ l, T.Eff u ∧ Y.TwistMassLeCost a u) :
    T.mass (Y.obj ((k + 1) • τ ::ₘ l)) ≤ (a + 1) ^ (k + l.card) := by
  induction l using Multiset.induction with
  | cons u l ih =>
    rw [Multiset.forall_mem_cons] at h
    have x := Y.vanishes_two_mul_smul_of_forall_eff e (k + 1) (h.2 · · |>.1)
    grw [Multiset.cons_swap, Y.cone x h.1.1, mass_third h.1.1, h.1.2.2 _ (Y.has_obj x), ih h.2, Multiset.card_cons]
    apply le_of_eq; ring
  | empty => ?_
  induction k with
  | zero => simpa
  | succ k ih =>
    have y := Y.vanishes_two_mul_smul_of_forall_eff (l := 0) e (k + 1) (by simp)
    have x := T.mass_ext (Y.add y (Y.vanishes_two_mul_smul_of_forall_eff (l := 0) e 1 (by simp)))
    rw [one_smul, ← succ_nsmul] at x
    grw [x, d.2 _ (Y.has_obj y), ih, Multiset.cons_zero, b]
    simp only [Multiset.card_zero, add_zero, pow_succ]
    linarith [one_le_pow₀ (n := k) (le_add_of_nonneg_left (a := 1) p)]

end Cones

variable (P) in
theorem exists_deg_le (C k R : ℕ) {a : ℝ} (p : 0 ≤ a) : ∃ B, ∀ {T : Sheaves P} {τ} (Y : Cones T τ) {χ l m}, T.C = C → T.Eff τ →
    T.IsTest (fun _ => True) 1 χ → T.mass (Y.obj {τ}) ≤ 1 → Y.Dies ((R + 1) • τ) l → (l + m).card ≤ k → (∀ u ∈ τ ::ₘ (l + m), Y.TwistMassLeCost a u) →
    |Y.deg χ (m.map .X).prod l| ≤ B := by
  obtain ⟨b, todd⟩ := exists_gains P ((exists_logPoly (2 * C)).choose.comp (1 - .X)) a
  obtain ⟨c, log⟩ := exists_gains P ((1 - .X) * (exists_logPoly (2 * C)).choose.comp (1 - .X)) a
  refine ⟨max 1 (max b c) ^ k * (a + 1) ^ (R + k), ?_⟩
  rintro T τ Y χ l m rfl e t one dies card cost
  rw [Multiset.card_add] at card
  have := ((gains_prod (Q := Y.Has) (l := m) (f := T.log) (a := max 1 (max b c)) fun u x => by
      simpa [Polynomial.aeval_comp] using! (log ((cost u (by simp [x])).gains p)).mono (b := max 1 (max b c)) (by simp)).mul
    (gains_prod (l := l) (f := T.todd) (a := max 1 (max b c)) fun u x => by
      simpa [Polynomial.aeval_comp] using! (todd ((cost u (by simp [x])).gains p)).mono (b := max 1 (max b c)) (by simp))).2
    1 zero_le_one χ (fun _ _ => t.le trivial) _ (Y.has_obj dies)
  simp only [Cones.deg, map_multiset_prod, Multiset.map_map, Function.comp_def, MvPolynomial.aeval_X]
  grw [this, Y.mass dies, Y.mass_obj_le_pow e p (cost τ (by simp)) one R fun u x => ⟨(Y.eff dies).2 u x, cost u (by simp [x])⟩, mul_one, ← pow_add]
  gcongr <;> first | omega | simp [p]

end FormsAsCovers.Boundary
