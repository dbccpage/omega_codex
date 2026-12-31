import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ContourShift.BoxContours
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ContourShift.PolynomialBounds
noncomputable section
namespace ArtinSoluble.X.Fr.CommonShift
open Complex ArtinGalois.AW
variable {B : Base} {W : TowerWithFamilies B} {c c' : Consts} {m : ℕ}

variable (W c) in
def wt (i : W.Fam) (π : Fin m → B.Form) (u : Finset (Fin m)) (s : Fin m → ℂ) : ℂ :=
  (∏ a, ∏ b, if a < b then W.pf 0 (π a, s a) (π b, s b) else 1) * ((∏ a, W.ω i (π a) (s a)) * ∏ a ∈ u, W.χ c i (s a))

variable (W c) in
def Test (i : W.Fam) (Φ : List (TowerWithFamilies.Ptc B) → ℂ) (r : ℝ) : Prop := ∀ m (π : Fin m → B.Form), ∑ a, B.rank (π a) ≤ c.R → ∀ s : Fin m → ℂ,
  (∀ a, 0 < (s a).re ∧ (s a).re ≤ c.y) → DifferentiableAt ℂ (fun s : Fin m → ℂ => Φ (.ofFn fun a => (π a, s a))) s ∧ ‖Φ (.ofFn fun a => (π a, s a))‖ ≤ r

variable (A : W.A4 c') (le : c.R ≤ c'.R) (D : IsHolomorphicPolyBounded W c) (ω : ∀ m a, Good fun (q : Q W c m) s => W.ω q.i (q.π a) (s a)) (C1 : 1 ≤ c.C₁)
include A le D ω

theorem good_wt (u) : Good fun q : Q W c m => wt W c q.i q.π u :=
  (Good.prod (fun a => .prod (fun b => (polyBounded_pairFactor A le D a b).ite (.const 1) fun _ => a < b) _) _).mul ((Good.prod (ω m) _).mul (.prod good_chi u))

include C1

theorem edge_le (m) : ∃ n : ℕ, ∀ (q : Q W c m) a, |q.t a| = |3 * W.H c q.i| → ‖wt W c q.i q.π .univ q.s‖ ≤ W.T q.i ^ n * Real.exp (-W.T q.i) := by
  choose n h using fun a : Fin m => (good_wt A le D ω (.erase .univ a)).2.norm.mul ((Poly.const (‖(Real.sqrt Real.pi : ℂ)⁻¹‖ * Real.exp 1 * 4)).mul poly_H)
  refine (Finite.exists_le n).imp fun N l q a e => ?_
  have H : W.T q.i ≤ W.H c q.i := Real.self_le_rpow_of_one_le (Sized.one q) C1
  rw [show wt W c q.i q.π .univ q.s = wt W c q.i q.π (.erase .univ a) q.s * W.χ c q.i (q.s a) by
    simp only [wt, mul_assoc, Finset.prod_erase_mul _ (fun a => W.χ c q.i (q.s a)) (Finset.mem_univ a)]]
  refine (norm_mul_le_of_le le_rfl (chi_le q a (d := W.T q.i) fun t k => ?_)).trans ?_
  · have : W.T q.i ≤ |q.t a - t| := by linarith [abs_sub_abs_le_abs_sub (q.t a) t, le_of_abs_le e.ge]
    nlinarith only [this, sq_abs (q.t a - t), q.two]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_of_abs_le (h a q)).trans (pow_le_pow_right₀ (Sized.one q) (l a))) (Real.exp_nonneg _)

variable (W c m) in
def term (i : W.Fam) (σ : ℝ) (Φ : List (TowerWithFamilies.Ptc B) → ℂ) : ℂ := ∑ᶠ π ∈ {π : Fin m → B.Form | (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R},
  ∫ t in box m (3 * W.H c i), wt W c i π .univ (ln σ t) * Φ (.ofFn fun a => (π a, ln σ t a))

theorem term_le (E : ℝ) (m) : ∃ K, ∀ i, 2 ≤ W.T i → ∀ Φ r, 0 ≤ r → Test W c i Φ (W.T i ^ E * r) → ∀ σ, W.ι i ≤ σ → σ ≤ c.y →
    ‖term W c m i σ Φ - term W c m i c.y Φ‖ ≤ K * r := by
  obtain ⟨n, ed⟩ := edge_le A le D ω C1 m
  obtain ⟨K, ct⟩ := A.count
  let _ : Sized {i // 2 ≤ W.T i} := ⟨(W.T ·), (·.2)⟩
  have H1 (i : {i // 2 ≤ W.T i}) : 1 ≤ W.H c i := Real.one_le_rpow (Sized.one i) (zero_le_one.trans C1)
  have P := (Poly.size (α := {i // 2 ≤ W.T i})).rpow Sized.one
  obtain ⟨k, hk⟩ : Poly fun i : {i // 2 ≤ W.T i} => (K * W.H c i ^ c'.C) ^ m * (2 * (2 * (3 * W.H c i) + 1)) ^ m * W.T i ^ n * W.T i ^ E :=
    (((((Poly.const K).mul ((P _).rpow H1 _)).pow m).mul (((Poly.const 2).mul (((Poly.const 2).mul ((Poly.const 3).mul (P _))).add (.const 1))).pow m)).mul
      (Poly.size.pow n)).mul (P E)
  refine ⟨k.factorial * 2, fun i two Φ r r0 h σ lo hi => ?_⟩
  have H1 : 1 ≤ W.H c i := H1 ⟨i, two⟩
  obtain ⟨fin, ct⟩ := ct _ H1
  have sub : {π : Fin m → B.Form | (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R} ⊆ Fintype.piFinset fun _ : Fin m => fin.toFinset :=
    fun π h => Fintype.mem_piFinset.2 fun a => fin.mem_toFinset.2 ((h.1 a).imp_left (·.trans le))
  have f := (Finset.finite_toSet _).subset sub
  have cd : f.toFinset.card ≤ (K * W.H c i ^ c'.C) ^ m := (Nat.cast_le.2 (Finset.card_le_card (f.toFinset_subset.2 sub))).trans (by
    rw [Fintype.card_piFinset_const, Nat.cast_pow, ← Set.ncard_eq_toFinset_card _ fin]; gcongr)
  simp only [term, finsum_mem_eq_finite_toFinset_sum _ f, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => 2 * (W.T i ^ n * Real.exp (-W.T i) * (W.T i ^ E * r) * |c.y - σ|) * (2 * (2 * (3 * W.H c i) + 1)) ^ m)
    fun π k => ?_).trans ?_
  · obtain ⟨pool, rk⟩ := f.mem_toFinset.1 k
    let q (x) (hx : x ∈ Set.Icc σ c.y) (t) (ht : t ∈ box m (3 * W.H c i)) : Q W c m := ⟨i, two, π, pool, x, lo.trans hx.1, hx.2, t, mem_box.1 ht⟩
    have h (q : Q W c m) := h m π rk q.s (by simp [q.pos, q.hi])
    exact box_le (F := fun s => wt W c i π .univ s * Φ (.ofFn fun a => (π a, s a))) hi (by positivity)
      (fun x a t b => ((good_wt A le D ω _).1 (q x a t b)).mul (h _).1) (fun x a t b j e => norm_mul_le_of_le (ed (q x a t b) j e) (h (q x a t b)).2) (by positivity)
  have a : |c.y - σ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [ι_pos two, (y_le c).2]⟩
  have b := (le_of_abs_le (hk ⟨i, two⟩)).trans ((div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp _ (zero_le_two.trans two) k))
  rw [← mul_inv_le_iff₀ (Real.exp_pos _), ← Real.exp_neg] at b
  grw [Finset.sum_const, nsmul_eq_mul, a, cd, ← b]
  apply le_of_eq; dsimp only; ring

theorem nu_le (E : ℝ) : ∃ K, ∀ i, 2 ≤ W.T i → ∀ Φ r, 0 ≤ r → Test W c i Φ (W.T i ^ E * r) → ∀ σ, W.ι i ≤ σ → σ ≤ c.y →
    ‖W.nu c i σ Φ - W.nu c i c.y Φ‖ ≤ K * r := by
  choose K h using term_le A le D ω C1 E
  refine ⟨∑ m ∈ .range (c.R + 1), ‖((m.factorial : ℂ) * (2 * Real.pi) ^ m)⁻¹‖ * K m, fun i two Φ r r0 t σ lo hi => ?_⟩
  rw [TowerWithFamilies.nu, TowerWithFamilies.nu, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m _ => ?_
  rw [← mul_sub, mul_assoc _ _ r]
  simp only [Finset.prod_mul_distrib, neg_mul]
  exact norm_mul_le_of_le le_rfl (h m i two Φ r r0 t σ lo hi)

end ArtinSoluble.X.Fr.CommonShift
