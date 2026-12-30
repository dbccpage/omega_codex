import Gln.AutomorphicForms.GeneralLinear.SelbergClass.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.ComplexAnalysis.FiniteOrderLemmas

open Filter Complex
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergFiniteOrder
open GeneralLinearForms.SelbergMembership GeneralLinearForms.SatakeSystemBackground

def Bd (P : ℂ → Prop) (f : ℂ → ℂ) : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ s, P s → ‖f s‖ ≤ Real.exp (K * (1 + ‖s‖) ^ 2)

variable {P : ℂ → Prop}

lemma one_le_sq (s : ℂ) : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]

lemma Bd.mul {f g : ℂ → ℂ} (h : Bd P f) (h' : Bd P g) : Bd P fun s => f s * g s := by
  obtain ⟨K, h0, h⟩ := h
  obtain ⟨K', h0', h'⟩ := h'
  refine ⟨K + K', by positivity, fun s hs => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (h s hs) (h' s hs) (norm_nonneg _) (Real.exp_pos _).le

lemma bd_of (f : ℂ → ℂ) (K : ℝ) (h : ∀ s, P s → ‖f s‖ ≤ Real.exp (K * (1 + ‖s‖))) : Bd P f := by
  refine ⟨|K|, abs_nonneg _, fun s hs => (h s hs).trans (Real.exp_le_exp.2 ?_)⟩
  exact mul_le_mul (le_abs_self K) (one_le_sq s) (by positivity) (abs_nonneg _)

lemma bd_bdd (f : ℂ → ℂ) (C : ℝ) (h : ∀ s, P s → ‖f s‖ ≤ Real.exp C) : Bd P f :=
  bd_of f |C| fun s hs => (h s hs).trans (Real.exp_le_exp.2 (by nlinarith [norm_nonneg s, abs_nonneg C, le_abs_self C]))

lemma bd_const (c : ℂ) : Bd P fun _ => c := bd_bdd _ ‖c‖ fun _ _ => by linarith [Real.add_one_le_exp ‖c‖]

lemma bd_pow (m : ℕ) : Bd P fun s => (s - 1) ^ m := by
  induction m with
  | zero => simpa using bd_const 1
  | succ m ih =>
    simp only [pow_succ]
    refine ih.mul (bd_of _ 1 fun s _ => ?_)
    have := norm_sub_le s 1
    rw [norm_one] at this
    linarith [Real.add_one_le_exp (1 * (1 + ‖s‖))]

lemma bd_N (N : ℝ) (hN : 0 < N) : Bd P fun s => (N : ℂ) ^ (1 / 2 - s) := by
  refine bd_of _ |Real.log N| fun s _ => ?_
  rw [norm_cpow_eq_rpow_re_of_pos hN, Real.rpow_def_of_pos hN]
  apply Real.exp_le_exp.2
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  simp; norm_num

lemma bd_prod (μ : Multiset ℂ) (f : ℂ → ℂ → ℂ) (h : ∀ x ∈ μ, Bd P (f x)) : Bd P fun s => (μ.map fun x => f x s).prod := by
  induction μ using Multiset.induction_on with
  | empty => simpa using bd_const 1
  | cons a μ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

lemma bd_sq (f : ℂ → ℂ) (t : ℂ → ℝ) (C a : ℝ) (ha : 0 ≤ a) (h : ∀ s, P s → ‖f s‖ ≤ Real.exp (C * (1 + t s) ^ 2) ∧ 0 ≤ t s ∧ t s ≤ a + ‖s‖) : Bd P f := by
  refine ⟨|C| * (1 + a) ^ 2, by positivity, fun s hs => (h s hs).1.trans (Real.exp_le_exp.2 ?_)⟩
  obtain ⟨-, h1, h2⟩ := h s hs
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul (le_abs_self C) _ (by positivity) (abs_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [norm_nonneg s]

lemma grow (K r η : ℝ) (hK : 0 ≤ K) (hr : 0 ≤ r) (hη : 0 < η) : ∃ D : ℝ, ∀ x : ℝ, 0 ≤ x → K * (1 + x) ^ r ≤ D + x ^ (r + 1 + η) := by
  have h2 : 0 ≤ K * 2 ^ r := by positivity
  refine ⟨K * 2 ^ r + K * 2 ^ r * (K * 2 ^ r) ^ r, fun x hx => ?_⟩
  have h3 : 0 ≤ K * 2 ^ r * (K * 2 ^ r) ^ r := by positivity
  have h4 : 0 ≤ x ^ (r + 1 + η) := by positivity
  rcases le_total x 1 with h | h
  · have : K * (1 + x) ^ r ≤ K * 2 ^ r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hr) hK
    linarith
  · have e1 : K * (1 + x) ^ r ≤ K * (2 * x) ^ r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hr) hK
    rw [Real.mul_rpow (by norm_num) hx, ← mul_assoc] at e1
    have e2 := FiniteOrderEntire.aux (K * 2 ^ r) r x h2 hr (by linarith)
    have e3 : x ^ (r + 1) ≤ x ^ (r + 1 + η) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    linarith

lemma left {d m : ℕ} {F G : ℂ → ℂ} {C : ℝ} (g1 : DirichletAnalysis.GammaRealUpperBound) (g2 : DirichletAnalysis.GammaRealInverseBound) (hG : ∀ s ≠ 1, G s = (s - 1) ^ m * F s) (hE : ClearedFunctionalEquation d m G)
    (hF : ∀ s : ℂ, 5 / 2 ≤ s.re → ‖F s‖ ≤ Real.exp C) : Bd (fun s => s.re ≤ -3 / 2) G := by
  obtain ⟨N, μ, ε, hN, -, hμ, -, hE⟩ := hE
  obtain ⟨C1, g1⟩ := g1
  obtain ⟨C2, g2⟩ := g2
  have b1 : Bd (fun s => s.re ≤ -3 / 2) fun s => conj (F (1 - conj s)) := bd_bdd _ C fun s hs => by
    rw [RCLike.norm_conj]; exact hF _ (by simp; linarith)
  have b2 : Bd (fun s => s.re ≤ -3 / 2) (ig μ) := bd_prod μ (fun x s => (Gammaℝ (s + x))⁻¹) fun x _ =>
    bd_sq _ (fun s => ‖s + x‖) C2 ‖x‖ (norm_nonneg _) fun s _ => ⟨g2 _, norm_nonneg _, by linarith [norm_add_le s x]⟩
  have b3 : Bd (fun s => s.re ≤ -3 / 2) fun s => (μ.map fun x => conj (Gammaℝ (1 - conj s + x))).prod :=
    bd_prod μ (fun x s => conj (Gammaℝ (1 - conj s + x))) fun x hx =>
      bd_sq _ (fun s => (1 - conj s + x).re) C1 (1 + ‖x‖) (by positivity) fun s hs => by
        have := hμ x hx
        have h1 : 1 ≤ (1 - conj s + x).re := by simp; linarith
        refine ⟨by rw [RCLike.norm_conj]; exact g1 _ h1, by linarith, ?_⟩
        have := re_le_norm x
        have := re_le_norm (-s)
        simp at this ⊢; linarith
  obtain ⟨K, h0, hK⟩ := (((((bd_const ε).mul (bd_N N hN)).mul b1).mul (bd_pow m)).mul b2).mul b3
  refine ⟨K, h0, fun s hs => le_of_eq_of_le ?_ (hK s hs)⟩
  congr 1
  have hs' : s.re ≤ -3 / 2 := hs
  have s0 : (-s) ^ m ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 fun h => by rw [h] at hs'; norm_num at hs')
  have N0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have n0 : (N : ℂ) ^ (s / 2) ≠ 0 := by simp [N0]
  have eN : (N : ℂ) ^ ((1 - s) / 2) = (N : ℂ) ^ (s / 2) * (N : ℂ) ^ (1 / 2 - s) := by rw [← cpow_add _ _ N0]; congr 1; ring
  have eP : conj (ig μ (1 - conj s)) * (μ.map fun x => conj (Gammaℝ (1 - conj s + x))).prod = 1 := by
    rw [ig, map_multiset_prod, Multiset.map_map, ← Multiset.prod_map_mul]
    apply Multiset.prod_eq_one
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have := hμ x hx
    have : Gammaℝ (1 - conj s + x) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    simp [this]
  have e := hE s
  rw [hG (1 - conj s) (fun h => by have := congrArg re h; simp at this; linarith), eN] at e
  simp only [map_mul, map_pow, sub_sub_cancel_left, map_neg, conj_conj] at e
  apply mul_left_cancel₀ (mul_ne_zero n0 s0)
  linear_combination (μ.map fun x => conj (Gammaℝ (1 - conj s + x))).prod * e - (N : ℂ) ^ (s / 2) * G s * (-s) ^ m * eP

theorem main : DirichletAnalysis.GammaRealUpperBound → DirichletAnalysis.GammaRealInverseBound → SelbergMembership.FiniteOrderOfFiniteOrderInStrips := by
  intro g1 g2 d m F G C hfo hG hE hF
  obtain ⟨K1, k1, h1⟩ := left g1 g2 hG hE fun s hs => (hF s hs).2
  obtain ⟨K2, k2, h2⟩ := (bd_pow (P := fun s => 5 / 2 ≤ s.re) m).mul (bd_bdd F C fun s hs => (hF s hs).2)
  obtain ⟨C0, ρ, h0⟩ := hfo.2 (5 / 2)
  refine ⟨max ρ 2 + 1, hfo.1, fun η hη => ?_⟩
  obtain ⟨D, hD⟩ := grow (K1 + K2 + 1) (max ρ 2) η (by positivity) (by positivity) hη
  refine ⟨(|C0| + 1) * Real.exp D, fun s => ?_⟩
  have x1 : 1 ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  have p1 : (1 + ‖s‖) ^ ρ ≤ (1 + ‖s‖) ^ max ρ 2 := Real.rpow_le_rpow_of_exponent_le x1 (le_max_left _ _)
  have p2 : (1 + ‖s‖) ^ 2 ≤ (1 + ‖s‖) ^ max ρ 2 := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le x1 (le_max_right _ _)
  have hD := hD _ (norm_nonneg s)
  have p0 : 0 ≤ (1 + ‖s‖) ^ max ρ 2 := by positivity
  have key : ∀ y : ℝ, y ≤ (K1 + K2 + 1) * (1 + ‖s‖) ^ max ρ 2 → ‖G s‖ ≤ (|C0| + 1) * Real.exp y → ‖G s‖ ≤ (|C0| + 1) * Real.exp D * Real.exp (‖s‖ ^ (max ρ 2 + 1 + η)) := by
    intro y hy h
    rw [mul_assoc, ← Real.exp_add]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hy.trans hD)) (by positivity))
  have one : ∀ y : ℝ, Real.exp y ≤ (|C0| + 1) * Real.exp y := fun y => by nlinarith [Real.exp_pos y, abs_nonneg C0]
  by_cases a1 : s.re ≤ -3 / 2
  · exact key _ (by nlinarith) ((h1 s a1).trans (one _))
  by_cases a2 : 5 / 2 ≤ s.re
  · rw [hG s (fun h => by rw [h] at a2; norm_num at a2)] at key ⊢
    exact key _ (by nlinarith) ((h2 s a2).trans (one _))
  · refine key ((1 + ‖s‖) ^ ρ) (by nlinarith) ((h0 s (abs_le.2 ⟨by linarith, by linarith⟩)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C0]) (Real.exp_pos _).le

end GeneralLinearForms.Proofs₂.SelbergFiniteOrder
