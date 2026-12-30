import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Steps

open Filter Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂.Ord
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top GeneralLinearForms.ConverseTheoremPreliminaries

def HasOrderOneGrowthRightHalfPlane (f : ℂ → ℂ) : Prop := ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → ‖f s‖ ≤ Real.exp (K * (1 + s.re) ^ (1 + η))

theorem HasOrderOneGrowthRightHalfPlane.mul {f g : ℂ → ℂ} (h : HasOrderOneGrowthRightHalfPlane f) (h' : HasOrderOneGrowthRightHalfPlane g) : HasOrderOneGrowthRightHalfPlane fun s => f s * g s := fun η e => by
  obtain ⟨K, h0, h⟩ := h η e
  obtain ⟨K', h0', h'⟩ := h' η e
  refine ⟨K + K', by positivity, fun s hs => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (h s hs) (h' s hs) (norm_nonneg _) (Real.exp_pos _).le

theorem lin {f : ℂ → ℂ} (K : ℝ) (h : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖f s‖ ≤ Real.exp (|K| * (1 + s.re))) : HasOrderOneGrowthRightHalfPlane f := fun η e =>
  ⟨|K|, abs_nonneg _, fun s hs => (h s hs).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le (by linarith) (by linarith)) (abs_nonneg _)))⟩

theorem bdd {f : ℂ → ℂ} (C : ℝ) (h : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖f s‖ ≤ C) : HasOrderOneGrowthRightHalfPlane f :=
  lin C fun s hs => by nlinarith [h s hs, Real.add_one_le_exp (|C| * (1 + s.re)), le_abs_self C, abs_nonneg C]

theorem prod {ι : Type} (μ : Multiset ι) (f : ι → ℂ → ℂ) (h : ∀ x ∈ μ, HasOrderOneGrowthRightHalfPlane (f x)) : HasOrderOneGrowthRightHalfPlane fun s => (μ.map fun x => f x s).prod := by
  induction μ using Multiset.induction_on with
  | empty => exact bdd 1 (by simp)
  | cons a μ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem pow {N : ℝ} (h : 0 < N) : HasOrderOneGrowthRightHalfPlane fun s => (N : ℂ) ^ (s / 2) := lin (Real.log N) fun s hs => by
  rw [norm_cpow_eq_rpow_re_of_pos h, Real.rpow_def_of_pos h, Real.exp_le_exp, div_ofNat_re]
  nlinarith [le_abs_self (Real.log N), abs_nonneg (Real.log N)]

theorem gam {η : ℝ} (e : 0 < η) {w : ℂ} (h : 1 ≤ w.re) : ‖Gammaℝ w‖ ≤ Real.exp ((2 + η⁻¹) * (1 + w.re) ^ (1 + η)) := by
  have c := Nat.le_ceil w.re
  have c' := Nat.ceil_lt_add_one (show 0 ≤ w.re by linarith)
  generalize ⌈w.re⌉₊ = n at c c'
  have a := Proofs₂.DirichletAnalysis_gam1.normGamma_le (w / 2) (by rw [div_ofNat_re]; linarith) n (by rw [div_ofNat_re]; linarith)
  have p : ‖(Real.pi : ℂ) ^ (-w / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have g : Real.Gamma (1 / 2) ≤ 2 := by
    rw [Real.Gamma_one_half_eq]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have x : 1 ≤ (1 + w.re) ^ (1 + η) := Real.one_le_rpow (by linarith) (by linarith)
  have f : Real.Gamma ((n : ℝ) + 1) ≤ Real.exp (η⁻¹ * (1 + w.re) ^ (1 + η)) := by
    rw [Real.Gamma_nat_eq_factorial]
    calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ (1 + w.re) ^ n := pow_le_pow_left₀ n.cast_nonneg (by linarith) n
      _ = Real.exp (n * Real.log (1 + w.re)) := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      _ ≤ _ := by
        rw [Real.exp_le_exp, Real.rpow_add (by linarith), Real.rpow_one, mul_left_comm, ← div_eq_inv_mul]
        exact mul_le_mul (by linarith) (Real.log_le_rpow_div (by linarith) e) (Real.log_nonneg (by linarith)) (by linarith)
  rw [Gammaℝ_def, norm_mul, add_mul, Real.exp_add]
  have y := Real.one_le_exp (show 0 ≤ η⁻¹ * (1 + w.re) ^ (1 + η) by positivity)
  have z := Real.add_one_le_exp (2 * (1 + w.re) ^ (1 + η))
  refine (mul_le_of_le_one_left (norm_nonneg _) p).trans (a.trans ?_)
  nlinarith

theorem gamma {m : ℂ} (h : 0 ≤ m.re) : HasOrderOneGrowthRightHalfPlane fun s => Gammaℝ (s + m) := by
  have a : HasOrderOneGrowthRightHalfPlane fun s => Gammaℝ (s + m + 2) := fun η e => ⟨(2 + η⁻¹) * (3 + m.re) ^ (1 + η), by positivity, fun s hs => (gam e (by simp; linarith)).trans (by
    rw [Real.exp_le_exp, mul_assoc, ← Real.mul_rpow (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by simp; linarith) (by simp; nlinarith) (by linarith)) (by positivity))⟩
  have n : ∀ s : ℂ, 1 / 2 ≤ s.re → 1 / 2 ≤ ‖s + m‖ := fun s hs => le_trans (by simp at hs ⊢; linarith) (re_le_norm _)
  intro η e
  obtain ⟨K, k, b⟩ := a.mul (bdd (f := fun s => 2 * Real.pi / (s + m)) (‖(2 * Real.pi : ℂ)‖ / (1 / 2)) fun s hs => by
    rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (n s hs)) η e
  refine ⟨K, k, fun s hs => le_of_eq_of_le (congrArg _ ?_) (b s hs)⟩
  have z : s + m ≠ 0 := norm_pos_iff.1 (by linarith [n s hs])
  have := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [Gammaℝ_add_two z]
  field_simp

theorem grow (K r δ : ℝ) (hK : 0 ≤ K) (hr : 0 ≤ r) (hδ : 0 < δ) : ∃ D : ℝ, ∀ x : ℝ, 0 ≤ x → K * (2 + x) ^ r ≤ D + x ^ (r + δ) := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (((tendsto_rpow_atTop hδ).eventually_ge_atTop (K * 2 ^ r)).and (eventually_ge_atTop 2))
  have := (hX X le_rfl).2
  refine ⟨K * (2 + X) ^ r, fun x hx => ?_⟩
  rcases le_total x X with h | h
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hr) hK).trans (le_add_of_nonneg_right (by positivity))
  · refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (show 2 + x ≤ 2 * x by linarith) hr) hK).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [Real.mul_rpow (by norm_num) hx, ← mul_assoc, add_comm, Real.rpow_add (by linarith)]
    exact mul_le_mul_of_nonneg_right (hX x h).1 (by positivity)

theorem main {Λ M M' G : ℂ → ℂ} {ε : ℂ} {k : ℕ} {R : ℝ} (d : Differentiable ℂ Λ) (fe : ∀ s, Λ s = ε * conj (Λ (1 - conj s))) (m : HasOrderOneGrowthRightHalfPlane M) (m' : HasOrderOneGrowthRightHalfPlane M') (g : IsEntireFiniteOrderInStrips G)
    (far : ∀ s : ℂ, 3 ≤ s.re → ‖Λ s‖ ≤ ‖M s‖ * (1 + ‖s‖) ^ k) (mid : ∀ s : ℂ, 1 / 2 ≤ s.re → R ≤ |s.im| → ‖Λ s‖ ≤ ‖M' s‖ * ‖G s‖) :
    EntireOrd Λ 1 ∧ ∀ x : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ x → ‖Λ s‖ ≤ C * (1 + ‖s‖) ^ k := by
  have e0 := norm_nonneg ε
  have rf : ∀ s : ℂ, ∃ z : ℂ, z.re = max s.re (1 - s.re) ∧ z.im = s.im ∧ 1 + ‖z‖ ≤ 2 + ‖s‖ ∧ ‖Λ s‖ ≤ (1 + ‖ε‖) * ‖Λ z‖ := fun s => by
    rcases le_total s.re (1 - s.re) with h | h
    · refine ⟨1 - conj s, by simp [h], by simp, by have := norm_sub_le 1 (conj s); simp at this; linarith, ?_⟩
      rw [fe s, norm_mul, norm_conj]
      nlinarith [norm_nonneg (Λ (1 - conj s))]
    · exact ⟨s, (max_eq_left h).symm, rfl, by linarith, by nlinarith [norm_nonneg (Λ s)]⟩
  have out : ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℂ) x, |s.re| ≤ x → s.re ≤ -2 ∨ 3 ≤ s.re → ‖Λ s‖ ≤ (1 + ‖ε‖) * (Real.exp (K * (2 + x) ^ (1 + η)) * (2 + ‖s‖) ^ k) := fun η e => by
    obtain ⟨K, k0, b⟩ := m η e
    refine ⟨K, k0, fun s x hx hs => ?_⟩
    obtain ⟨z, z1, -, z3, z4⟩ := rf s
    have z5 : 3 ≤ z.re := by rw [z1, le_max_iff]; rcases hs with h | h; exacts [.inr (by linarith), .inl h]
    have z6 : z.re ≤ 1 + x := by rw [z1]; exact max_le (by linarith [le_abs_self s.re]) (by linarith [neg_abs_le s.re])
    refine z4.trans (mul_le_mul_of_nonneg_left ((far z z5).trans (mul_le_mul ((b z (by linarith)).trans ?_) (by gcongr) (by positivity) (by positivity))) (by positivity))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) k0)
  have n : ∀ s : ℂ, -2 ≤ s.re → 1 ≤ ‖s + 3‖ := fun s hs => le_trans (by simp; linarith) (re_le_norm _)
  obtain ⟨C, c0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -2 ≤ s.re → s.re ≤ 3 → ‖Λ s‖ ≤ C * (2 + ‖s‖) ^ k := by
    obtain ⟨K, k0, b⟩ := out 1 one_pos
    obtain ⟨K', k0', b'⟩ := m' 1 one_pos
    obtain ⟨B, ρ, hB⟩ := g.2 3
    obtain ⟨j, hj⟩ := exists_nat_ge ρ
    have ln : ∀ s : ℂ, s.re = -2 ∨ s.re = 3 → ‖Λ s / (s + 3) ^ k‖ ≤ (1 + ‖ε‖) * (Real.exp (K * (2 + 3) ^ (1 + 1 : ℝ)) * 6 ^ k) := fun s hs => by
      have := n s (by rcases hs with h | h <;> linarith)
      have t := norm_sub_le (s + 3) 3
      simp only [add_sub_cancel_right, norm_ofNat] at t
      rw [norm_div, norm_pow, div_le_iff₀ (by positivity), mul_assoc, mul_assoc, ← mul_pow]
      refine (b s 3 (by rcases hs with h | h <;> rw [h] <;> norm_num) (hs.imp Eq.le Eq.ge)).trans ?_
      gcongr
      linarith
    refine ⟨(1 + ‖ε‖) * (Real.exp (K * (2 + 3) ^ (1 + 1 : ℝ)) * 6 ^ k) * 2 ^ k, by positivity, fun s h1 h2 => ?_⟩
    have := PhragmenLindelof.vertical_strip (f := fun s => Λ s / (s + 3) ^ k) (a := -2) (b := 3) (DifferentiableOn.diffContOnCl (d.differentiableOn.div (by fun_prop) fun s hs =>
      pow_ne_zero _ (norm_pos_iff.1 (one_pos.trans_le (n s (closure_minimal (t := {s : ℂ | -2 ≤ s.re}) (fun _ h => h.1.le) (isClosed_le continuous_const continuous_re) hs))))))
      ⟨1 / 2, by linarith [Real.pi_gt_three], j.factorial / (1 / 2) ^ j * Real.exp (1 / 2 * 4), .of_bound ((1 + ‖ε‖) * (Real.exp (K' * (1 + 3) ^ (1 + 1 : ℝ)) * |B|)) ?_⟩
      (fun s h => ln s (.inl h)) (fun s h => ln s (.inr h)) h1 h2
    · have o := n s h1
      have t := norm_add_le s 3
      rw [norm_ofNat] at t
      rw [norm_div, norm_pow, div_le_iff₀ (by positivity)] at this
      rw [mul_assoc _ (2 ^ k), ← mul_pow]
      refine this.trans ?_
      gcongr
      linarith [norm_nonneg s]
    rw [eventually_inf_principal]
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop R)] with w hw ⟨w1, w2⟩
    obtain ⟨z, z1, z2, -, z4⟩ := rf w
    have z5 : 1 / 2 ≤ z.re := by linarith [le_max_left w.re (1 - w.re), le_max_right w.re (1 - w.re)]
    have z6 : z.re ≤ 3 := z1 ▸ max_le w2.le (by linarith)
    have z7 : |z.re| ≤ 3 := abs_le.2 ⟨by linarith, z6⟩
    have z8 := norm_le_abs_re_add_abs_im z
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.abs_exp, mul_assoc, mul_assoc, ← z2]
    refine (div_le_self (norm_nonneg _) (one_le_pow₀ (n w w1.le))).trans (z4.trans (mul_le_mul_of_nonneg_left ((mid z z5 (z2 ▸ hw)).trans
      (mul_le_mul ((b' z z5).trans (by gcongr)) ((hB z z7).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity))) (by positivity) (by positivity))) (by positivity)))
    calc (1 + ‖z‖) ^ ρ ≤ (1 + ‖z‖) ^ (j : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) hj
      _ ≤ (4 + |z.im|) ^ j := by rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) (by linarith) j
      _ ≤ _ := Proofs₂.PhragmenLindelofBound.pw (1 / 2) _ (by norm_num) (by positivity) j
      _ = _ := by rw [mul_add, Real.exp_add, mul_assoc]
  have all : ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℂ) x, |s.re| ≤ x → ‖Λ s‖ ≤ (1 + ‖ε‖ + C) * (Real.exp (K * (2 + x) ^ (1 + η)) * (2 + ‖s‖) ^ k) := fun η e => by
    obtain ⟨K, k0, b⟩ := out η e
    refine ⟨K, k0, fun s x hx => ?_⟩
    have x0 := (abs_nonneg _).trans hx
    by_cases h : s.re ≤ -2 ∨ 3 ≤ s.re
    · exact (b s x hx h).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · push Not at h
      exact (hC s h.1.le h.2.le).trans (mul_le_mul (by linarith) (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))) (by positivity) (by positivity))
  refine ⟨⟨d, fun η e => ?_⟩, fun x => ?_⟩
  · obtain ⟨K, k0, b⟩ := all (η / 2) (by linarith)
    obtain ⟨D, hD⟩ := grow (K + k) (1 + η / 2) (η / 2) (by positivity) (by linarith) (by linarith)
    refine ⟨(1 + ‖ε‖ + C) * Real.exp D, fun s => (b s _ (abs_re_le_norm s)).trans ?_⟩
    have s0 := norm_nonneg s
    rw [mul_assoc, ← Real.exp_add, show 1 + η = 1 + η / 2 + η / 2 by ring]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.exp_le_exp.2 (hD _ s0))) (by positivity)
    rw [add_mul, Real.exp_add, Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp ((2 + ‖s‖) ^ (1 + η / 2)), Real.self_le_rpow_of_one_le (x := 2 + ‖s‖) (y := 1 + η / 2) (by linarith) (by linarith)]
  · obtain ⟨K, k0, b⟩ := all 1 one_pos
    refine ⟨(1 + ‖ε‖ + C) * (Real.exp (K * (2 + x) ^ (1 + 1 : ℝ)) * 2 ^ k), fun s hs => (b s x hs).trans ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_pow]
    gcongr
    linarith [norm_nonneg s]

end GeneralLinearForms.MainTheorems₃.MaassForms₂.Ord
