import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Density.FourierCoefficients
set_option autoImplicit false
open Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.TorusDensity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
section
variable {B : Br} (L : B.Lat n)
def T : WeightLaurentPolynomials n →+ WeightLaurentPolynomials n := ∑ w : L.W, (ac w.1).toAddMonoidHom
theorem T_ap (f) : T L f = ∑ w : L.W, ac w.1 f := by simp [T]
theorem ac_T (w : L.W) (f) : ac w.1 (T L f) = T L f := by simp only [T_ap, map_sum, ac_ac]; exact Equiv.sum_comp (Equiv.mulLeft w) fun v => ac v.1 f
theorem T_ac (w : L.W) (f) : T L (ac w.1 f) = T L f := by simp only [T_ap, ac_ac]; exact Equiv.sum_comp (Equiv.mulRight w) fun v => ac v.1 f
theorem T_mul {g} (h : ∀ w : L.W, ac w.1 g = g) (f) : T L (g * f) = g * T L f := by simp only [T_ap, map_mul, h, Finset.mul_sum]
theorem ac_Ψ (r) (w : L.W) : ac w.1 (L.Ψ r) = L.Ψ r := L.inv r _ w.2
theorem hj (f) : van n * L.j f = ∑ w : L.W, (w.1.sign : ℤ) • ac w.1 (L.h * f) := L.hj f
theorem j_anti {g} (h : ∀ w : L.W, ac w.1 g = (w.1.sign : ℤ) • g) (f) : van n * L.j f * g = T L (L.h * f * g) := by
  simp only [hj, T_ap, Finset.sum_mul, map_mul _ _ g, h, smul_mul_assoc, mul_smul_comm]
theorem ss (w : CoordinatePermutations n) (f : WeightLaurentPolynomials n) : (w.sign : ℤ) • (w.sign : ℤ) • f = f := by rw [smul_smul, Int.units_coe_mul_self, one_smul]
theorem j_V (f) : L.j (f * van n) = T L (L.h * f) := mul_left_cancel₀ gl_alt.2.1 (by
  rw [hj, T_ap, Finset.mul_sum]; simp only [← mul_assoc, map_mul _ _ (van n), ac_van, mul_smul_comm, ss, mul_comm (van n)])
theorem alt_anti (f) (v : L.W) : ac v.1 (van n * L.j f) = (v.1.sign : ℤ) • (van n * L.j f) := by
  simp only [hj, map_sum, map_zsmul, ac_ac, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun w => ?_
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul Equiv.Perm.sign, Units.val_mul, mul_smul, ss]
theorem permAct_vandermonde_mul_bar (w : CoordinatePermutations n) : ac w (van n * bar (van n)) = van n * bar (van n) := by
  rw [map_mul, ac_bar, ac_van, map_zsmul, smul_mul_assoc, mul_smul_comm, ss]
def F (a : WeightLattice n) : WeightLaurentPolynomials n →+ B.A := shA (fun a => B.b (L.io a)) a
theorem F_Ψ (d : BasedRingDeepChamberStatement) (f) : ∀ᶠ a in deep n, L.Ψ (F L a f) = L.j (tm a * f) := (d.congr L.val f).mono fun a e => by rw [F, map_shiftAction, e, shiftAction_addHom_monomial]
theorem F_mul (d : BasedRingDeepChamberStatement) (r f) : ∀ᶠ a in deep n, r * F L a f = F L a (f * L.Ψ r) := (d.congr (L.hs.2 r) f).mono fun a e => by
  rw [F, shiftAction_mul]; exact (map_shiftAction _ (AddMonoidHom.mulLeft r) a f).trans e
theorem eventually_trace_eq_constantTerm (d : BasedRingDeepChamberStatement) (f g) : ∀ᶠ a in deep n, B.εA (F L a f * B.s (F L a g)) = co 0 (f * bar g) := by
  obtain ⟨Ω, m, i⟩ := L.hs.1
  induction f using laurent_induction with
  | a f f' p q => filter_upwards [p, q] with a p q; simp only [map_add, add_mul, p, q]
  | s r f p => filter_upwards [p] with a p; simp only [map_zsmul, smul_mul_assoc, p]
  | t x => induction g using laurent_induction with
    | a f f' p q => filter_upwards [p, q] with a p q; simp only [map_add, mul_add, p, q]
    | s r f p => filter_upwards [p] with a p; simp only [map_zsmul, mul_smul_comm, p]
    | t y =>
      filter_upwards [d.sh (p := (· ∈ Ω)) m x, d.sh (p := (· ∈ Ω)) m y] with a p q
      rw [F, shiftAction_monomial, shiftAction_monomial, bar_monomial₂, ← monomial_add_weight, co_ap, coeff_monomial_weight]
      exact (B.ort _ _).trans (if_congr ((i.eq_iff p q).trans (by simp [add_neg_eq_zero])) rfl rfl)
def N1 (n : ℕ) : WeightLaurentPolynomials n := ∏ u ∈ Finset.univ.erase (1 : CoordinatePermutations n), (tm (rho n - rho n ∘ u.symm) - 1)
theorem N1_ne : N1 n ≠ 0 := Finset.prod_ne_zero_iff.2 fun u m e => (Finset.mem_erase.1 m).1 (by
  have := congrArg (co 0) (sub_eq_zero.1 e)
  rw [← monomial_zero_weight, co_ap, co_ap, coeff_monomial_weight, coeff_monomial_weight, if_pos rfl] at this
  have z : rho n - rho n ∘ u.symm = 0 := by by_contra z; simp [z] at this
  ext i
  have := congrFun (sub_eq_zero.1 z) (u i)
  simp only [rho, Function.comp, Equiv.symm_apply_apply, Nat.cast_inj, ← Fin.ext_iff, Fin.rev_inj] at this
  simp [this])
theorem exists_bounded_telescoping (c q) : ∃ G : WeightLattice n → WeightLaurentPolynomials n, (∃ K : ℕ, ∀ a t, ‖ev t (G a)‖ ≤ K) ∧
    ∀ a, c * (L.j (tm a * (N1 n * q * van n)) * bar (L.j (tm a * van n))) = c * T L (N1 n * q * (L.h * bar L.h)) + (G (a + rho n) - G a) := by
  have : ∀ u : L.W, ∃ d, ∀ a, bar (ac u.1 (L.h * tm a)) * (L.h * (tm a * (N1 n * q))) = (if u = 1 then N1 n * q * (L.h * bar L.h) else 0) +
      (d * tm (a + rho n - (a + rho n) ∘ u.1.symm) - d * tm (a - a ∘ u.1.symm)) := fun u => by
    split_ifs with e
    · refine ⟨0, fun a => ?_⟩
      have : tm (-a) * tm a = 1 := by rw [← monomial_add_weight, neg_add_cancel, monomial_zero_weight]
      rw [e, Subgroup.coe_one, ac_one, map_mul, bar_monomial₂]; linear_combination N1 n * q * (L.h * bar L.h) * this
    obtain ⟨d, z⟩ : _ ∣ N1 n := Finset.dvd_prod_of_mem (fun u : CoordinatePermutations n => tm (rho n - rho n ∘ u.symm) - 1) (Finset.mem_erase.2 ⟨fun z => e (Subtype.ext z), Finset.mem_univ u.1⟩)
    refine ⟨d * q * L.h * bar (ac u.1 L.h), fun a => ?_⟩
    rw [z, show a + rho n - (a + rho n) ∘ u.1.symm = (rho n - rho n ∘ u.1.symm) + (a - a ∘ u.1.symm) by ext; simp; ring, sub_eq_add_neg a, monomial_add_weight, monomial_add_weight, map_mul, map_mul, permAct_monomial, bar_monomial₂]; ring
  choose d e using this
  choose K k using ev_bd (n := n)
  refine ⟨fun a => c * T L (∑ u : L.W, d u * tm (a - a ∘ u.1.symm)), ⟨K c * ∑ _w : L.W, ∑ u, K (d u), fun a t => ?_⟩, fun a => ?_⟩
  · simp only [T_ap, map_mul (ev t) c, norm_mul, map_sum (ev _), ev_ac, Nat.cast_mul, Nat.cast_sum]
    refine mul_le_mul (k _ _) (norm_sum_le_of_le _ fun w _ => norm_sum_le_of_le _ fun u _ => ?_) (norm_nonneg _) (Nat.cast_nonneg _)
    rw [map_mul, norm_mul, eval_monomial_circle, Circle.norm_coe, mul_one]; exact k _ _
  rw [← mul_assoc (tm a), j_V, j_V, mul_comm (T L _), ← T_mul L fun w => by rw [ac_bar, ac_T], T_ap L (L.h * tm a), map_sum, Finset.sum_mul]
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_add, map_sub]; ring
end
theorem star (d : BasedRingDeepChamberStatement) {D : BasedRingWithPoints n} (L : D.Lat n) (e : L.DensityCondition) : ∃ P ≠ 0, ∀ (q : WeightLaurentPolynomials n) (C : ℕ), (∀ t, ∃ s : ℝ, s ≤ C ∧ ev t (T L (P * q * (L.h * bar L.h))) = s) →
    ∀ r, (∀ p ∈ D.Pt, 0 ≤ (tr (p.1 r)).re) → (L.Ψ r * (P * q * (van n * bar (van n)))).coeff 0 ≤ C * D.ε r := by
  obtain ⟨δ, d0, e⟩ := e
  refine ⟨L.Ψ δ * N1 n, mul_ne_zero d0 N1_ne, fun q C hs r hr => ?_⟩
  obtain ⟨G, ⟨K, k⟩, g⟩ := exists_bounded_telescoping L (L.Ψ (r * δ)) q
  set S := T L (L.Ψ δ * N1 n * q * (L.h * bar L.h)) with hS
  set c := (L.Ψ r * (L.Ψ δ * N1 n * q * (van n * bar (van n)))).coeff 0 with hc
  let m (a) := r * δ * F L a (N1 n * q * van n) * D.s (F L a (van n))
  have o : ∀ᶠ a in deep n, L.Ψ (m a) = L.Ψ r * S + (G (a + rho n) - G a) ∧ D.εA (m a) = c := by
    filter_upwards [F_Ψ L d (N1 n * q * van n), F_Ψ L d (van n), F_mul L d (r * δ) (N1 n * q * van n), eventually_trace_eq_constantTerm L d (N1 n * q * van n * L.Ψ (r * δ)) (van n)] with a x y z u
    refine ⟨?_, by simp only [m]; rw [z, u, hc, map_mul L.Ψ, co_ap]; congr 2; ring⟩
    simp only [m]; rw [map_mul, map_mul _ (r * δ), L.gn.2.1, x, y, mul_assoc, g, hS, mul_assoc (L.Ψ δ), mul_assoc (L.Ψ δ), T_mul L (ac_Ψ L δ), map_mul, mul_assoc]
  have := (d n).1
  obtain ⟨z, o⟩ := ((eventually_all_finset (Finset.range (2 * K + 1))).2 fun i _ => d.sh o (i • rho n)).exists
  have s1 : L.Ψ (∑ i ∈ Finset.range (2 * K + 1), m (z + i • rho n)) = (2 * K + 1) • (L.Ψ r * S) + (G (z + (2 * K + 1) • rho n) - G (z + 0 • rho n)) := by
    rw [map_sum, Finset.sum_congr rfl fun i h => (o i h).1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_range_sub fun i => G (z + i • rho n)]
    simp only [succ_nsmul, add_assoc]
  have s2 := D.nn (((2 * K + 1) * C) • r - ∑ i ∈ Finset.range (2 * K + 1), m (z + i • rho n) + (2 * K) • 1) fun p h => by
    have := hr p h
    rw [map_add, map_add, map_sub, map_sub, map_nsmul, map_nsmul, map_nsmul, map_nsmul, map_one, map_one]
    by_cases x : tr (p.1 δ) = 0
    · simp only [map_sum, m, map_mul, x, mul_zero, zero_mul, Finset.sum_const_zero]; simp; positivity
    obtain ⟨w, x⟩ := e _ _ (D.pt p h) x
    obtain ⟨s, y, u⟩ := hs (p.2 ∘ w)
    rw [x (∑ _ ∈ _, _), s1, map_add, map_sub, map_nsmul, map_mul, u, ← x]
    have a1 := (Complex.re_le_norm _).trans (k (z + (2 * K + 1) • rho n) (p.2 ∘ w))
    have a2 := (neg_le_of_abs_le (Complex.abs_re_le_norm _)).trans' (neg_le_neg (k (z + 0 • rho n) (p.2 ∘ w)))
    have a3 := mul_nonneg (mul_nonneg this (sub_nonneg.2 y)) (by positivity : (0 : ℝ) ≤ 2 * K + 1)
    simp only [Complex.add_re, Complex.sub_re, Complex.re_nsmul, Complex.re_mul_ofReal, Complex.one_re, nsmul_eq_mul (_ : ℕ) (_ : ℝ)]
    push_cast; linarith
  change 0 ≤ D.εA _ at s2
  have e1 : D.εA 1 = 1 := by rw [← D.one]; simp [Br.εA]
  rw [map_add, map_sub, map_nsmul, map_nsmul, map_sum, Finset.sum_congr rfl fun i h => (o i h).2, e1, ← Br.ε_eq] at s2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s2
  push_cast at s2; by_contra x
  nlinarith [Int.natCast_nonneg K, Int.add_one_le_iff.2 (not_le.1 x)]
end UnramifiedPlaces.BasedRingRigidity.TorusDensity
