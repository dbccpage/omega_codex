import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.AxisEquation

open NumberField Filter Complex CongruenceSubgroup MeasureTheory Topology Asymptotics
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Rapid IsSmooth along)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace NewformCompleteLFunction
variable {a u v : ℕ → ℂ} (h1 : a 1 = 1) (hr : ∀ p m : ℕ, p.Prime → m ≠ 0 → a (p * m) = u p * a m - if p ∣ m then v p * a (m / p) else 0)

include hr in
lemma coeff_primePow_recurrence {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (j : ℕ) : a (p ^ (j + 2) * m) = u p * a (p ^ (j + 1) * m) - v p * a (p ^ j * m) := by
  have := hr p (p * (p ^ j * m)) hp (by have := hp.ne_zero; positivity)
  rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos] at this
  rwa [pow_succ', mul_assoc, pow_succ', mul_assoc]
include h1 hr
lemma pow_mul' {p m : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) (j : ℕ) : a (p ^ j * m) = a (p ^ j) * a m := by
  have m0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  induction j using Nat.twoStepInduction with
  | zero => simp [h1]
  | one =>
    have := hr p 1 hp one_ne_zero
    rw [mul_one, ite_eq_right hp.not_dvd_one] at this
    rw [pow_one, hr p m hp m0, ite_eq_right hm, this, h1]; ring
  | more j x y =>
    have := coeff_primePow_recurrence hr hp one_ne_zero j
    simp only [mul_one] at this
    rw [coeff_primePow_recurrence hr hp m0, x, y, this]; ring
lemma mul {m n : ℕ} (h : m.Coprime n) : a (m * n) = a m * a n := by
  induction m using Nat.recOnPrimePow with
  | zero => obtain rfl : n = 1 := by simpa using h
            simp [h1]
  | one => simp [h1]
  | prime_pow_mul m p j hp hm hj ih =>
    have hn : ¬p ∣ n := hp.coprime_iff_not_dvd.1 (h.coprime_dvd_left ((dvd_pow_self p hj.ne').mul_right m))
    rw [mul_assoc, pow_mul' h1 hr hp (hp.not_dvd_mul hm hn), ih h.coprime_mul_left, pow_mul' h1 hr hp hm, mul_assoc]
lemma euler {s : ℂ} (hs : LSeriesSummable a s) :
    HasProd (fun p : Nat.Primes => (1 - u p * ((p : ℕ) : ℂ) ^ (-s) + v p * (((p : ℕ) : ℂ) ^ (-s)) ^ 2)⁻¹) (LSeries a s) := by
  convert EulerProduct.eulerProduct_hasProd (f := LSeries.term a s) (by simp [h1]) (fun {m n} h => ?_) hs.norm (by simp) using 2 with p
  · have S : Summable fun j => LSeries.term a s (p ^ j) := hs.comp_injective (Nat.pow_right_injective p.2.two_le)
    have t (j : ℕ) : LSeries.term a s (p ^ j) = a (p ^ j) * (((p : ℕ) : ℂ) ^ (-s)) ^ j := by
      rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.2.ne_zero), div_eq_mul_inv, ← cpow_neg, Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]
    simp only [t] at S ⊢
    generalize ((p : ℕ) : ℂ) ^ (-s) = X at S ⊢
    have s0 := S.hasSum
    have s1 := (hasSum_nat_add_iff' 1).2 s0
    have s2 := (hasSum_nat_add_iff' 2).2 s0
    have r := hr p 1 p.2 one_ne_zero
    rw [mul_one, ite_eq_right p.2.not_dvd_one, h1] at r
    have := s2.unique (((s1.mul_left (u p * X)).sub (s0.mul_left (v p * X ^ 2))).congr_fun fun j => by
      have := coeff_primePow_recurrence hr p.2 one_ne_zero j
      simp only [mul_one] at this
      rw [this]; ring)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, h1, r] at this
    exact inv_eq_of_mul_eq_one_right (by linear_combination this)
  · rfl
  · rcases eq_or_ne m 0 with rfl | m0
    · simp
    rcases eq_or_ne n 0 with rfl | n0
    · simp
    rw [LSeries.term_of_ne_zero m0, LSeries.term_of_ne_zero n0, LSeries.term_of_ne_zero (mul_ne_zero m0 n0), mul h1 hr h, Nat.cast_mul,
      natCast_mul_natCast_cpow, mul_div_mul_comm]
omit h1 hr

open Polynomial in
lemma quad (u v : ℂ) : ∃ x y : ℂ, u = x + y ∧ v = x * y ∧ (X ^ 2 - C u * X + C v).roots = {x, y} := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 2 - 4 * v) two_pos
  obtain ⟨x, y, rfl, rfl⟩ : ∃ x y : ℂ, u = x + y ∧ v = x * y := ⟨(u + d) / 2, (u - d) / 2, by ring, by linear_combination hd / 4⟩
  refine ⟨x, y, rfl, rfl, ?_⟩
  rw [show X ^ 2 - C (x + y) * X + C (x * y) = (X - C x) * (X - C y) by simp only [map_add, map_mul]; ring,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y))]
  simp

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) (p : ℕ)
lemma roots_prod (X : ℂ) : ((roots χ b p).map fun z => 1 - z * X).prod = 1 - b p * X + χ p * X ^ 2 := by
  obtain ⟨x, y, h, h', e⟩ := quad (b p) (χ p)
  rw [roots, e, h, h']
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, Multiset.filter_singleton]
  ring
lemma roots_mem : (roots χ b p).card ≤ 2 ∧ ∀ z ∈ roots χ b p, z ≠ 0 ∧ z ^ 2 - b p * z + χ p = 0 := by
  obtain ⟨x, y, h, h', e⟩ := quad (b p) (χ p)
  rw [roots, e, h, h']
  refine ⟨Multiset.card_le_card (Multiset.filter_le _ _), fun z hz => ?_⟩
  simp only [Multiset.mem_filter, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  obtain ⟨rfl | rfl, z0⟩ := hz <;> exact ⟨z0, by ring⟩

lemma mellin_conj (F : ℝ → ℂ) (s : ℂ) : mellin (fun y => conj (F y)) s = conj (mellin F (conj s)) := by
  rw [mellin, mellin, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
  have := cpow_conj (y : ℂ) (s - 1) (by rw [arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm)
  simp only [map_sub, map_one, conj_ofReal] at this
  simp [this]

lemma gam_ne {μ : Multiset ℂ} (h : ∀ m ∈ μ, 0 ≤ m.re) {s : ℂ} (hs : 0 < s.re) : (μ.map fun m => Gammaℝ (s + m)).prod ≠ 0 := by
  refine Multiset.prod_ne_zero fun z => ?_
  obtain ⟨m, hm, z⟩ := Multiset.mem_map.1 z
  exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re]; linarith [h m hm]) z
lemma invGammaFactor_eq_prod_inv (μ : Multiset ℂ) (s : ℂ) : SelbergMembership.ig μ s = (μ.map fun m => Gammaℝ (s + m)).prod⁻¹ := Multiset.prod_map_inv

end NewformCompleteLFunction
open Axis NewformCompleteLFunction
theorem s_eqn (h2 : ∀ κ, St_bessel κ) (h3 : ∀ κ, St_four κ) (h8 : All St_hecke) (h11 : All St_axis) : All St_eqn := by
  intro κ N χ hN f b e ξ h
  obtain ⟨R, E⟩ := h11 κ N χ hN f b e ξ h
  obtain ⟨b1, c, hc, hb⟩ := h.coeff
  have u := (h3 κ).1
  rw [(u f c hc).1] at R E
  have hQ : (0 : ℝ) < N := by exact_mod_cast hN
  have N0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hr (p m : ℕ) (hp : p.Prime) (_ : m ≠ 0) : b (p * m) = b p * b m - if p ∣ m then χ p * b (m / p) else 0 := by
    have := (h8 κ N χ hN f p h.form hp).2.1 m
    rw [h.all p hp, (u _ _ (smul hc _)).1, (u f c hc).1] at this
    have q := sqrt_sq' p
    have q0 := sqrt_ne hp.pos
    rw [zpow_two] at q
    rw [hb (p * m), hb m, hb (m / p), Nat.cast_mul, Real.sqrt_mul p.cast_nonneg]
    simp only [Int.natCast_dvd_natCast] at this
    refine mul_left_cancel₀ q0 ?_
    split_ifs at this ⊢ with d
    · rw [Nat.cast_div d (by exact_mod_cast hp.ne_zero), Real.sqrt_div' _ p.cast_nonneg]
      push_cast; field_simp
      linear_combination -(√(m : ℝ) : ℂ) * this - √(m : ℝ) * c (p * m) * q
    · push_cast
      linear_combination -(√(m : ℝ) : ℂ) * this - √(m : ℝ) * c (p * m) * q
  obtain rfl : b = _ := funext hb
  have C : Complete (roots χ fun n : ℕ => √(n : ℝ) * c n) (κ.shifts e 1) N (sign κ e ξ) fun s => (N : ℂ) ^ (s / 2) * (2 * mellin (axis κ e c) (s - 1 / 2)) := by
    refine ⟨fun s => .mul (.const_cpow (by fun_prop) (.inl N0)) (.const_mul ((R.transform _).2.comp s (by fun_prop)) 2), fun s => ?_, fun s hs => ?_⟩
    · have : mellin (axis κ e c) (s - 1 / 2) = mellin (fun y => sign κ e ξ • conj (axis κ e c (N * y)⁻¹)) (s - 1 / 2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
        have := E (N * y)⁻¹ (by positivity)
        rw [show 1 / (N * (N * y)⁻¹) = y by field_simp] at this
        simp only [this, smul_eq_mul]
      have w := cpow_conj (N : ℂ) ((1 - conj s) / 2) (by rw [natCast_arg]; exact Real.pi_ne_zero.symm)
      rw [map_natCast] at w
      simp only []
      rw [this, mellin_const_smul, mellin_comp_mul_left (fun y => conj (axis κ e c y⁻¹)) _ hQ, mellin_comp_inv fun y => conj (axis κ e c y), mellin_conj, map_mul, map_mul, ← w,
        show conj (-(s - 1 / 2)) = 1 - conj s - 1 / 2 by simp [map_ofNat]; ring,
        show conj ((1 - conj s) / 2) = s / 2 + -(s - 1 / 2) by simp [map_ofNat]; ring, cpow_add _ _ N0]
      simp only [smul_eq_mul, ofReal_natCast, map_ofNat]; ring
    · simp only [roots_prod]
      convert euler b1 hr (lsum hc hs) using 1
      have := gam_ne (shifts_re κ e) (two_pos.trans hs)
      have : (N : ℂ) ^ (s / 2) ≠ 0 := by simp [hN.ne']
      rw [mellin_axis_eq_LSeries (h2 κ) hc h.parity.1 (odd h) hs]; field_simp
  refine ⟨⟨⟨2, fun p => ⟨(roots_mem ..).1, fun z hz => ?_⟩⟩, shifts_re κ e, hQ, by simp [sign, h.fricke.1], 0, _, C.1, C.2.1, fun s hs => ?_⟩, _, C⟩
  · obtain ⟨x, y⟩ := (roots_mem ..).2 z hz
    exact ⟨x, ((h8 κ N χ hN f p h.form p.2).2.2.2 _ (h.all p p.2)).2 h.ne z y⟩
  · convert C.2.2 s hs using 1
    · rfl
    rw [invGammaFactor_eq_prod_inv, Multiset.map_zero, Multiset.prod_zero, mul_one, ofReal_natCast, div_mul_eq_div_div_swap, div_eq_mul_inv _ (Multiset.prod _)]

end GeneralLinearForms.ClassicalNewforms
