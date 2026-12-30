import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
open Polynomial

theorem exists_dvd_pow_of_aeval_eq_zero {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] (P W : k[X]) :
    W ≠ 0 → (∀ y : L, aeval y W = 0 → aeval y P = 0) → ∃ N : ℕ, W ∣ P ^ N := by
  induction W using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact (h rfl).elim
  | h₂ x hx => intro _ _; exact ⟨0, hx.dvd⟩
  | h₃ a p ha hp ih =>
    intro _ h
    obtain ⟨N, hN⟩ := ih ha (fun y hy => h y (by simp [hy]))
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero L p (degree_pos_of_irreducible hp.irreducible).ne'
    have hP := h y (by simp [hy])
    have hd : p ∣ P := by
      by_contra hn
      obtain ⟨u, v, e⟩ := (hp.irreducible.coprime_iff_not_dvd).2 hn
      have := congrArg (aeval y) e
      simp [hy, hP] at this
    exact ⟨N + 1, by rw [pow_succ']; exact mul_dvd_mul hd hN⟩

theorem coeff_X_mul_derivative₆ {k : Type} [Field k] (P : k[X]) (j : ℕ) :
    (X * derivative P).coeff j = j * P.coeff j := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem X_mul_derivative_reflect_sub {k : Type} [Field k] (F : k[X]) (n : ℕ) (h : F.natDegree ≤ n) :
    X * derivative (reflect n F) - C (n : k) * reflect n F = - reflect n (X * derivative F) := by
  ext j
  rw [coeff_sub, coeff_neg, coeff_X_mul_derivative₆, coeff_C_mul, coeff_reflect, coeff_reflect, coeff_X_mul_derivative₆]
  by_cases hj : j ≤ n
  · rw [revAt_le hj, Nat.cast_sub hj]; ring
  · rw [revAt_eq_self_of_lt (not_le.1 hj), coeff_eq_zero_of_natDegree_lt (by omega)]; ring

theorem aeval_reflect_eq_pow_mul_aeval_inv {k L : Type} [Field k] [Field L] [Algebra k L] (F : k[X]) (n : ℕ)
    (h : F.natDegree ≤ n) (t : L) (ht : t ≠ 0) :
    aeval t (reflect n F) = t ^ n * aeval t⁻¹ F := by
  letI : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  have := eval₂_reflect_mul_pow (algebraMap k L) t⁻¹ n F h
  rw [invOf_eq_inv, inv_inv] at this
  rw [aeval_def, aeval_def, ← this, inv_pow]
  field_simp

structure CriticalPointsDivisibility {k T : Type} [Field k] [Fintype T] (g A D : k[X]) (Z : T → k) (z : k) : Prop where
  inj : Function.Injective fun o : Option T => o.elim z Z
  cop : IsCoprime A D
  inf : ∃ t, (A - C (Z t) * D).degree < D.degree
  dvd : g ∣ A - C z * D
  crit : ∃ N : ℕ, (derivative A * D - A * derivative D) ∣ (D * ∏ t, (A - C (Z t) * D)) ^ N

theorem CriticalPointsDivisibility.scale {k T : Type} [Field k] [Fintype T] {g A D : k[X]} {Z : T → k} {z : k}
    (h : CriticalPointsDivisibility g A D Z z) (c : k) (hc : c ≠ 0) :
    CriticalPointsDivisibility g (C c * A) D (fun t => c * Z t) (c * z) := by
  have hu : IsUnit (C c) := isUnit_C.2 hc.isUnit
  have e : ∀ w : k, C c * A - C (c * w) * D = C c * (A - C w * D) := fun w => by
    rw [C_mul]; ring
  refine ⟨fun a b hab => h.inj ?_, (isCoprime_mul_unit_left_left hu _ _).2 h.cop, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hc
    cases a <;> cases b <;> exact hab
  · obtain ⟨t, ht⟩ := h.inf
    exact ⟨t, by rw [e, degree_C_mul hc]; exact ht⟩
  · rw [e]; exact h.dvd.mul_left _
  · obtain ⟨N, hN⟩ := h.crit
    refine ⟨N, ?_⟩
    have : derivative (C c * A) * D - C c * A * derivative D =
        C c * (derivative A * D - A * derivative D) := by
      rw [derivative_C_mul]; ring
    rw [this, hu.mul_left_dvd]
    refine hN.trans (pow_dvd_pow_of_dvd (mul_dvd_mul_left _ ?_) _)
    exact Finset.prod_dvd_prod_of_dvd _ _ fun t _ => by rw [e]; exact dvd_mul_left _ _

theorem criticalPointsDivisibility_reflect_comp {k L T : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [IsAlgClosed L]
    [Fintype T] (g F : k[X]) (η : k) (Z : T → k) (hg : g.Monic) (hg0 : 0 < g.natDegree)
    (hη : η ≠ 0) (hF : F.Monic) (hF0 : 0 < F.natDegree)
    (inj : Function.Injective fun o : Option T => o.elim (F.eval (-η)⁻¹) Z)
    (h0 : ∃ t, Z t = F.coeff 0)
    (hc : ∀ y : L, aeval y (derivative g) = 0 ∨ aeval (aeval y (g - C η))⁻¹ (derivative F) = 0 →
      ∃ t, aeval (aeval y (g - C η))⁻¹ F = algebraMap k L (Z t)) :
    CriticalPointsDivisibility g ((reflect F.natDegree F).comp (g - C η)) ((g - C η) ^ F.natDegree) Z
      (F.eval (-η)⁻¹) := by
  set n := F.natDegree with hn
  set G := g - C η with hG
  set r := reflect n F with hr
  have hGd : G.natDegree = g.natDegree := natDegree_sub_C
  have hG0 : G ≠ 0 := by rintro h; rw [h] at hGd; simp at hGd; omega
  have e : ∀ w : k, r.comp G - C w * G ^ n = (r - C w * X ^ n).comp G := fun w => by simp
  refine ⟨inj, ?_, ?_, ?_, ?_⟩
  · apply IsCoprime.pow_right
    have h1 : r.coeff 0 = 1 := by rw [hr, coeff_reflect, revAt_zero]; exact hF
    have := congrArg (fun p => p.comp G) (divX_mul_X_add r)
    simp only [h1, add_comp, mul_comp, X_comp, C_comp, map_one] at this
    exact ⟨1, -(r.divX.comp G), by rw [← this]; simp⟩
  · obtain ⟨t, ht⟩ := h0
    refine ⟨t, degree_lt_degree ?_⟩
    rw [e, natDegree_comp, natDegree_pow, hGd]
    refine Nat.mul_lt_mul_of_pos_right ?_ hg0
    have : (r - C (Z t) * X ^ n).natDegree ≤ n - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [coeff_sub, coeff_C_mul, coeff_X_pow, hr, coeff_reflect]
      by_cases h : j = n
      · subst h; simp [ht]
      · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]; simp [h]
    omega
  · rw [e]
    have h1 : (r - C (F.eval (-η)⁻¹) * X ^ n).IsRoot (-η) := by
      have := aeval_reflect_eq_pow_mul_aeval_inv F n le_rfl (-η) (neg_ne_zero.2 hη)
      simp only [coe_aeval_eq_eval] at this
      rw [IsRoot, eval_sub, this, eval_mul, eval_C, eval_pow, eval_X, mul_comm, sub_self]
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 h1
    rw [hq]
    exact ⟨q.comp G, by rw [mul_comp, sub_comp, X_comp, C_comp, hG, C_neg]; ring⟩
  · set Q := reflect n (X * derivative F) with hQ
    have hW : derivative (r.comp G) * G ^ n - r.comp G * derivative (G ^ n) =
        -(derivative g * G ^ (n - 1) * Q.comp G) := by
      have h1 := congrArg (fun p => p.comp G) (X_mul_derivative_reflect_sub F n le_rfl)
      simp only [sub_comp, mul_comp, X_comp, C_comp, neg_comp, ← hr, ← hQ] at h1
      have h2 : derivative G = derivative g := by simp [hG]
      have h3 : G ^ n = G ^ (n - 1) * G := by rw [← pow_succ]; congr 1; omega
      rw [derivative_comp, derivative_pow, h2, h3]
      linear_combination (derivative g * G ^ (n - 1)) * h1
    have hXF : (X * derivative F).natDegree ≤ n := by
      refine natDegree_mul_le.trans ?_
      have := natDegree_derivative_le F
      simp; omega
    have hd : ∀ p : k[X], 0 < p.natDegree → derivative p ≠ 0 := fun p hp h => by
      have := natDegree_eq_zero_of_derivative_eq_zero h; omega
    rw [hW]
    refine exists_dvd_pow_of_aeval_eq_zero (L := L) _ _ ?_ ?_
    · refine neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (hd g hg0) (pow_ne_zero _ hG0)) ?_)
      intro h
      rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
      · exact mul_ne_zero X_ne_zero (hd F hF0) (reflect_eq_zero_iff.1 h)
      · rw [h, natDegree_C] at hGd; omega
    · intro y hy
      by_cases hy0 : aeval y G = 0
      · simp [hy0, hF0.ne']
      have : aeval y (derivative g) = 0 ∨ aeval (aeval y G)⁻¹ (derivative F) = 0 := by
        simpa [aeval_comp, hQ, aeval_reflect_eq_pow_mul_aeval_inv _ n hXF _ hy0, hy0] using hy
      obtain ⟨t, ht⟩ := hc y this
      rw [map_mul, map_prod]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t) ?_)
      simp [aeval_comp, hr, aeval_reflect_eq_pow_mul_aeval_inv _ n le_rfl _ hy0, ht, mul_comm]

theorem exists_valuationSubring_small_polynomial {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K[X] L]
    [FaithfulSMul K[X] L] [Algebra.IsAlgebraic K[X] L] (S : Finset L) (hS : (0 : L) ∉ S) :
    ∃ (O : ValuationSubring L) (η : K[X]), (∀ n : ℕ, n ≠ 0 → O.valuation n = 1) ∧ η ≠ 0 ∧
      ∀ c ∈ S, O.valuation (algebraMap K[X] L η) < O.valuation c := by
  classical
  set φ := algebraMap K[X] L with hφ
  have hi : Function.Injective φ := FaithfulSMul.algebraMap_injective _ _
  have hI : Ideal.span {(⟨φ X, X, rfl⟩ : φ.range)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    obtain ⟨⟨_, a, rfl⟩, e⟩ := h.exists_right_inv
    have e' : φ (X * a) = φ 1 := by simpa using congrArg Subtype.val e
    exact not_isUnit_X (IsUnit.of_mul_eq_one _ (hi e'))
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hO : ∀ a, φ a ∈ O := fun a => h1 ⟨a, rfl⟩
  have hv : ∀ a, O.valuation (φ a) ≤ 1 := fun a => (O.valuation_le_one_iff _).2 (hO a)
  have hX : O.valuation (φ X) < 1 :=
    O.mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)
  have hy : ∀ c : L, ∃ y : K[X], y ≠ 0 ∧ (c ≠ 0 → O.valuation (φ y) ≤ O.valuation c) := by
    intro c
    obtain ⟨y, y0, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K[X]) c⁻¹).exists_integral_multiple
    refine ⟨y, y0, fun hc => ?_⟩
    have h3 : IsIntegral O (y • c⁻¹) := by
      obtain ⟨p, pm, hp⟩ := hy
      refine ⟨p.map (φ.codRestrict O.toSubring hO), pm.map _, ?_⟩
      rw [eval₂_map]; exact hp
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h3
    have h4 : φ y = (w : L) * c := by
      have : (w : L) = y • c⁻¹ := hw
      rw [this, Algebra.smul_def, ← hφ]; field_simp
    rw [h4, map_mul]
    exact mul_le_of_le_one_left' (O.valuation_le_one w)
  choose y y0 hy using hy
  refine ⟨O, X * ∏ c ∈ S, y c, fun n hn => ?_,
    mul_ne_zero X_ne_zero (Finset.prod_ne_zero_iff.2 fun c _ => y0 c), fun c hc => ?_⟩
  · have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
    have e : (n : K[X]) * C (n : K)⁻¹ = 1 := by
      rw [← map_natCast C, ← C_mul, mul_inv_cancel₀ hn', C_1]
    have e2 := congrArg (fun a => O.valuation (φ a)) e
    simp only [map_mul, map_one] at e2
    have := le_antisymm (hv n) (e2.ge.trans (mul_le_of_le_one_right' (hv (C (n : K)⁻¹))))
    simpa using this
  · have hc0 : c ≠ 0 := fun h => hS (h ▸ hc)
    rw [← Finset.mul_prod_erase S y hc, map_mul, map_mul, map_mul, map_mul]
    have hp : 0 < O.valuation c := (Valuation.pos_iff _).2 hc0
    calc _ ≤ O.valuation (φ X) * O.valuation c :=
          mul_le_mul_right ((mul_le_of_le_one_right' (hv _)).trans (hy c hc0)) _
      _ < 1 * O.valuation c := mul_lt_mul_of_pos_right hX hp
      _ = _ := one_mul _

theorem exists_clear_denominator_ratFunc_polynomial {K : Type} [Field K] (p : (RatFunc K)[X]) :
    ∃ (d : K[X]) (q : K[X][X]), d ≠ 0 ∧
      q.map (algebraMap K[X] (RatFunc K)) = C (algebraMap K[X] (RatFunc K) d) * p := by
  obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) p
  refine ⟨b, _, nonZeroDivisors.ne_zero hb, e.trans ?_⟩
  rw [Algebra.smul_def, Polynomial.algebraMap_apply]

theorem exists_bezout_C_of_isCoprime_map_ratFunc {K : Type} [Field K] (a b : K[X][X])
    (h : IsCoprime (a.map (algebraMap K[X] (RatFunc K))) (b.map (algebraMap K[X] (RatFunc K)))) :
    ∃ d : K[X], d ≠ 0 ∧ ∃ U V, U * a + V * b = C d := by
  obtain ⟨u, v, e⟩ := h
  obtain ⟨d1, U, h1, e1⟩ := exists_clear_denominator_ratFunc_polynomial u
  obtain ⟨d2, V, h2, e2⟩ := exists_clear_denominator_ratFunc_polynomial v
  refine ⟨d1 * d2, mul_ne_zero h1 h2, C d2 * U, C d1 * V, ?_⟩
  apply map_injective _ (IsFractionRing.injective K[X] (RatFunc K))
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, e1, e2, map_mul]
  linear_combination (C (algebraMap K[X] (RatFunc K) d1) * C (algebraMap K[X] (RatFunc K) d2)) * e

theorem exists_C_mul_eq_mul_of_dvd_map_ratFunc {K : Type} [Field K] (a b : K[X][X])
    (h : a.map (algebraMap K[X] (RatFunc K)) ∣ b.map (algebraMap K[X] (RatFunc K))) :
    ∃ d : K[X], d ≠ 0 ∧ ∃ H, C d * b = a * H := by
  obtain ⟨u, e⟩ := h
  obtain ⟨d1, U, h1, e1⟩ := exists_clear_denominator_ratFunc_polynomial u
  refine ⟨d1, h1, U, ?_⟩
  apply map_injective _ (IsFractionRing.injective K[X] (RatFunc K))
  simp only [Polynomial.map_mul, map_C, e1, e]
  ring

theorem exists_certificate_of_ratFunc_divisibility {K T : Type} [Field K] [Fintype T] (g A D : K[X][X]) (Z : T → K[X]) (z : K[X])
    (hg : g.Monic) (hD : D.Monic) (hD0 : 0 < D.natDegree)
    (hs : (g.map (algebraMap K[X] (RatFunc K))).Separable)
    (h : CriticalPointsDivisibility (g.map (algebraMap K[X] (RatFunc K))) (A.map (algebraMap K[X] (RatFunc K)))
      (D.map (algebraMap K[X] (RatFunc K))) (fun t => algebraMap K[X] (RatFunc K) (Z t))
      (algebraMap K[X] (RatFunc K) z)) : ∃ Δ, Cert g A D Z z Δ := by
  have hi := IsFractionRing.injective K[X] (RatFunc K)
  obtain ⟨d1, h1, U1, V1, e1⟩ := exists_bezout_C_of_isCoprime_map_ratFunc A D h.cop
  obtain ⟨d2, h2, U2, V2, e2⟩ := exists_bezout_C_of_isCoprime_map_ratFunc g (derivative g) (by rw [← derivative_map]; exact hs)
  obtain ⟨N, hN⟩ := h.crit
  obtain ⟨d3, h3, H, e3⟩ := exists_C_mul_eq_mul_of_dvd_map_ratFunc (derivative A * D - A * derivative D)
    ((D * ∏ t, (A - C (Z t) * D)) ^ N) (by
      simpa [Polynomial.map_prod, derivative_map] using hN)
  refine ⟨d1 * d2 * d3, mul_ne_zero (mul_ne_zero h1 h2) h3, fun a b hab => h.inj ?_,
    ⟨C (d2 * d3) * U1, C (d2 * d3) * V1, ?_⟩, by rw [hD.leadingCoeff]; exact one_dvd _, hD0, ?_, ?_,
    ⟨N, C (d1 * d2) * H, ?_⟩, ⟨C (d1 * d3) * U2, C (d1 * d3) * V2, ?_⟩⟩
  · have := congrArg (algebraMap K[X] (RatFunc K)) hab
    cases a <;> cases b <;> exact this
  · simp only [map_mul]; linear_combination (C d2 * C d3) * e1
  · obtain ⟨t, ht⟩ := h.inf
    refine ⟨t, ?_⟩
    rw [← degree_map_eq_of_injective hi, ← degree_map_eq_of_injective hi D]
    simpa using ht
  · rw [← map_dvd_map _ hi hg]
    simpa using h.dvd
  · simp only [map_mul]; linear_combination (C d1 * C d2) * e3
  · simp only [map_mul]; linear_combination (C d1 * C d3) * e2

theorem exists_critical_values_mem_of_inv_shift (hB : B1) {K : Type} [Field K] [CharZero K] (g : (RatFunc K)[X])
    (hs : g.Separable) (hg0 : 0 < g.natDegree) :
    ∃ (η : K[X]) (F : (RatFunc K)[X]) (Z' : Finset (RatFunc K)), η ≠ 0 ∧ F.Monic ∧ 0 < F.natDegree ∧
      F.eval (-algebraMap K[X] (RatFunc K) η)⁻¹ ∉ Z' ∧ F.coeff 0 ∈ Z' ∧
      ∀ y : AlgebraicClosure (RatFunc K), aeval y (derivative g) = 0 ∨
        aeval (aeval y (g - C (algebraMap K[X] (RatFunc K) η)))⁻¹ (derivative F) = 0 →
        ∃ ζ ∈ Z', aeval (aeval y (g - C (algebraMap K[X] (RatFunc K) η)))⁻¹ F = algebraMap _ _ ζ := by
  classical
  set k := RatFunc K
  set L := AlgebraicClosure k
  haveI : CharZero k := algebraRat.charZero _
  haveI : FaithfulSMul K[X] L := FaithfulSMul.trans K[X] k L
  haveI : Algebra.IsAlgebraic K[X] k := IsLocalization.isAlgebraic k (nonZeroDivisors K[X])
  haveI : Algebra.IsAlgebraic K[X] L := Algebra.IsAlgebraic.trans K[X] k L
  have hd : derivative g ≠ 0 := fun h => by
    have := natDegree_eq_zero_of_derivative_eq_zero h; omega
  set Y : Finset L := ((derivative g).aroots L).toFinset with hY
  have mY : ∀ y, y ∈ Y ↔ aeval y (derivative g) = 0 := fun y => by
    rw [hY, Multiset.mem_toFinset, mem_aroots]; simp [hd]
  obtain ⟨O, η, hn, η0, hη⟩ := exists_valuationSubring_small_polynomial (K := K) (Y.image fun y => aeval y g) (by
    rw [Finset.mem_image]
    rintro ⟨y, hy, e⟩
    exact hs.aeval_derivative_ne_zero e ((mY y).1 hy))
  set e := algebraMap K[X] k η with he
  have hφ : algebraMap K[X] L η = algebraMap k L e := IsScalarTower.algebraMap_apply _ _ _ _
  have e0 : algebraMap k L e ≠ 0 := by
    rw [← hφ]; exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 η0
  have v0 : 0 < O.valuation (algebraMap k L e) := (Valuation.pos_iff _).2 e0
  obtain ⟨F, Z', h1, h2, h3, h4⟩ := hB k L _ O.valuation hn
    (insert 0 (Y.image fun y => (aeval y (g - C e))⁻¹)) (-e)⁻¹ (by
      intro c hc c' hcc
      obtain ⟨σ, rfl⟩ := hcc.symm.exists_algEquiv
      rw [Finset.mem_insert, Finset.mem_image] at hc ⊢
      rcases hc with rfl | ⟨y, hy, rfl⟩
      · exact Or.inl (map_zero σ)
      · refine Or.inr ⟨σ y, ?_, ?_⟩
        · rw [mY, aeval_algHom_apply, (mY y).1 hy, map_zero]
        · rw [aeval_algHom_apply, map_inv₀]) (by
      intro c hc
      rw [map_inv₀, map_inv₀, map_neg, Valuation.map_neg]
      rw [Finset.mem_insert, Finset.mem_image] at hc
      rcases hc with rfl | ⟨y, hy, rfl⟩
      · rw [map_zero]; exact inv_pos.2 v0
      · have := hη _ (Finset.mem_image_of_mem _ hy)
        rw [hφ] at this
        rw [map_inv₀, map_sub, aeval_C, Valuation.map_sub_eq_of_lt_left _ this]
        exact inv_strictAnti₀ v0 this)
  refine ⟨η, F, Z', η0, h1, h2, h3, ?_, fun y hy => h4 _ (hy.imp_left fun hy => ?_)⟩
  · obtain ⟨ζ, hζ, e1⟩ := h4 0 (Or.inl (Finset.mem_insert_self _ _))
    rw [← coeff_zero_eq_aeval_zero'] at e1
    rwa [(algebraMap k L).injective e1]
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((mY y).2 hy))

theorem secondEndomorphismFact_holds : B2 := by
  classical
  intro hB K _ _ g hg hs hg0
  haveI : CharZero (RatFunc K) := algebraRat.charZero _
  have hi := IsFractionRing.injective K[X] (RatFunc K)
  have hg1 : 0 < (g.map (algebraMap K[X] (RatFunc K))).natDegree := by rwa [hg.natDegree_map]
  obtain ⟨η, F, Z', η0, h1, h2, h3, h4, h5⟩ := exists_critical_values_mem_of_inv_shift hB _ hs hg1
  set φ := algebraMap K[X] (RatFunc K) with hφ
  set w := F.eval (-φ η)⁻¹ with hw
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert w Z')
  rw [Finset.mem_insert, not_or] at hb
  set S := insert b Z' with hS
  have hwS : w ∉ S := by
    rw [hS, Finset.mem_insert, not_or]; exact ⟨fun h => hb.1 h.symm, h3⟩
  have ck := criticalPointsDivisibility_reflect_comp (L := AlgebraicClosure (RatFunc K)) (T := S) (g.map φ) F (φ η) Subtype.val
    (hg.map _) hg1 ((map_ne_zero_iff _ hi).2 η0) h1 h2 (by
      rintro (_ | a) (_ | c) h
      · rfl
      · exact (hwS ((show w = c.1 from h) ▸ c.2)).elim
      · exact (hwS ((show a.1 = w from h) ▸ a.2)).elim
      · exact congrArg some (Subtype.ext h))
    ⟨⟨_, Finset.mem_insert_of_mem h4⟩, rfl⟩ (fun y hy => by
      obtain ⟨ζ, hζ, e⟩ := h5 y hy
      exact ⟨⟨ζ, Finset.mem_insert_of_mem hζ⟩, e⟩)
  obtain ⟨d1, A, d0, eA⟩ := exists_clear_denominator_ratFunc_polynomial ((reflect F.natDegree F).comp (g.map φ - C (φ η)))
  obtain ⟨⟨d2, hd2⟩, hZ⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X])
    (fun o : Option S => o.elim w Subtype.val)
  choose Y hY using hZ
  have ck2 := ck.scale (φ (d1 * d2))
    ((map_ne_zero_iff _ hi).2 (mul_ne_zero d0 (nonZeroDivisors.ne_zero hd2)))
  have hm : (g - C η).Monic := hg.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 hg0))
  have eY : ∀ o, φ (d1 * Y o) = φ (d1 * d2) * o.elim w Subtype.val := fun o => by
    rw [map_mul, map_mul, hY o, Algebra.smul_def, mul_assoc]
  obtain ⟨Δ, hΔ⟩ := exists_certificate_of_ratFunc_divisibility g (C d2 * A) ((g - C η) ^ F.natDegree)
    (fun t : S => d1 * Y (some t)) (d1 * Y none) hg (hm.pow _)
    (by rw [hm.natDegree_pow, natDegree_sub_C]; positivity) hs (by
      convert ck2 using 1
      · rw [Polynomial.map_mul, eA, map_C, map_mul, map_mul]; ring
      · simp [hφ]
      · funext t; exact eY (some t)
      · exact eY none)
  refine ⟨S, inferInstance, ⟨⟨⟨b, Finset.mem_insert_self _ _⟩, ⟨_, Finset.mem_insert_of_mem h4⟩,
    fun h => hb.2 ((show b = F.coeff 0 from congrArg Subtype.val h) ▸ h4)⟩⟩, _, _, _, _, _, hΔ⟩

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
