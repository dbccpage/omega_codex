import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part16
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.IntegralClosure.SumOfRiemannRochSpaces

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial ProPGrothendieck.CurveTowers.F AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
section
variable {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K] {E : Type} [Field E] [Algebra (RatFunc K) E] [FiniteDimensional (RatFunc K) E] [Algebra K E] [IsScalarTower K (RatFunc K) E]
theorem d1_bd {I : Type} (o : I → ℤ) (h : (Function.support o).Finite) : ∃ N : ℕ, ∀ V, -(N : ℤ) ≤ o V := by
  refine ⟨h.toFinset.sup fun V => (o V).natAbs, fun V => ?_⟩
  by_cases e : o V = 0
  · omega
  · have := Finset.le_sup (f := fun V => (o V).natAbs) (h.mem_toFinset.2 e)
    omega
theorem d1_ch0 {y : E} (o : Place K E → ℤ) (h : (Function.support o).Finite) (h' : ∀ V : Place K E, y⁻¹ ∈ V.1 → 0 ≤ o V) :
    ∃ N : ℕ, ∀ V : Place K E, y ∈ V.1 → 0 ≤ ord V (y ^ N) + o V := by
  obtain ⟨N, hN⟩ := d1_bd o h
  refine ⟨N, fun V hV => ?_⟩
  have h1 := h' V
  have h2 := hN V
  rw [mem_iff_ord, ord_inv] at h1
  rw [mem_iff_ord] at hV
  rw [ord_pow]
  rcases hV.lt_or_eq with l | l
  · nlinarith
  · rw [← l] at h1 ⊢; simpa using h1
theorem exists_regularFunctionAlong_pow_mul {y a : E} (y0 : y ≠ 0) (h : regularFunctionAlong K y⁻¹ a) : ∃ N : ℕ, regularFunctionAlong K y (y ^ N * a) := by
  by_cases a0 : a = 0
  · exact ⟨0, fun V _ => by rw [a0, mul_zero]; exact zero_mem _⟩
  obtain ⟨N, hN⟩ := d1_ch0 _ (ord_finite a) fun V hV => (mem_iff_ord V _).1 (h V hV)
  exact ⟨N, fun V hV => by rw [mem_iff_ord, ord_mul V (pow_ne_zero _ y0) a0]; exact hN V hV⟩
theorem exists_pow_mul_regularForm {y a : E} (y0 : y ≠ 0) (h : regularFormAlong K y⁻¹ a) : ∃ N : ℕ, regularFormAlong K y (y ^ N * a) := by
  by_cases a0 : a = 0
  · exact ⟨0, fun V _ => by rw [a0, mul_zero, ordw_zero_eq_zero]⟩
  obtain ⟨N, hN⟩ := d1_ch0 _ (finite_support_ordw a) h
  exact ⟨N, fun V hV => by rw [ordw_mul_eq_ord_add_ordw V (pow_ne_zero _ y0) a0]; exact hN V hV⟩
theorem regularFormAlong_mul {y a f : E} (h : regularFunctionAlong K y a) (h' : regularFormAlong K y f) : regularFormAlong K y (a * f) := fun V hV => by
  by_cases e : a * f = 0
  · rw [e, ordw_zero_eq_zero]
  · rw [ordw_mul_eq_ord_add_ordw V (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)]
    exact add_nonneg ((mem_iff_ord V _).1 (h V hV)) (h' V hV)
theorem regularFormAlong_add {y f g : E} (h : regularFormAlong K y f) (h' : regularFormAlong K y g) : regularFormAlong K y (f + g) := fun V hV =>
  (le_ordw_add_or_add_eq_zero V (.inr (h V hV)) (.inr (h' V hV))).elim (fun e => by rw [e, ordw_zero_eq_zero]) id
theorem regularFormAlong_sub {y f g : E} (h : regularFormAlong K y f) (h' : regularFormAlong K y g) : regularFormAlong K y (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_mul]; exact regularFormAlong_add h (regularFormAlong_mul (fun V _ => neg_mem (one_mem _)) h')
theorem exists_sum_smul_eq_add_regularFunctionAlong {n : ℕ} (hn : n = gen K E + 1) (a : Fin n → E) (ha : ∀ i, ∃ k : ℕ, regularFunctionAlong K (d1x K E) (d1x K E ^ k * a i)) :
    ∃ c : Fin n → K, c ≠ 0 ∧ ∃ b b', regularFunctionAlong K (d1x K E) b ∧ regularFunctionAlong K (d1x K E)⁻¹ b' ∧ ∑ i, c i • a i = b + b' := by
  classical
  set x := d1x K E with hx
  have x0 : x ≠ 0 := d1_x0
  choose N hN using fun i => d1_bd _ (ord_finite (k := K) (a i))
  set m : ℕ := 2 * gen K E + ∑ i, N i with hm
  set D : Dv K E := (m : ℤ) • poleDivisor₆ K x with hD
  set D' : Dv K E := (m : ℤ) • poleDivisor₆ K x⁻¹ with hD'
  have e1 : ∀ V, D V = m * max 0 (-ord V x) := fun V => rfl
  have e2 : ∀ V, D' V = m * max 0 (ord V x) := fun V => by rw [← neg_neg (ord V x), ← ord_inv]; rfl
  have m0 : (0 : ℤ) ≤ m := by positivity
  have inf : D ⊓ D' = 0 := by
    ext V; rw [Finsupp.inf_apply, e1, e2, ← mul_min_of_nonneg _ _ m0, show min (max 0 (-ord V x)) (max 0 (ord V x)) = 0 by omega]; simp
  have dg : (m : ℤ) ≤ deg (D + D') := by
    obtain ⟨V, hV⟩ := d1_pole (K := K) (E := E) (.inl rfl)
    rw [mem_iff_ord, ← hx] at hV
    rw [← deg_single V (m : ℤ)]
    refine deg_mono (Finsupp.le_def.2 fun W => ?_)
    rw [Finsupp.add_apply, e1, e2, ← mul_add, Finsupp.single_apply]
    split_ifs with e
    · subst e; exact le_mul_of_one_le_right m0 (by omega)
    · exact mul_nonneg m0 (by omega)
  have mem : ∀ i, a i ∈ RiemannRochSubspace₄ (D + D') := fun i => by
    rw [mem_riemannRochSpace_iff₆, or_iff_not_imp_left]
    intro a0 V
    rw [Finsupp.add_apply, e1, e2, ← mul_add]
    by_cases o : ord V x = 0
    · obtain ⟨k, hk⟩ := ha i
      have := hk V ((mem_iff_ord V _).2 o.ge)
      rw [mem_iff_ord, ord_mul V (pow_ne_zero _ x0) a0, ord_pow, o] at this
      simpa [o] using this
    · have h1 := hN i V
      have h2 : N i ≤ m := (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
      have h3 : 1 ≤ max 0 (-ord V x) + max 0 (ord V x) := by omega
      have h4 : (N i : ℤ) ≤ m := by exact_mod_cast h2
      nlinarith
  have l1 : D ≤ D + D' := le_add_of_nonneg_right (Finsupp.le_def.2 fun V => by rw [e2]; exact mul_nonneg m0 (le_max_left _ _))
  have l2 : D' ≤ D + D' := le_add_of_nonneg_left (Finsupp.le_def.2 fun V => by rw [e1]; exact mul_nonneg m0 (le_max_left _ _))
  have := riemannRochSpace_finiteDimensional D
  have := riemannRochSpace_finiteDimensional D'
  have := riemannRochSpace_finiteDimensional (D + D')
  obtain ⟨c, hc, c0⟩ : ∃ c : Fin n → K, ∑ i, c i • a i ∈ RiemannRochSubspace₄ D ⊔ RiemannRochSubspace₄ D' ∧ c ≠ 0 := by
    by_contra! h
    have li : LinearIndependent K a := Fintype.linearIndependent_iff.2 fun c e => congrFun (h c (e ▸ zero_mem _))
    have f1 := finrank_span_eq_card li
    have := FiniteDimensional.span_of_finite K (Set.finite_range a)
    have f2 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (Set.range a)) (RiemannRochSubspace₄ D ⊔ RiemannRochSubspace₄ D')
    have f3 : Submodule.span K (Set.range a) ⊓ (RiemannRochSubspace₄ D ⊔ RiemannRochSubspace₄ D') = ⊥ := (Submodule.eq_bot_iff _).2 fun z hz => by
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hz.1
      simp [h c hz.2]
    have f4 := Submodule.finrank_mono (show Submodule.span K (Set.range a) ⊔ (RiemannRochSubspace₄ D ⊔ RiemannRochSubspace₄ D') ≤ RiemannRochSubspace₄ (D + D') from
      sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 mem)) (sup_le (riemannRochSpace_mono₁₁ l1) (riemannRochSpace_mono₁₁ l2)))
    have f5 := Submodule.finrank_sup_add_finrank_inf_eq (RiemannRochSubspace₄ D) (RiemannRochSubspace₄ D')
    rw [riemannRochSpace_inf, inf, ← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace, dim_riemannRoch_zero] at f5
    rw [f3, finrank_bot, f1, Fintype.card_fin] at f2
    have f6 := riemann_roch₂ D
    have f7 := riemann_roch₂ D'
    have f8 := (riemann_roch_of_large_deg (D := D + D') (by omega)).2
    rw [deg_add] at f8
    rw [← dim_eq_finrank_riemannRochSpace] at f4
    omega
  obtain ⟨b, hb, b', hb', e⟩ := Submodule.mem_sup.1 hc
  refine ⟨c, c0, b, b', fun V hV => ?_, fun V hV => ?_, e.symm⟩
  · rcases (mem_riemannRochSpace_iff₆ _ _).1 hb with h | h
    · rw [h]; exact zero_mem _
    · rw [mem_iff_ord] at hV ⊢
      have := h V
      rwa [e1, max_eq_left (by omega), mul_zero, neg_zero] at this
  · rcases (mem_riemannRochSpace_iff₆ _ _).1 hb' with h | h
    · rw [h]; exact zero_mem _
    · rw [mem_iff_ord] at hV ⊢
      rw [ord_inv] at hV
      have := h V
      rwa [e2, max_eq_left (by omega), mul_zero, neg_zero] at this
theorem d1_den (u : E) : ∃ q : K[X], q ≠ 0 ∧ regularFunctionAlong K (d1x K E) (aeval (d1x K E) q * u) := by
  obtain ⟨b, hb⟩ := exists_integral_basis_regularOffInfinity (k := K) (F := E)
  refine ⟨∏ i, (b.repr u i).denom, Finset.prod_ne_zero_iff.2 fun i _ => RatFunc.denom_ne_zero _, fun V hV => (hb _).2 (fun i => ?_) V (not_lt.2 ((V.1.valuation_le_one_iff _).2 hV))⟩
  rw [← algebraMap_ratFunc_eq_aeval, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc]
  refine ⟨(∏ j ∈ Finset.univ.erase i, (b.repr u j).denom) * (b.repr u i).num, ?_⟩
  rw [map_mul]; congr 1
  nth_rewrite 2 [← (b.repr u i).num_div_denom]
  exact mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
variable (K) in
def residueSumOverZero : E →ₗ[K] K where
  toFun f := res (X - C 0) (Algebra.trace (RatFunc K) E f)
  map_add' f g := by rw [map_add, principal_res_add (monic_X_sub_C _) (irreducible_X_sub_C _)]
  map_smul' c f := by rw [LinearMap.map_smul_of_tower, principal_res_smul (monic_X_sub_C _) (irreducible_X_sub_C _)]; rfl
theorem residueSumOverZero_eq_zero_of_regularFormAlong {y f : E} (hy : y = d1x K E ∨ y = (d1x K E)⁻¹) (h : regularFormAlong K y f) : residueSumOverZero K f = 0 := by
  have e : ∀ V : Place K E, LiesOver V (X - C 0) ↔ V.1.valuation (d1x K E) < 1 := fun V => by rw [LiesOver, map_zero, sub_zero, RatFunc.algebraMap_X]
  refine (sum_placeResidue_liesOver (monic_X_sub_C _) (irreducible_X_sub_C _) f).symm.trans ?_
  rcases hy with rfl | rfl
  · exact Finset.sum_eq_zero fun V hV => resF_eq_zero_of_ordw_nonneg V (h V ((V.1.valuation_le_one_iff _).1 ((e V).1 (by rwa [Set.Finite.mem_toFinset] at hV)).le))
  · refine (finsum_eq_sum_of_support_subset _ fun V hV => ?_).symm.trans (finsum_placeResidue_eq_zero (k := K) f)
    rw [Set.Finite.coe_toFinset]
    refine (e V).2 (not_le.1 fun l => hV (resF_eq_zero_of_ordw_nonneg V (h V ?_)))
    rw [← V.1.valuation_le_one_iff, map_inv₀]; exact inv_le_one_of_one_le₀ l
theorem d1_lq {f : E} (h : regularFormAlong K (d1x K E) f) : ∃ Q : K[X], Algebra.trace (RatFunc K) E f = algebraMap _ _ Q ∧ ∀ j, residueSumOverZero K (f / d1x K E ^ (j + 1)) = Q.coeff j := by
  set r := Algebra.trace (RatFunc K) E f with hr
  have d : r.denom = 1 := by
    rw [← r.monic_denom.degree_le_zero_iff_eq_one]
    by_contra! l
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ l.ne'
    obtain ⟨V, h1, h2⟩ := (trB f α).2 ⟨1, fun V _ => one_mem _, by rw [one_mul]; exact dvd_iff_isRoot.2 hα⟩
    exact absurd (h V ((V.1.valuation_le_one_iff _).1 (not_lt.1 (places_not_infty_of_liesOver V (monic_X_sub_C _) (irreducible_X_sub_C _) h1)))) (not_le.2 h2)
  have e : r = algebraMap _ _ r.num := by nth_rewrite 1 [← r.num_div_denom]; rw [d, map_one, div_one]
  refine ⟨r.num, e, fun j => ?_⟩
  have := res_X_sub_C_div_pow_thm 0 r.num (Nat.le_add_left 1 j)
  rw [← taylor_coeff, taylor_zero, Nat.add_sub_cancel, ← e] at this
  rw [← this]
  refine congrArg (res _) ?_
  rw [div_eq_inv_mul, ← map_pow, ← map_inv₀, ← Algebra.smul_def, map_smul, ← hr, map_zero, sub_zero, map_pow, RatFunc.algebraMap_X, div_eq_inv_mul, smul_eq_mul]
variable {w : AbsoluteValue E ℝ} (H : d1H K w)
include H
theorem d1_p2 {n : ℕ} (hn : n = gen K E + 1) (a : Fin n → E) (ha : ∀ i, ∃ k : ℕ, regularFunctionAlong K (d1x K E) (d1x K E ^ k * a i)) (h1 : ∀ i, w (a i) ≤ 1) :
    ∃ (c : Fin n → K) (j : _), ‖c j‖ = 1 ∧ (∀ i, ‖c i‖ ≤ 1) ∧ ∃ b b', regularFunctionAlong K (d1x K E) b ∧ regularFunctionAlong K (d1x K E)⁻¹ b' ∧ w b ≤ 1 ∧ w b' ≤ 1 ∧ ∑ i, c i • a i = b + b' := by
  obtain ⟨c, c0, b, b', hb, hb', e⟩ := exists_sum_smul_eq_add_regularFunctionAlong hn a ha
  obtain ⟨i, hi⟩ := Function.ne_iff.1 c0
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) ⟨i, Finset.mem_univ _⟩
  have p : 0 < ‖c j‖ := (norm_pos_iff.2 hi).trans_le (hj i (Finset.mem_univ _))
  have l : ∀ i, ‖(c j)⁻¹ * c i‖ ≤ 1 := fun i => by rw [norm_mul, norm_inv, inv_mul_le_one₀ p]; exact hj i (Finset.mem_univ _)
  have e2 : ∑ i, ((c j)⁻¹ * c i) • a i = (c j)⁻¹ • b + (c j)⁻¹ • b' := by rw [← smul_add, ← e, Finset.smul_sum]; simp only [mul_smul]
  have l2 : w ((c j)⁻¹ • b + (c j)⁻¹ • b') ≤ 1 := e2 ▸ st_sum H.na _ _ zero_le_one fun i _ => by rw [d1_smul H.hc]; exact mul_le_one₀ (l i) (w.nonneg _) (h1 i)
  obtain ⟨γ, hγ⟩ := exists_abv_sub_algebraMap_le_one H (regularFunctionAlong_smul _ hb) (regularFunctionAlong_smul _ hb') l2
  refine ⟨_, j, by rw [inv_mul_cancel₀ (norm_pos_iff.1 p), norm_one], l, _, (c j)⁻¹ • b' + algebraMap K E γ, fun V hV => sub_mem (regularFunctionAlong_smul _ hb V hV) (V.2.1 γ),
    fun V hV => add_mem (regularFunctionAlong_smul _ hb' V hV) (V.2.1 γ), hγ, ?_, by rw [e2]; ring⟩
  have := (s0_sub H.na _ _).trans (max_le l2 hγ)
  rwa [show ∀ a b c : E, a + b - (a - c) = b + c by intros; ring] at this
theorem exists_regularFunctionAlong_smul_abv_eq_one {u : E} (u0 : u ≠ 0) : ∃ r : RatFunc K, regularFunctionAlong K (d1x K E) (r • u) ∧ w (r • u) = 1 := by
  obtain ⟨q, q0, hq⟩ := d1_den (K := K) u
  obtain ⟨c, hc⟩ := H.vg (aeval (d1x K E) q * u)
  have e : (c⁻¹ • algebraMap K[X] (RatFunc K) q) • u = c⁻¹ • (aeval (d1x K E) q * u) := by rw [smul_assoc, ← algebraMap_ratFunc_eq_aeval, ← Algebra.smul_def]
  refine ⟨c⁻¹ • algebraMap _ _ q, e ▸ regularFunctionAlong_smul _ hq, ?_⟩
  rw [e, d1_smul H.hc, norm_inv, ← hc, inv_mul_cancel₀]
  rw [← algebraMap_ratFunc_eq_aeval]
  exact (w.pos (mul_ne_zero ((_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero q0)) u0)).ne'
theorem d1_tr (u : E) (h : w u ≤ 1) : w (algebraMap _ E (Algebra.trace (RatFunc K) E u)) ≤ 1 := by
  by_cases u0 : u = 0
  · simp [u0]
  obtain ⟨r, h1, h2⟩ := exists_regularFunctionAlong_smul_abv_eq_one H u0
  let S := (normValuationSubring H.na).comap (algebraMap (RatFunc K) E)
  have i1 : IsIntegral S.toSubring (r • u) := isIntegral_of_forall_valuationSubring_mem fun W hW => H.sat _ (.inl rfl) _ h1 h2.le W
    (fun c l => by
      have := hW ⟨algebraMap K _ c, (show w _ ≤ 1 by rwa [← IsScalarTower.algebraMap_apply, H.hc])⟩
      rw [IsScalarTower.algebraMap_apply K (RatFunc K) E]; exact this) (hW ⟨_, H.x1⟩)
  have i2 : w (algebraMap _ E (Algebra.trace (RatFunc K) E (r • u))) ≤ 1 := mem_valuationSubring_of_isIntegral₆ (Algebra.isIntegral_trace (L := RatFunc K) i1) S fun r => r.2
  rw [map_smul, smul_eq_mul, map_mul, map_mul] at i2
  rw [Algebra.smul_def, map_mul] at h2
  have := w.nonneg u
  have := w.nonneg (algebraMap _ E (Algebra.trace (RatFunc K) E u))
  have := w.nonneg (algebraMap _ E r)
  nlinarith
theorem d1_p1 {n : ℕ} (hn : n = gen K E + 1) (ω ω' : Fin n → E) (r1 : ∀ i, regularFormAlong K (d1x K E) (ω i)) (r2 : ∀ i, regularFormAlong K (d1x K E)⁻¹ (ω' i)) (h1 : ∀ i, w (ω i) ≤ 1)
    (h2 : ∀ i, w (ω i - ω' i) < 1) (h3 : ∀ (c : Fin n → K) i, ‖c i‖ ≤ w (∑ j, c j • ω j)) : False := by
  subst hn
  set x := d1x K E with hx
  have x0 : x ≠ 0 := d1_x0
  have wx : w x = 1 := abv_coordinate_eq_one H
  have rx : ∀ N : ℕ, regularFunctionAlong K x (x ^ N) := fun N V h => pow_mem h N
  let T : E → ℝ := fun u => w (algebraMap _ E (Algebra.trace (RatFunc K) E u))
  have Ts : ∀ (r : RatFunc K) u, T (r • u) = w (algebraMap _ E r) * T u := fun r u => by simp only [T]; rw [map_smul, smul_eq_mul, map_mul, map_mul]
  have bd : BddAbove (T '' {u | w u ≤ 1}) := ⟨1, by rintro _ ⟨u, h, rfl⟩; exact d1_tr H u h⟩
  set ρ := sSup (T '' {u | w u ≤ 1}) with hρ
  have k1 : ∀ u, T u ≤ ρ * w u := fun u => by
    by_cases u0 : u = 0
    · simp [T, u0]
    obtain ⟨r, -, e⟩ := exists_regularFunctionAlong_smul_abv_eq_one H u0
    have := le_csSup bd ⟨_, e.le, rfl⟩
    rw [Ts, ← hρ] at this
    rw [Algebra.smul_def, map_mul] at e
    have := mul_le_mul_of_nonneg_right this (w.nonneg u)
    rwa [mul_right_comm, e, one_mul] at this
  have r0 : 0 < ρ := by
    have := k1 (algebraMap (RatFunc K) E 1)
    simp only [T] at this
    rw [Algebra.trace_algebraMap, map_one, map_one, mul_one, nsmul_one] at this
    exact (w.pos ((_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 Module.finrank_pos.ne'))).trans_le this
  have k2 : ∀ f (N : ℕ), regularFormAlong K x (x ^ N * f) → ‖residueSumOverZero K f‖ ≤ ρ * w f := fun f N h => by
    obtain ⟨Q, e, hQ⟩ := d1_lq (regularFormAlong_mul (rx 1) h)
    have := hQ N
    rw [← hx, ← mul_assoc, ← pow_add, add_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ x0)] at this
    rw [this]
    refine (norm_coeff_le_aeval H.na H.hc H.x1 H.x2 Q N).trans ?_
    rw [← algebraMap_ratFunc_eq_aeval, ← e]
    exact (k1 _).trans_eq (by simp [wx])
  obtain ⟨i0, -, hε⟩ := Finset.exists_max_image Finset.univ (fun i => w (ω i - ω' i)) Finset.univ_nonempty
  refine d1_lin H.na H.hc (A := {a : E // (∃ k : ℕ, regularFunctionAlong K x (x ^ k * a)) ∧ w a ≤ 1}) r0 (w.nonneg _) (h2 i0) _ (fun a i => residueSumOverZero K (a.1 * ω i)) (fun a i => ?_) (fun r hr d i => ?_) fun a => ?_
  · obtain ⟨a, ⟨k, hk⟩, ha⟩ := a
    exact (k2 _ k (by rw [← mul_assoc]; exact regularFormAlong_mul hk (r1 i))).trans (mul_le_of_le_one_right r0.le (st_mul ha (h1 i)))
  · set f := ∑ j, d j • ω j with hf
    have e : ∀ a : E, ∑ j, d j * residueSumOverZero K (a * ω j) = residueSumOverZero K (a * f) := fun a => by simp [hf, Finset.mul_sum]
    simp only [e]
    have rf : regularFormAlong K x f := Finset.sum_induction _ _ (fun _ _ => regularFormAlong_add) (fun V _ => (ordw_zero_eq_zero V).ge) fun j _ => by
      rw [Algebra.smul_def]; exact regularFormAlong_mul (fun V _ => V.2.1 _) (r1 j)
    have l := h3 d i
    rw [← hf] at l
    by_cases z : r * ‖d i‖ ≤ 0
    · exact ⟨⟨0, ⟨0, fun V _ => by rw [mul_zero]; exact zero_mem _⟩, by simp⟩, z.trans (norm_nonneg _)⟩
    have z1 : 0 < r := not_le.1 fun g => z (mul_nonpos_of_nonpos_of_nonneg g (norm_nonneg _))
    have f0 : f ≠ 0 := fun g => z (by rw [g, map_zero] at l; exact mul_nonpos_of_nonneg_of_nonpos z1.le l)
    obtain ⟨_, ⟨u, hu, rfl⟩, hT⟩ := exists_lt_of_lt_csSup (s := T '' {u | w u ≤ 1}) ⟨_, 0, (by simp), rfl⟩ hr
    have u0 : u ≠ 0 := by rintro rfl; simp [T] at hT; linarith
    obtain ⟨s, s1, s2⟩ := exists_regularFunctionAlong_smul_abv_eq_one H (div_ne_zero u0 f0)
    obtain ⟨Q, e, hQ⟩ := d1_lq (regularFormAlong_mul s1 rf)
    obtain ⟨j, hj⟩ := exists_val_aeval_le_norm_coeff H.na H.hc H.x1 Q
    refine ⟨⟨s • (u / f) / x ^ (j + 1), ⟨j + 1, by rwa [mul_div_cancel₀ _ (pow_ne_zero _ x0)]⟩, by simp [wx, s2]⟩, ?_⟩
    rw [Subtype.coe_mk, div_mul_eq_mul_div, hQ j]
    refine le_trans ?_ hj
    rw [← algebraMap_ratFunc_eq_aeval, ← e, smul_mul_assoc, div_mul_cancel₀ _ f0]
    refine le_trans ?_ (Ts s u).ge
    rw [Algebra.smul_def, map_mul, map_div₀, ← mul_div_assoc, div_eq_one_iff_eq (w.pos f0).ne'] at s2
    rw [mul_comm]
    exact mul_le_mul (l.trans (s2.ge.trans (mul_le_of_le_one_right (w.nonneg _) hu))) hT.le z1.le (w.nonneg _)
  · obtain ⟨c, j, hj, -, b, b', hb, hb', -, wb, e⟩ := d1_p2 H rfl (fun l => (a l).1) (fun l => (a l).2.1) fun l => (a l).2.2
    refine ⟨c, j, hj, fun i => ?_⟩
    have e2 : ∑ l, c l * residueSumOverZero K ((a l).1 * ω i) = residueSumOverZero K (b * ω i) + residueSumOverZero K (b' * ω' i) + residueSumOverZero K (b' * (ω i - ω' i)) := by
      rw [← map_add, ← map_add, show b * ω i + b' * ω' i + b' * (ω i - ω' i) = (b + b') * ω i by ring, ← e]; simp [Finset.sum_mul]
    rw [e2, residueSumOverZero_eq_zero_of_regularFormAlong (.inl rfl) (regularFormAlong_mul hb (r1 i)), residueSumOverZero_eq_zero_of_regularFormAlong (.inr rfl) (regularFormAlong_mul hb' (r2 i)), zero_add, zero_add]
    obtain ⟨N, hN⟩ := exists_regularFunctionAlong_pow_mul x0 hb'
    obtain ⟨N', hN'⟩ := exists_pow_mul_regularForm x0 (r2 i)
    refine (k2 _ (N + N') ?_).trans (mul_le_mul_of_nonneg_left (st_mul wb (hε i (Finset.mem_univ _))) r0.le)
    rw [pow_add, mul_mul_mul_comm, mul_sub]
    exact regularFormAlong_mul hN (regularFormAlong_sub (regularFormAlong_mul (rx _) (r1 i)) hN')
end
end ProPGrothendieck.CurveTowers.G
