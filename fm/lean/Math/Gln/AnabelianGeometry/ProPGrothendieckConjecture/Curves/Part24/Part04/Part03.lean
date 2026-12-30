import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.M ProPGrothendieck.CurveTowers.W
open AbsoluteGrothendieck.L0 (Qb)
def V5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (g : ℕ) (f : (unitBallValuationSubring₂ p)[X]) (x w s : F) L, p ≠ 2 → g ≠ 0 → f.IsMonicOfDegree (2 * g + 1) → IsOrdinaryHyperellipticPolynomial g f → Transcendental (Qb p) x → Algebra.IsAlgebraic (Qb p)⟮x⟯ F →
  w ^ 2 = aeval x (f.map (unitBallValuationSubring₂ p).subtype) → L = (Qb p)⟮x, w⟯ → s = w * x⁻¹ ^ (g + 1) → ∃ (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) ∧ D x = 1 ∧ Gd v D L x ∧ G.HasNoExactRegularForm v D L ∧
    ReducesToRegularForm v D L w⁻¹ ∧ (∀ N : Subfield (Qb p), (∀ i, (f.coeff i).1 ∈ N) → ∀ z ∈ N⟮x, w⟯, ∃ c ∈ N, v z = ‖c‖) ∧ ∃ W, (x ∉ W ∧ ∀ W', IsSpecialFibrePoint₂ p v W' → x ∉ W' → ModelLocalRing L x W' = ModelLocalRing L x W) ∧ IsSpecialFibrePoint₂ p v W ∧ s ∈ ModelLocalRing L x W ∧ IsParameterAt L W s ∧ IsCanonicalMapRamifiedAt v D L W s ∧ W.valuation (w⁻¹ / D s) = W.valuation s ^ (2 * g - 2)
theorem v5_holds : V5 := by
  rintro p hp F _ _ g f x w _ _ p2 g0 mo hq t al e rfl rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero g0
  obtain ⟨v, hv, hc, v1, v2⟩ := cm_abs t al
  obtain ⟨D, d1⟩ := PadicSimpsonCocycles.exists_derivation_apply_eq_one₂ t al
  obtain ⟨k, κ, _, _, _, _, _, _, _, _, _, Γ, S⟩ := cm_res hv hc
  obtain ⟨x', hx⟩ := S.ex v1.le
  have x0 : x ≠ 0 := fun o => t (o ▸ isAlgebraic_zero)
  have t' : Transcendental k x' := transcendental_iff.2 ((map_surjective _ S.rs).forall.2 fun g o => Polynomial.ext fun i => (algebraMap k κ).injective (by
    have := v2 (g.map (algebraMap _ _)) (by rw [aeval_map_algebraMap]; exact (S.z (cm_ev k hx g)).1 o) i
    rw [coeff_map, ← hc] at this
    rw [coeff_map, ← IsScalarTower.algebraMap_apply, coeff_zero, map_zero]
    exact (S.z (cm_c (g.coeff i))).2 this))
  have two : (2 : k) ≠ 0 := fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff k p 2).1 o))
  obtain ⟨s2, -, car⟩ := hq k _ _ S.rs rfl
  have s1 := (separable_and_eval_zero_ne_zero_of_ordinaryHyperelliptic mo.2 hq).1
  have mm : ∀ {A : Type} [Field A] (φ : unitBallValuationSubring₂ p →+* A), (f.map φ).IsMonicOfDegree (2 * (n + 1) + 1) := fun φ => ⟨(mo.2.natDegree_map φ).trans mo.1, mo.2.map φ⟩
  have nu : ∀ {A : Type} [Field A] (φ : unitBallValuationSubring₂ p →+* A), ¬ IsUnit (f.map φ) := fun φ => not_isUnit_of_natDegree_pos _ ((mm φ).1 ▸ Nat.succ_pos _)
  have mk : ∀ {y w y' w'} {f : (unitBallValuationSubring₂ p)[X]} {g : (Qb p)[X]} {g' : k[X]}, (y, y') ∈ Γ → (w, w') ∈ Γ → w ^ 2 = aeval y f → Transcendental (Qb p) y → Transcendental k y' → g = f.map (algebraMap _ _) → g' = f.map (algebraMap _ _) →
      Squarefree g ∧ ¬ IsUnit g → Squarefree g' ∧ ¬ IsUnit g' → cmC k v Γ y w f y' w' := by
    rintro y w y' w' f _ _ a b c d d' rfl rfl g g'
    exact ⟨S, a, b, c, ⟨d, by rwa [aeval_map_algebraMap], g.1, g.2, two_ne_zero⟩, d', (cm_eq S (pow_mem_reductionGraph b 2) (cm_ev k a f)).2 (by simp [← c]), g'.1, g'.2, two⟩
  replace e : w ^ 2 = aeval x f := e.trans (aeval_map_algebraMap (Qb p) x f)
  obtain ⟨w', hw⟩ := S.ex (a := w) ((pow_le_one_iff_of_nonneg (v.nonneg _) two_ne_zero).1 (by rw [← map_pow, e]; exact S.le (cm_ev k hx _)))
  have hi := cm_inv S hx ((cm_one S hx).2 v1)
  have c1 := mk hx hw e t t' rfl rfl ⟨s1.squarefree, nu _⟩ ⟨s2.squarefree, nu _⟩
  have c2 := mk (f := reflect (2 * (n + 1) + 2) f) hi (show (w * x⁻¹ ^ (n + 2), w' * x'⁻¹ ^ (n + 2)) ∈ Γ from mul_mem hw (pow_mem hi _)) (by
      let _ := invertibleOfNonzero x0
      rw [mul_pow, e, aeval_def, ← eval₂_reflect_mul_pow _ x (2 * (n + 1) + 2) f (mo.1.trans_le (Nat.le_succ _)), ← pow_mul, show (n + 2) * 2 = 2 * (n + 1) + 2 by ring, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ x0)]; rfl)
    (fun o => t (IsAlgebraic.inv_iff.1 o)) (fun o => t' (IsAlgebraic.inv_iff.1 o)) (reflect_map _ _ _) (reflect_map _ _ _) (v2_sq (mm _) s1.squarefree) (v2_sq (mm _) s2.squarefree)
  obtain ⟨r, hr⟩ : X ^ 2 ∣ reflect (2 * (n + 1) + 2) f - X := X_pow_dvd_iff.2 fun i l => by
    rw [coeff_sub, coeff_reflect, revAt_le (by omega), sub_eq_zero]
    interval_cases i
    exacts [(coeff_eq_zero_of_natDegree_lt (mo.1.trans_lt (Nat.lt_succ_self _))).trans coeff_X_zero.symm, (mo.1 ▸ mo.2.coeff_natDegree :  f.coeff (2 * (n + 1) + 1) = 1).trans coeff_X_one.symm]
  have eL : (Qb p)⟮x⁻¹, w * x⁻¹ ^ (n + 2)⟯ = (Qb p)⟮x, w⟯ := by
    have a : ∀ a b : F, a ∈ (Qb p)⟮a, b⟯ ∧ b ∈ (Qb p)⟮a, b⟯ := fun a b => ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    refine le_antisymm (adjoin_le_iff.2 (Set.pair_subset (inv_mem (a _ _).1) (mul_mem (a _ _).2 (pow_mem (inv_mem (a _ _).1) _)))) (adjoin_le_iff.2 (Set.pair_subset (inv_mem_iff.1 (a _ _).1) ?_))
    have := mul_mem (a x⁻¹ (w * x⁻¹ ^ (n + 2))).2 (inv_mem (pow_mem (a _ _).1 (n + 2)))
    rwa [mul_inv_cancel_right₀ (by simp [x0])] at this
  have w0 : w ≠ 0 := v.pos_iff.1 (cm_w c1 ▸ one_pos)
  have xL : x ∈ (Qb p)⟮x, w⟯ := subset_adjoin _ _ (by simp)
  have wL : w ∈ (Qb p)⟮x, w⟯ := subset_adjoin _ _ (by simp)
  have sm := isSmoothWithCoordinate_adjoin_two c1 p2 d1
  have rg := fun ξ => exists_polynomial_reduction (ξ := ξ) c1 d1 c2 eL
  have og := v2_or c1 d1 c2 eL car
  have un := fun W s h m u => valuation_mul_deriv_parameter_eq_one (W := W) (s := s) c2 h m (δ := -x ^ 2 • D) (by simp [D.leibniz_inv, d1, x0]) (eL.symm ▸ u)
  have fB : ∀ W s, IsSpecialFibrePoint₂ p v W → x⁻¹ ∈ W → IsParameterAt (Qb p)⟮x, w⟯ W s → W.valuation (w⁻¹ / D s) = W.valuation x⁻¹ ^ n := fun W s h m u => by
    rw [show w⁻¹ / D s = -x⁻¹ ^ n / (w * x⁻¹ ^ (n + 2) * (-x ^ 2 • D) s) by rw [Derivation.smul_apply, smul_eq_mul, pow_add]; field_simp, map_div₀, un W s h m u, div_one, Valuation.map_neg, map_pow]
  obtain ⟨V, k1, k2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (aeval (R := k) x'⁻¹).range.toSubring) (.span {⟨_, X, rfl⟩}) fun o => by
    obtain ⟨⟨_, q, rfl⟩, o⟩ := (Ideal.span_singleton_eq_top.1 o).exists_right_inv
    simpa using congrArg (coeff · 0) (transcendental_iff_injective.1 c2.H'.t ((map_mul _ X q).trans ((congrArg Subtype.val o).trans (map_one _).symm)))
  replace k2 : V.valuation x'⁻¹ < 1 := V.mem_nonunits_iff.1 (k2 ⟨_, Ideal.mem_span_singleton_self _, aeval_X _⟩)
  have k3 : ∀ c, algebraMap k κ c ∈ V := fun c => k1 ⟨C c, aeval_C _ c⟩
  obtain ⟨W, l⟩ := cm_up S V
  have z1 := (cm_lt S l hi).2 k2
  have m := (W.valuation_le_one_iff _).1 z1.le
  have h : IsSpecialFibrePoint₂ p v W := ⟨l.1, fun a o => (l.2 (cm_zero S o)).2 V.zero_mem, (algebraMap_mem_iff_residue_algebraMap_mem c2 l).2 k3, x, v1.le, by simpa [x0] using (valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).1 z1⟩
  have ev : ∀ W, IsSpecialFibrePoint₂ p v W → x ∉ W → x⁻¹ ∈ W ∧ ∀ α β : (unitBallValuationSubring₂ p)[X], W.valuation (aeval x⁻¹ α + aeval x⁻¹ β * (w * x⁻¹ ^ (n + 2))) < 1 ↔ ‖(α.eval 0).1‖ < 1 := fun W h m => ⟨(W.mem_or_inv_mem x).resolve_left m, fun α β => by
    have := valuation_sub_eval_branch_point_lt_one c2.e (μ := 0) (by simp [eq_add_of_sub_eq hr]) W (fun c => h.2.2.1 c c.2) (by simpa using (valuation_lt_one_iff_eq_zero_or_inv_notMem W x⁻¹).2 (.inr (by rwa [inv_inv]))) α β
    exact Iff.trans (b := W.valuation (algebraMap (unitBallValuationSubring₂ p) F (α.eval 0)) < 1) ⟨fun o => by simpa using W.valuation.map_sub_lt o this, fun o => by simpa using W.valuation.map_add_lt this o⟩ (valuation_const_lt_one_iff_norm_lt_one_of_Pt h hc _)⟩
  have uq : ∀ W W', IsSpecialFibrePoint₂ p v W → x ∉ W → IsSpecialFibrePoint₂ p v W' → x ∉ W' → ModelLocalRing (Qb p)⟮x, w⟯ x W ⊆ ModelLocalRing (Qb p)⟮x, w⟯ x W' := by
    rintro W W' h m h' m' a ⟨_, y1, rfl | rfl, b, b1, b2, b3⟩
    · exact (m y1).elim
    have := mem_cmB_of_mem_chart c2 h y1 (eL ▸ b1)
    refine ⟨_, (ev W' h' m').1, .inr rfl, b, b1, ((W'.valuation_le_one_iff b).2 (mem_valuationSubring_of_mem_cmB c2 h' (ev W' h' m').1 this)).eq_of_not_lt fun o => b2.not_lt ?_, b3⟩
    obtain ⟨α, β, rfl⟩ := this
    exact ((ev W h m).2 α β).2 (((ev W' h' m').2 α β).1 o)
  have xW : x ∉ W := by simpa [x0] using (valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).1 z1
  replace uq := fun W' h' m' => (uq W' W h' m' h xW).antisymm (uq W W' h xW h' m')
  clear ev
  have pW := fun q => mem_valuationSubring_of_mem_cmB c2 h m (aeval_mem_hyperellipticRing c2.e q)
  have sB := sqrt_mem_hyperellipticRing c2.e
  have s1 := cm_w c2
  have sq := c2.e
  generalize hs : w * x⁻¹ ^ (n + 2) = s at *
  replace sq : W.valuation x⁻¹ = W.valuation s ^ 2 := by
    rw [← map_pow, sq, eq_add_of_sub_eq' hr, show (X + X ^ 2 * r : (unitBallValuationSubring₂ p)[X]) = X * (1 + X * r) by ring, map_mul, map_add, map_mul, map_one, map_mul, aeval_X, Valuation.map_one_add_of_lt _ (valuation_mul_lt_one_of_lt_one_of_mem z1 (pW r)), mul_one]
  have s2 : W.valuation s < 1 := (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).1 (sq ▸ z1)
  have u : IsParameterAt (Qb p)⟮x, w⟯ W s := ⟨eL ▸ mem_adjoin_of_mem_hyperellipticRing sB, s2, fun a a1 a2 => by
    obtain ⟨b, ⟨c, -, b1, b2⟩, b3⟩ := cm_lc c2 h m (eL ▸ a1) ((W.valuation_le_one_iff a).1 a2.le)
    obtain ⟨α, β, q⟩ := mem_cmB_of_mem_chart c2 h m b2
    have ml : ∀ {a b}, W.valuation a ≤ W.valuation s → b ∈ W → W.valuation (b * a) ≤ W.valuation s := fun i j => by rw [map_mul]; exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 j)).trans i
    have y := W.valuation.map_add_le (ml (sq.trans_le (pow_le_of_le_one zero_le s2.le two_ne_zero)) (pW α.divX)) (ml le_rfl (pW β))
    rw [← divX_mul_X_add α, map_add, map_mul, aeval_X, aeval_C, add_right_comm] at q
    replace b1 : W.valuation (b * c) = W.valuation b := by rw [map_mul, b1, mul_one]
    have := W.valuation.map_sub_lt (b1.trans_lt (by simpa using W.valuation.map_sub_lt a2 (valuation_lt_one_of_abv_lt_one h b3))) (y.trans_lt s2)
    rw [q, add_sub_cancel_left] at this
    simpa using W.valuation.map_add_le (valuation_lt_valuation_of_abv_lt_one h b3 s1).le (b1.ge.trans (q ▸ W.valuation.map_add_le y (valuation_lt_valuation_of_abv_lt_one h ((hc _).trans_lt ((valuation_const_lt_one_iff_norm_lt_one_of_Pt h hc _).1 this)) s1).le))⟩
  have ds := (val_eq_one_and_val_deriv_eq_one_of_Un p2 hv hc sm d1 h u).2
  refine ⟨v, D, hv, hc, d1, ⟨sm, ?_, fun W h a a1 a2 => ?_⟩, og, ⟨inv_mem wL, fun W s h u => (W.valuation_le_one_iff _).1 ((W.mem_or_inv_mem x).elim (fun m => by rw [div_eq_mul_inv, ← mul_inv, map_inv₀, valuation_mul_deriv_parameter_eq_one c1 h m d1 u, inv_one])
    fun m => (fB W s h m u).trans_le (pow_le_one' ((W.valuation_le_one_iff _).2 m) n))⟩, fun N cf z o => (exists_mul_aeval_eq_smul_aeval_add c1 N (fun c : N => c.2) (e.trans (v2_g N cf x).choose_spec) o).imp fun c ⟨a, _, _, _, b⟩ => ⟨a, b.2.2.1⟩,
    W, ⟨xW, uq⟩, h, ⟨_, m, .inr rfl, 1, eL ▸ mem_hasGenericSimpleZeros_of_mem c2 (one_mem _), map_one _, eL ▸ mem_hasGenericSimpleZeros_of_mem c2 (mul_mem sB (one_mem _))⟩, u, fun a b i j => ?_, by rw [fB W s h m u, sq, ← pow_mul]; rfl⟩
  · rintro _ (rfl | rfl) a
    exacts [cm_sat c1, eL ▸ cm_sat c2]
  · rcases W.mem_or_inv_mem x with m | m
    · exact (cm_lc c1 h m a1 a2).imp fun b o => ⟨⟨_, m, .inl rfl, o.1⟩, o.2⟩
    · exact (cm_lc c2 h m (eL ▸ a1) a2).imp fun b o => ⟨⟨_, m, .inr rfl, eL ▸ o.1⟩, o.2⟩
  have s0 : s ≠ 0 := v.pos_iff.1 (s1 ▸ one_pos)
  have D0 : D s ≠ 0 := v.pos_iff.1 (ds ▸ one_pos)
  have ap : ∀ a, ReducesToRegularForm v D (Qb p)⟮x, w⟯ a → ∃ (A : (unitBallValuationSubring₂ p)[X]) (ε : F), a = x ^ n / w * aeval x⁻¹ A + ε ∧ v ε < 1 ∧ v (D ε) < 1 ∧ v a ≤ 1 ∧ v (D a) ≤ 1 := fun a i => by
    have l : v a ≤ 1 := by simpa [ds] using h.1 _ (i.2 W s h u)
    obtain ⟨P, α, o, q⟩ := rg a i l
    obtain ⟨A, rfl⟩ := map_surjective _ S.rs α
    have y : v (a - x ^ n / w * aeval x⁻¹ A) < 1 := by
      rw [div_mul_eq_mul_div, sub_div' w0, map_div₀, cm_w c1, div_one]
      exact (cm_eq S o (cm_mul (pow_mem_reductionGraph hx n) (cm_ev k hi A))).1 (by simpa using q)
    exact ⟨A, _, (add_sub_cancel _ _).symm, y, (cm_der c1 d1 (sub_mem i.1 (mul_mem (div_mem (pow_mem xL n) wL) (eL ▸ mem_adjoin_of_mem_hyperellipticRing (aeval_mem_hyperellipticRing c2.e A))))).2.trans_lt y, l, (cm_der c1 d1 i.1).2.trans l⟩
  obtain ⟨A, ε, a1, a2, a3, a4, a5⟩ := ap a i
  obtain ⟨B, η, b1, b2, b3, b4, b5⟩ := ap b j
  have ml : ∀ {a b}, v a < 1 → v b ≤ 1 → v (a * b) < 1 := fun h k => by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) h k
  have dp : ∀ q : (unitBallValuationSubring₂ p)[X], D (aeval x⁻¹ q) = -x⁻¹ ^ 2 * aeval x⁻¹ (derivative q) := fun q => by
    rw [← cm_dp (δ := -x ^ 2 • D) (by simp [D.leibniz_inv, d1, x0]), Derivation.smul_apply, smul_eq_mul]; field_simp
  have sb : ∀ a b, v a < 1 → v b < 1 → v (a - b) < 1 := fun a b i j => (s0_sub hv a b).trans_lt (max_lt i j)
  convert W.valuation.map_add_lt (show W.valuation (s * aeval x⁻¹ (A * derivative B - B * derivative A) / (s * (-x ^ 2 • D) s) ^ 3) < 1 by rw [map_div₀, map_pow, un W s h m u, one_pow, div_one]; exact valuation_mul_lt_one_of_lt_one_of_mem s2 (pW _))
    (valuation_lt_one_of_abv_lt_one h ((show ∀ c, v (c / D s ^ 3) = v c by simp [ds]) _ |>.trans_lt <| sb _ _ (sb _ _ (et_alt hv (ml a2 b5) (ml b3 a4)) (ml a2 b3.le)) (sb _ _ (et_alt hv (ml b2 a5) (ml a3 b4)) (ml b2 a3.le)))) using 2
  rw [show x ^ n / w = x⁻¹ ^ 2 / s by rw [← hs, pow_add, inv_pow x n]; field_simp] at a1 b1
  generalize hy : x⁻¹ ^ 2 / s = y at a1 b1
  simp only [a1, b1, map_add, map_sub, map_mul, D.leibniz, dp, smul_eq_mul, Derivation.smul_apply]
  generalize D y = y'
  rw [← hy]
  field_simp
  ring
end ProPGrothendieck.CurveTowers.V
