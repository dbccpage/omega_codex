import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.M
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {n : ℕ}
theorem good_ordinary_form_zeros_at_branch_point (p2 : p ≠ 2) (hn : p = n + 2) {x w : F} (t : Transcendental (Qb p) x) (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) (e : w ^ 2 = (x ^ (n + 2) - x) ^ 2 - 4) {μ : unitBallValuationSubring₂ p}
    (r : (cmf (unitBallValuationSubring₂ p) n).eval μ = 0) :
    ∃ (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) ∧ D x = 1 ∧ Gd v D (Qb p)⟮x, w⟯ x ∧ G.HasNoExactRegularForm v D (Qb p)⟮x, w⟯ ∧
      (∀ V V', IsPlaceTrivialOnConstants (Qb p) V → IsPlaceTrivialOnConstants (Qb p) V' → V.valuation (x - algebraMap (Qb p) F μ.1) < 1 → V'.valuation (x - algebraMap (Qb p) F μ.1) < 1 → ∀ z ∈ (Qb p)⟮x, w⟯, z ∈ V → z ∈ V') ∧
      ∃ ξ, ReducesToRegularForm v D (Qb p)⟮x, w⟯ ξ ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → V.valuation (x - algebraMap (Qb p) F μ.1) < 1 → ∀ W s, IsSpecialFibrePoint₂ p v W → IsParameterAt (Qb p)⟮x, w⟯ W s → W.valuation (ξ / D s) < 1 → PlaceLiesInResidueDisc (Qb p)⟮x, w⟯ x W V := by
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
  have s1 := cm_sep n two_ne_zero (pow_sub_sq_ne_four_of_mul_pow_eq_one hn)
  have s2 := cm_sep n two fun a o => by
    have : ((n + 2 : ℕ) : k) = 0 := hn ▸ CharP.cast_eq_zero k p
    push_cast at this
    simp [this] at o
  have mk : ∀ {y w y' w'} {f : (unitBallValuationSubring₂ p)[X]} {g : (Qb p)[X]} {g' : k[X]}, (y, y') ∈ Γ → (w, w') ∈ Γ → w ^ 2 = aeval y f → Transcendental (Qb p) y → Transcendental k y' → g = f.map (algebraMap _ _) → g' = f.map (algebraMap _ _) →
      g.Separable ∧ ¬ IsUnit g → g'.Separable ∧ ¬ IsUnit g' → cmC k v Γ y w f y' w' := by
    rintro y w y' w' f _ _ a b c d d' rfl rfl g g'
    exact ⟨S, a, b, c, ⟨d, by rwa [aeval_map_algebraMap], g.1.squarefree, g.2, two_ne_zero⟩, d', (cm_eq S (pow_mem_reductionGraph b 2) (cm_ev k a f)).2 (by simp [← c]), g'.1.squarefree, g'.2, two⟩
  replace e : w ^ 2 = aeval x (cmf (unitBallValuationSubring₂ p) n) := by simpa [map_ofNat] using e
  obtain ⟨w', hw⟩ := S.ex (a := w) ((pow_le_one_iff_of_nonneg (v.nonneg _) two_ne_zero).1 (by rw [← map_pow, e]; exact S.le (cm_ev k hx _)))
  have hi := cm_inv S hx ((cm_one S hx).2 v1)
  have c1 := mk hx hw e t t' (by simp) (by simp) s1.1 s2.1
  have c2 := mk (f := auxiliaryCurvePolynomial _ n) hi (show (w * x⁻¹ ^ (n + 2), w' * x'⁻¹ ^ (n + 2)) ∈ Γ from mul_mem hw (pow_mem hi _)) (by
      have a3 : x⁻¹ ^ (n + 2) * x ^ (n + 2) = 1 := by rw [← mul_pow, inv_mul_cancel₀ x0, one_pow]
      simp only [mul_pow, e, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
      rw [show 1 - x⁻¹ ^ (n + 1) = x⁻¹ ^ (n + 2) * (x ^ (n + 2) - x) by rw [mul_sub, a3, pow_succ _ (n + 1), inv_mul_cancel_right₀ x0]]; ring)
    (fun o => t (IsAlgebraic.inv_iff.1 o)) (fun o => t' (IsAlgebraic.inv_iff.1 o)) (by simp) (by simp) s1.2 s2.2
  have eL : (Qb p)⟮x⁻¹, w * x⁻¹ ^ (n + 2)⟯ = (Qb p)⟮x, w⟯ := by
    have a : ∀ a b : F, a ∈ (Qb p)⟮a, b⟯ ∧ b ∈ (Qb p)⟮a, b⟯ := fun a b => ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    refine le_antisymm (adjoin_le_iff.2 (Set.pair_subset (inv_mem (a _ _).1) (mul_mem (a _ _).2 (pow_mem (inv_mem (a _ _).1) _)))) (adjoin_le_iff.2 (Set.pair_subset (inv_mem_iff.1 (a _ _).1) ?_))
    have := mul_mem (a x⁻¹ (w * x⁻¹ ^ (n + 2))).2 (inv_mem (pow_mem (a _ _).1 (n + 2)))
    rwa [mul_inv_cancel_right₀ (by simp [x0])] at this
  have w0 : w ≠ 0 := v.pos_iff.1 (cm_w c1 ▸ one_pos)
  have xL : x ∈ (Qb p)⟮x, w⟯ := subset_adjoin _ _ (by simp)
  have wL : w ∈ (Qb p)⟮x, w⟯ := subset_adjoin _ _ (by simp)
  have c4 : ((4 : unitBallValuationSubring₂ p) : Qb p) = 4 := map_ofNat (unitBallValuationSubring₂ p).subtype 4
  have rq : (μ.1 ^ (n + 2) - μ.1) ^ 2 = 4 := by
    have := congrArg Subtype.val r
    simpa [sub_eq_zero, c4] using this
  have n2 : ‖(2 : Qb p)‖ = 1 := by
    rw [← hc, map_ofNat]
    exact (cm_one S cm_2).1 (by simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap k κ)).2 two)
  have μ1 : ‖μ.1‖ = 1 := le_antisymm μ.2 (by
    have a := congrArg norm rq
    rw [show μ.1 ^ (n + 2) - μ.1 = μ.1 * (μ ^ (n + 1) - 1 : unitBallValuationSubring₂ p).1 by simp; ring, show (4 : Qb p) = 2 * 2 by norm_num, norm_pow, norm_mul, norm_mul, n2] at a
    have b : ‖(μ ^ (n + 1) - 1 : unitBallValuationSubring₂ p).1‖ ≤ 1 := (μ ^ (n + 1) - 1 : unitBallValuationSubring₂ p).2
    have c := norm_nonneg μ.1
    have d := norm_nonneg (μ ^ (n + 1) - 1 : unitBallValuationSubring₂ p).1
    by_contra lt
    have : ‖μ.1‖ * ‖(μ ^ (n + 1) - 1 : unitBallValuationSubring₂ p).1‖ < 1 := by nlinarith
    nlinarith [mul_nonneg c d])
  have μ0 : μ.1 ≠ 0 := fun o => by simp [o] at μ1
  have a0 : algebraMap (Qb p) F μ.1 ≠ 0 := by simpa using μ0
  let μ' : unitBallValuationSubring₂ p := ⟨μ.1⁻¹, mem_unitBallValuationSubring_iff.2 (by rw [norm_inv, μ1, inv_one])⟩
  have r' : (auxiliaryCurvePolynomial (unitBallValuationSubring₂ p) n).eval μ' = 0 := Subtype.ext (by
    have a3 : μ.1⁻¹ ^ (n + 2) * μ.1 ^ (n + 2) = 1 := by rw [← mul_pow, inv_mul_cancel₀ μ0, one_pow]
    have : (1 - μ.1⁻¹ ^ (n + 1)) ^ 2 - 4 * μ.1⁻¹ ^ (2 * n + 4) = 0 := by
      rw [show 1 - μ.1⁻¹ ^ (n + 1) = μ.1⁻¹ ^ (n + 2) * (μ.1 ^ (n + 2) - μ.1) by rw [mul_sub, a3, pow_succ _ (n + 1), inv_mul_cancel_right₀ μ0], mul_pow, rq]; ring
    simpa [μ', c4] using this)
  have fA : ∀ W s, IsSpecialFibrePoint₂ p v W → IsParameterAt (Qb p)⟮x, w⟯ W s → x ∈ W → W.valuation ((x - algebraMap (Qb p) F μ.1) ^ n / w / D s) = W.valuation (x - algebraMap (Qb p) F μ.1) ^ n := fun W s h u m => by
    rw [div_div, map_div₀, valuation_mul_deriv_parameter_eq_one c1 h m d1 u, div_one, map_pow]
  have fB : ∀ W s, IsSpecialFibrePoint₂ p v W → IsParameterAt (Qb p)⟮x, w⟯ W s → x ∉ W → W.valuation ((x - algebraMap (Qb p) F μ.1) ^ n / w / D s) = 1 := fun W s h u m => by
    have m' : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left m
    have lt : W.valuation x⁻¹ < 1 := (valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).2 (.inr (by rwa [inv_inv]))
    have u2 := valuation_mul_deriv_parameter_eq_one c2 h m' (δ := -x ^ 2 • D) (by simp [D.leibniz_inv, d1, x0]) (eL.symm ▸ u)
    have s0 : D s ≠ 0 := fun o => by simp [o] at u2
    have e1 : (1 - algebraMap (Qb p) F μ.1 * x⁻¹) ^ n = (x - algebraMap (Qb p) F μ.1) ^ n * x⁻¹ ^ n := by rw [← mul_pow]; congr 1; field_simp
    have e2 : (x - algebraMap (Qb p) F μ.1) ^ n / w / D s = -(1 - algebraMap (Qb p) F μ.1 * x⁻¹) ^ n / (w * x⁻¹ ^ (n + 2) * (-x ^ 2 • D) s) := by
      rw [e1, Derivation.smul_apply, smul_eq_mul, pow_add]
      field_simp
    rw [e2, map_div₀, u2, div_one, Valuation.map_neg, map_pow, Valuation.map_one_sub_of_lt, one_pow]
    rw [map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le lt ((W.valuation_le_one_iff _).2 (h.2.2.1 _ μ.2))
  refine ⟨v, D, hv, hc, d1, ⟨isSmoothWithCoordinate_adjoin_pair c1 p2 d1, ?_, fun W h a a1 a2 => ?_⟩, cm_or c1 p2 d1 hn c2 eL, fun V V' a a' b b' z m =>
    mem_valuationSubring_of_over_branch_point c1.H (a := μ.1) (by
      show ((cmf (unitBallValuationSubring₂ p) n).map (algebraMap (unitBallValuationSubring₂ p) (Qb p))).eval (algebraMap (unitBallValuationSubring₂ p) (Qb p) μ) = 0
      rw [eval_map, eval₂_at_apply, r, map_zero]) (fun _ => a.2 _ (isAlgebraic_algebraMap _)) (fun _ => a'.2 _ (isAlgebraic_algebraMap _)) b b' m,
    (x - algebraMap (Qb p) F μ.1) ^ n / w, ⟨div_mem (pow_mem (sub_mem xL (IntermediateField.algebraMap_mem _ _)) n) wL, fun W s h u => ?_⟩, fun V hV lV W s h u lt => ?_⟩
  · rintro _ (rfl | rfl) a
    exacts [cm_sat c1, eL ▸ cm_sat c2]
  · rcases W.mem_or_inv_mem x with m | m
    · exact (cm_lc c1 h m a1 a2).imp fun b o => ⟨⟨_, m, .inl rfl, o.1⟩, o.2⟩
    · exact (cm_lc c2 h m (eL ▸ a1) a2).imp fun b o => ⟨⟨_, m, .inr rfl, eL ▸ o.1⟩, o.2⟩
  · rw [← W.valuation_le_one_iff]
    by_cases m : x ∈ W
    · rw [fA W s h u m]
      exact pow_le_one' ((W.valuation_le_one_iff _).2 (sub_mem m (h.2.2.1 _ μ.2))) n
    · exact (fB W s h u m).le
  have m : x ∈ W := by_contra fun m => lt.ne (fB W s h u m)
  rw [fA W s h u m] at lt
  have lW : W.valuation (x - algebraMap (Qb p) F μ.1) < 1 := ((W.valuation_le_one_iff _).2 (sub_mem m (h.2.2.1 _ μ.2))).lt_of_ne fun o => by simp [o] at lt
  refine ⟨hV, ?_⟩
  rintro b ⟨_, yW, rfl | rfl, c, g1, g2, g3⟩
  · exact branch_point_mem_disc_of_reduction c1 h r lW hV lV g1 g2 g3
  have hK : ∀ c : Qb p, algebraMap (Qb p) F c ∈ V := fun c => hV.2 _ (isAlgebraic_algebraMap c)
  have ux : V.valuation x = 1 := (V.valuation.map_eq_of_sub_lt ((valuation_algebraMap_eq_one_of_constants_mem V hK μ0).symm ▸ lV)).trans (valuation_algebraMap_eq_one_of_constants_mem V hK μ0)
  have im : ∀ U : ValuationSubring F, U.valuation (x⁻¹ - (algebraMap (Qb p) F μ.1)⁻¹) < 1 → U.valuation (x⁻¹ - algebraMap (unitBallValuationSubring₂ p) F μ') < 1 := fun U o => by
    rwa [← map_inv₀] at o
  exact branch_point_mem_disc_of_reduction c2 h r' (im W (valuation_inv_sub_inv_lt_one₂ W x0 a0 yW (by rw [← map_inv₀]; exact h.2.2.1 _ μ'.2) lW)) hV
    (im V (valuation_inv_sub_inv_lt_one₂ V x0 a0 (by rw [← V.valuation_le_one_iff, map_inv₀, ux, inv_one]) (by rw [← map_inv₀]; exact hK _) lV)) (eL.symm ▸ g1) g2 (eL.symm ▸ g3)
end ProPGrothendieck.CurveTowers.W
