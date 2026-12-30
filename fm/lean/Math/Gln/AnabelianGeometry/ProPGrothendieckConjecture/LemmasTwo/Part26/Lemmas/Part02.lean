import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.M
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_int_polynomial_separable_reduction {p : ℕ} (hp : p.Prime) {r : ℕ} (r0 : r ≠ 0) : ∃ Φ : ℤ[X], Φ.IsMonicOfDegree (2 * r + 1) ∧ Φ.eval 0 = 1 ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : ℤ →+* k), (∀ n : ℕ, (n : k) = 0 → p ∣ n) → (Φ.map φ).Separable := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ¬ p ∣ (2 * r + 1) ^ (2 * r + 1) + a * (2 * r * a) ^ (2 * r) := by
    by_cases o : p ∣ 2 * r + 1
    · refine ⟨1, fun h => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (hp.dvd_of_dvd_pow (n := 2 * r) ?_)).1 o))⟩
      simpa using (Nat.dvd_add_right (dvd_pow o (Nat.succ_ne_zero _))).1 h
    · exact ⟨0, fun h => o (hp.dvd_of_dvd_pow (by simpa using h))⟩
  refine ⟨X ^ (2 * r + 1) + (C (a : ℤ) * X + C 1), (isMonicOfDegree_X_pow ℤ _).add_right (natDegree_linear_le.trans_lt (by omega)), by simp, fun k _ _ φ h =>
    (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun z => by_contra fun o => ha (h _ ?_)⟩
  have ⟨o1, o2⟩ : z ^ (2 * r + 1) + (a * z + 1) = 0 ∧ (2 * r + 1) * z ^ (2 * r) + a = 0 := by simpa [derivative_X_pow] using o
  have o3 : (2 * r + 1 : k) = -(2 * r * a * z) := by linear_combination (2 * r + 1) * o1 - z * o2
  have o4 : (2 * r + 1 : k) ^ (2 * r) = (2 * r * a) ^ (2 * r) * z ^ (2 * r) := by rw [o3, (even_two_mul r).neg_pow, mul_pow]
  push_cast
  linear_combination (2 * r + 1 : k) * o4 + (2 * r * a : k) ^ (2 * r) * o2
theorem exists_abv_derivation_good_reduction {p : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2) {F : Type} [Field F] [Algebra (Qb p) F] {n : ℕ} {Φ : ℤ[X]} (mo : Φ.IsMonicOfDegree (2 * (n + 1) + 1))
    (hq : ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : ℤ →+* k), (∀ n : ℕ, (n : k) = 0 → p ∣ n) → (Φ.map φ).Separable) {x w : F} (t : Transcendental (Qb p) x) (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F)
    (e : w ^ 2 = aeval x Φ) : ∃ (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) ∧ D x = 1 ∧ Gd v D (Qb p)⟮x, w⟯ x := by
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
  rw [← aeval_map_algebraMap (unitBallValuationSubring₂ p)] at e
  have s1 := hq (Qb p) ((algebraMap _ _).comp (algebraMap ℤ (unitBallValuationSubring₂ p))) fun n o => Nat.cast_eq_zero.1 o ▸ dvd_zero p
  have s2 := hq k ((algebraMap _ _).comp (algebraMap ℤ (unitBallValuationSubring₂ p))) fun n => (CharP.cast_eq_zero_iff k p n).1
  rw [← Polynomial.map_map] at s1 s2
  replace mo : (Φ.map (algebraMap ℤ (unitBallValuationSubring₂ p))).IsMonicOfDegree (2 * (n + 1) + 1) := ⟨(mo.2.natDegree_map _).trans mo.1, mo.2.map _⟩
  generalize Φ.map (algebraMap ℤ (unitBallValuationSubring₂ p)) = f at e s1 s2 mo
  have mm : ∀ {A : Type} [Field A] (φ : unitBallValuationSubring₂ p →+* A), (f.map φ).IsMonicOfDegree (2 * (n + 1) + 1) := fun φ => ⟨(mo.2.natDegree_map φ).trans mo.1, mo.2.map φ⟩
  have nu : ∀ {A : Type} [Field A] (φ : unitBallValuationSubring₂ p →+* A), ¬ IsUnit (f.map φ) := fun φ => not_isUnit_of_natDegree_pos _ ((mm φ).1 ▸ Nat.succ_pos _)
  have mk : ∀ {y w y' w'} {f : (unitBallValuationSubring₂ p)[X]} {g : (Qb p)[X]} {g' : k[X]}, (y, y') ∈ Γ → (w, w') ∈ Γ → w ^ 2 = aeval y f → Transcendental (Qb p) y → Transcendental k y' → g = f.map (algebraMap _ _) → g' = f.map (algebraMap _ _) →
      Squarefree g ∧ ¬ IsUnit g → Squarefree g' ∧ ¬ IsUnit g' → cmC k v Γ y w f y' w' := by
    rintro y w y' w' f _ _ a b c d d' rfl rfl g g'
    exact ⟨S, a, b, c, ⟨d, by rwa [aeval_map_algebraMap], g.1, g.2, two_ne_zero⟩, d', (cm_eq S (pow_mem_reductionGraph b 2) (cm_ev k a f)).2 (by simp [← c]), g'.1, g'.2, two⟩
  obtain ⟨w', hw⟩ := S.ex (a := w) ((pow_le_one_iff_of_nonneg (v.nonneg _) two_ne_zero).1 (by rw [← map_pow, e]; exact S.le (cm_ev k hx _)))
  have hi := cm_inv S hx ((cm_one S hx).2 v1)
  have c1 := mk hx hw e t t' rfl rfl ⟨s1.squarefree, nu _⟩ ⟨s2.squarefree, nu _⟩
  have c2 := mk (f := reflect (2 * (n + 1) + 2) f) hi (show (w * x⁻¹ ^ (n + 2), w' * x'⁻¹ ^ (n + 2)) ∈ Γ from mul_mem hw (pow_mem hi _)) (by
      let _ := invertibleOfNonzero x0
      rw [mul_pow, e, aeval_def, ← eval₂_reflect_mul_pow _ x (2 * (n + 1) + 2) f (mo.1.trans_le (Nat.le_succ _)), ← pow_mul, show (n + 2) * 2 = 2 * (n + 1) + 2 by ring, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ x0)]; rfl)
    (fun o => t (IsAlgebraic.inv_iff.1 o)) (fun o => t' (IsAlgebraic.inv_iff.1 o)) (reflect_map _ _ _) (reflect_map _ _ _) (V.v2_sq (mm _) s1.squarefree) (V.v2_sq (mm _) s2.squarefree)
  have eL : (Qb p)⟮x⁻¹, w * x⁻¹ ^ (n + 2)⟯ = (Qb p)⟮x, w⟯ := by
    have a : ∀ a b : F, a ∈ (Qb p)⟮a, b⟯ ∧ b ∈ (Qb p)⟮a, b⟯ := fun a b => ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    refine le_antisymm (adjoin_le_iff.2 (Set.pair_subset (inv_mem (a _ _).1) (mul_mem (a _ _).2 (pow_mem (inv_mem (a _ _).1) _)))) (adjoin_le_iff.2 (Set.pair_subset (inv_mem_iff.1 (a _ _).1) ?_))
    have := mul_mem (a x⁻¹ (w * x⁻¹ ^ (n + 2))).2 (inv_mem (pow_mem (a _ _).1 (n + 2)))
    rwa [mul_inv_cancel_right₀ (by simp [x0])] at this
  refine ⟨v, D, hv, hc, d1, V.isSmoothWithCoordinate_adjoin_two c1 p2 d1, ?_, fun W h a a1 a2 => ?_⟩
  · rintro _ (rfl | rfl) a
    exacts [cm_sat c1, eL ▸ cm_sat c2]
  · rcases W.mem_or_inv_mem x with m | m
    · exact (cm_lc c1 h m a1 a2).imp fun b o => ⟨⟨_, m, .inl rfl, o.1⟩, o.2⟩
    · exact (cm_lc c2 h m (eL ▸ a1) a2).imp fun b o => ⟨⟨_, m, .inr rfl, eL ▸ o.1⟩, o.2⟩
theorem exists_hyperelliptic_curve_over_numberField {p r : ℕ} {Φ : ℤ[X]} (mo : Φ.IsMonicOfDegree (2 * r + 1)) (e0 : Φ.eval 0 = 1) (hq : ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : ℤ →+* k), (∀ n : ℕ, (n : k) = 0 → p ∣ n) → (Φ.map φ).Separable) :
    ∃ (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (_ : CharZero (algebraicClosure K Ω)) (_ : IsAlgClosed (algebraicClosure K Ω)) (x y : Ω),
      Cv K⟮x, y⟯ ∅ ∧ IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField K⟮x, y⟯) r ∧ Transcendental K x ∧ y ^ 2 = aeval x Φ := by
  classical
  obtain ⟨k, _, _, _, _⟩ : ∃ (κ : Type) (_ : Field κ) (_ : CharZero κ), IsAlgClosed κ ∧ Algebra.IsAlgebraic ℚ κ := ⟨AlgebraicClosure ℚ, _, inferInstance, inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have m2 := mo.2.map (algebraMap ℤ k)
  let B : Finset k := ⟨_, nodup_roots (hq k (algebraMap ℤ k) fun n o => Nat.cast_eq_zero.1 o ▸ dvd_zero p)⟩
  have pA : Φ.map (algebraMap ℤ k) = ∏ a ∈ B, (X - C a) := (IsAlgClosed.splits _).eq_prod_roots_of_monic m2
  obtain ⟨M, _, _, x, y, gn, -, e, tp, -, e1, -⟩ := SurfaceActionWeightCriterion.openImage_hq_holds k r B (IsAlgClosed.card_roots_eq_natDegree.trans ((mo.2.natDegree_map _).trans mo.1)) fun o => by
    simpa [eval_zero_map, e0] using isRoot_of_mem_roots o
  replace e : y ^ 2 = aeval x Φ := by rw [← aeval_map_algebraMap k, pA, e]; simp [map_prod]
  obtain ⟨Ω, _, _, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra M Ω) (_ : Algebra k Ω), IsScalarTower k M Ω ∧ IsAlgClosed Ω ∧ Algebra.IsAlgebraic M Ω :=
    ⟨AlgebraicClosure M, _, _, _, inferInstance, inferInstance, inferInstance⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have h1 : Algebra.trdeg ℚ Ω = 1 := by
    rw [← trdeg_add_eq ℚ k (A := Ω), ← trdeg_add_eq k M (A := Ω), (fg_and_trdeg_eq_one_and_exists_nonsquare_of_genus gn).2.1, trdeg_eq_zero, trdeg_eq_zero, add_zero, zero_add]
  obtain ⟨K, hK, hb⟩ := exists_finiteDimensional_algebraicClosure_adjoin_eq_bot h1 {algebraMap M Ω x, algebraMap M Ω y}
  have hfg := fg_adjoin_finset (F := K) {algebraMap M Ω x, algebraMap M Ω y}
  rw [Finset.coe_pair] at hb hfg
  have h2 : Algebra.trdeg K Ω = 1 := by rwa [← trdeg_add_eq ℚ K (A := Ω), trdeg_eq_zero, zero_add] at h1
  have hk : ∀ x : Ω, x ∈ algebraicClosure K Ω ↔ x ∈ Set.range (algebraMap k Ω) := fun x => by
    refine ⟨fun hx => ?_, fun ⟨c, hc⟩ => ?_⟩
    · have : IsIntegral k x := (isIntegral_trans (R := ℚ) x (mem_algebraicClosure_iff'.1 hx)).tower_top
      exact minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible this))
    · exact mem_algebraicClosure_iff'.2 (hc ▸ ((Algebra.IsIntegral.isIntegral (R := ℚ) c).algebraMap (B := Ω)).tower_top)
  have tx : Transcendental K (algebraMap M Ω x) := fun ha => by
    obtain ⟨d, hd⟩ := (hk _).1 (mem_algebraicClosure_iff.2 ha)
    rw [IsScalarTower.algebraMap_apply k M Ω] at hd
    exact e1.1 ((algebraMap M Ω).injective hd ▸ isAlgebraic_algebraMap d)
  have tr := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 K⟮algebraMap M Ω x, algebraMap M Ω y⟯ (subset_adjoin _ _ (by simp)) tx
  have hc' : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  refine ⟨K, Ω, _, ⟨⟩, _, _, ‹_›, inferInstance, hc', _, _, ⟨hfg, tr.1, hb, tr.2, Set.finite_empty⟩, ?_, tx, by rw [← map_pow, e, aeval_algebraMap_apply]⟩
  rw [constantExtension_adjoin_eq_adjoin_algebraicClosure, ← Set.image_pair]
  exact gn_adjoin_algebraicClosure hk tp gn
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.AbsoluteGenusZero in
theorem Mc_comp_of_constant_extension (p : ℕ) [Fact p.Prime] {Ω K F Q : Type} [Field Ω] [IsAlgClosed Ω] [Field K] [Algebra Ω K] [IsAlgClosed K] [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F]
    [Group Q] [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q] (ι : Ω →+* PadicAlgCl p) (J : K →+* F) {M : IntermediateField Ω K} {M' : IntermediateField (PadicAlgCl p) F} {C} {h : Ge M →* Q} {𝓘} (hp : p ≠ 2)
    (hJ : ∀ c, J (algebraMap Ω K c) = algebraMap _ F (ι c)) (m : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ 𝓘 M C h) (c' : Cv M' ∅) (e : M' = adjoin _ (J '' M)) :
    ∃ (r : Ge M' →* Ge M) (C' : _), (∀ u z, J ((r u).1 z) = u.1 (J z)) ∧ SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ 𝓘 M' C' (h.comp r) := by
  have : CharZero Ω := ι.charZero
  let k := algebraicClosure Ω K
  let k' := algebraicClosure (PadicAlgCl p) F
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap Ω _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed Ω
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed (PadicAlgCl p)
  have i : k' →+* PadicAlgCl p := (IsAlgClosed.lift (R := PadicAlgCl p) (M := PadicAlgCl p) (S := k')).toRingHom
  let ι' : k →+* k' := (J.comp (algebraMap k K)).codRestrict k' fun z => mem_algebraicClosure_iff.2
    ((mem_algebraicClosure_iff.1 z.2).ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm))
  obtain ⟨r, rc, rs, hr⟩ := exists_continuous_surjective_restriction₂ hJ m.1 c' e
  obtain ⟨C', cv, nu⟩ := exists_places_over_cusps hJ m.1 c' e .univ rc rs hr
  have a1 : Continuous (h.comp r) := m.2.1.comp rc
  have a2 : Function.Surjective (h.comp r) := m.2.2.1.comp rs
  have a3 : NuS M' C' .univ ≤ (h.comp r).ker := fun u hu => m.2.2.2.1.ge (nu u hu)
  obtain ⟨-, ⟨T, t, R⟩, -⟩ := ProSigmaSurfaceGroups.res_main _ K M C m.1 .univ Q h m.2.1 m.2.2.1 m.2.2.2.1.ge
  obtain ⟨ty, rfl⟩ := (TowerLevels₃.curveTower_F0 p .univ _ K Q M C h hp trivial ⟨i.comp ι'⟩ m.1 m.2.1 m.2.2.1 m.2.2.2.1.ge T t R).1 𝓘 m
  obtain ⟨-, ⟨U, u, S⟩, b⟩ := ProSigmaSurfaceGroups.res_main _ F M' C' cv .univ Q _ a1 a2 a3
  have ie : Function.Injective u := u.toRingHom.injective
  choose f hf using fun z => (S.1 (J (t z))).2 fun s hs => by rw [← hr, (R.1 _).1 ⟨z, rfl⟩ _ hs]
  let J1 : T.KK →+* U.KK :=
    { toFun := f
      map_one' := ie (by simp [hf])
      map_mul' := fun x y => ie (by simp [hf])
      map_zero' := ie (by simp [hf])
      map_add' := fun x y => ie (by simp [hf]) }
  have h1 : ∀ z, u (J1 z) = J (t z) := hf
  obtain ⟨ty', sb⟩ := type_and_stabilizers_constant_extension hp ⟨i⟩ T U ty ι' J1 (fun c => ie (by rw [h1, t.commutes, u.commutes]; rfl))
    (fun d z => ie (by obtain ⟨s, rfl⟩ := a2 d; rw [S.2, h1, h1, ← hr]; exact congrArg J (R.2 _ z))) fun z hz => by
      have w : CurvesBelowTowersStatements.GeometricFunctionField M' ≤ (adjoin k' (Set.range J1)).map u := by
        have v : M' ≤ ((adjoin k' (Set.range J1)).map u).restrictScalars (PadicAlgCl p) := e ▸ adjoin_le_iff.2 (by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨x, rfl⟩ := (R.1 y).2 fun s _ => s.1.commutes ⟨y, hy⟩
          exact ⟨J1 x, subset_adjoin _ _ ⟨x, rfl⟩, h1 x⟩)
        exact adjoin_le_iff.2 v
      obtain ⟨y, hy, q⟩ := w ((b U u S).1.le ⟨z, hz, rfl⟩)
      exact ie q ▸ hy
  obtain ⟨D, hD⟩ := (TowerLevels₃.curveTower_F0 p .univ _ F Q M' C' _ hp trivial ⟨i⟩ cv a1 a2 a3 U u S).2
    (Subgroup.Normal.map inferInstance _ fun s => ⟨⟨s, algEquiv_mem_geometricGroup_of_isAlgClosed M' s⟩, rfl⟩) ty'
  exact ⟨r, D, hr, sb ▸ hD⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1
