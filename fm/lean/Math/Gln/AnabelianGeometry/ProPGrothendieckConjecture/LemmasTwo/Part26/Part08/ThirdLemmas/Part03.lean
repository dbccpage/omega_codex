import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part02
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] [Algebra k[X] F] {u a : F} {V : ValuationSubring F} {L : IntermediateField k F}
omit [Algebra k F] in
theorem exists_common_smul_mem_submodule (N : Submodule k[X] F) (S : Finset F) (f : F → F) (h : ∀ s ∈ S, ∃ β ≠ (0 : k[X]), β • f s ∈ N) : ∃ β ≠ (0 : k[X]), ∀ s ∈ S, β • f s ∈ N := by
  classical
  choose! β b c using h
  exact ⟨∏ s ∈ S, β s, Finset.prod_ne_zero_iff.2 b, fun s m => by rw [← Finset.prod_erase_mul _ _ m, mul_smul]; exact N.smul_mem _ (c s m)⟩
variable (hu : ∀ q, algebraMap k[X] F q = aeval u q) (ut : Transcendental k u)
include hu ut
theorem exists_isFractionRing_adjoin_simple : ∃ _ : Algebra k[X] k⟮u⟯, IsScalarTower k[X] k⟮u⟯ F ∧ IsFractionRing k[X] k⟮u⟯ := by
  let _ : Algebra k[X] k⟮u⟯ := ((algebraMap k[X] F).codRestrict k⟮u⟯ fun q => hu q ▸ aeval_mem_intermediateField (mem_adjoin_simple_self k u) q).toAlgebra
  have : FaithfulSMul k[X] k⟮u⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b e => transcendental_iff_injective.1 ut (by rw [← hu, ← hu]; exact congrArg Subtype.val e)
  refine ⟨_, .of_algebraMap_eq fun _ => rfl, .of_field _ _ fun z => ?_⟩
  obtain ⟨a, b, e⟩ := (mem_adjoin_simple_iff _ _).1 z.2
  exact ⟨a, b, Subtype.ext (by rw [e, ← hu, ← hu]; rfl)⟩
theorem exists_hasValueAt_of_mem [IsAlgClosed k] [Algebra.IsAlgebraic k[X] F] (h : IsPlaceTrivialOnConstants k V) (m : a ∈ V) : ∃ c : k, hasValueAt₃ V a c := by
  obtain ⟨_, _, _⟩ := exists_isFractionRing_adjoin_simple hu ut
  have : Algebra.IsAlgebraic k⟮u⟯ F := ⟨fun a => (IsFractionRing.isAlgebraic_iff k[X] k⟮u⟯ F).1 (Algebra.IsAlgebraic.isAlgebraic a)⟩
  exact place_exists_residue u h m
theorem exists_finite_span_and_integral_generator [CharZero k] [FiniteDimensional k⟮u⟯ F] : Algebra.IsAlgebraic k[X] F ∧ (∃ S : Finset F, (∀ s ∈ S, IsIntegral k[X] s) ∧ ∀ a, IsIntegral k[X] a → a ∈ Submodule.span k[X] (S : Set F)) ∧
    ∃ z : F, IsIntegral k[X] z ∧ ∀ a, ∃ β ≠ (0 : k[X]), β • a ∈ Algebra.adjoin k[X] {z} := by
  obtain ⟨_, _, _⟩ := exists_isFractionRing_adjoin_simple hu ut
  have al : Algebra.IsAlgebraic k[X] F := ⟨fun a => (IsFractionRing.isAlgebraic_iff k[X] k⟮u⟯ F).2 (Algebra.IsAlgebraic.isAlgebraic a)⟩
  have : CharZero k⟮u⟯ := algebraRat.charZero _
  refine ⟨al, ?_, ?_⟩
  · have := IsIntegralClosure.finite k[X] k⟮u⟯ F (integralClosure k[X] F)
    obtain ⟨S, h⟩ := (Module.Finite.iff_fg (N := Subalgebra.toSubmodule (integralClosure k[X] F))).1 this
    exact ⟨S, fun s m => h.le (Submodule.subset_span m), fun a i => h.ge i⟩
  obtain ⟨y, h⟩ := Field.exists_primitive_element k⟮u⟯ F
  obtain ⟨γ, γ0, i⟩ := (al.1 y).exists_integral_multiple
  refine ⟨_, i, fun a => ?_⟩
  have m : a ∈ k⟮u⟯⟮γ • y⟯ := by
    refine (adjoin_simple_le_iff.2 ?_ : k⟮u⟯⟮y⟯ ≤ _) (h.ge trivial)
    have := IntermediateField.smul_mem _ (mem_adjoin_simple_self k⟮u⟯ (γ • y)) (x := (algebraMap k[X] k⟮u⟯ γ)⁻¹)
    rwa [← algebraMap_smul k⟮u⟯ γ y, inv_smul_smul₀ (by simpa using γ0), algebraMap_smul] at this
  obtain ⟨t, e⟩ := multiple_mem_adjoin_of_mem_localization_adjoin (nonZeroDivisors k[X]) k⟮u⟯ _ a ((adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _)).le m)
  exact ⟨t, nonZeroDivisors.coe_ne_zero t, e⟩
theorem exists_finite_span_and_integral_generator_mem [CharZero k] (uL : u ∈ L) (fd : FiniteDimensional k⟮(⟨u, uL⟩ : L)⟯ L) : (∀ a ∈ L, IsAlgebraic k[X] a) ∧ (∃ S : Finset F, (∀ s ∈ S, IsIntegral k[X] s) ∧ ∀ a ∈ L, IsIntegral k[X] a → a ∈ Submodule.span k[X] (S : Set F) ∧ ↑S ⊆ (L : Set F)) ∧
    ∃ z ∈ L, IsIntegral k[X] z ∧ ∀ a ∈ L, ∃ β ≠ (0 : k[X]), β • a ∈ Algebra.adjoin k[X] {z} := by
  classical
  let _ : Algebra k[X] L := ((algebraMap k[X] F).codRestrict L fun q => hu q ▸ aeval_mem_intermediateField uL q).toAlgebra
  have : IsScalarTower k[X] L F := .of_algebraMap_eq fun _ => rfl
  let f := IsScalarTower.toAlgHom k[X] L F
  obtain ⟨al, ⟨S, s1, s2⟩, z, z1, z2⟩ := exists_finite_span_and_integral_generator (u := (⟨u, uL⟩ : L)) (fun q => Subtype.ext ((hu q).trans (by exact aeval_algHom_apply L.val ⟨u, uL⟩ q))) (fun o => ut (o.algHom L.val))
  refine ⟨fun a m => (al.1 ⟨a, m⟩).algHom f, ⟨S.image f, Finset.forall_mem_image.2 fun a n => (s1 _ n).map f, fun a m i => ⟨?_, by rw [Finset.coe_image]; rintro _ ⟨a, -, rfl⟩; exact a.2⟩⟩, z, z.2, z1.map f, fun a m => ?_⟩
  · rw [Finset.coe_image]
    exact Submodule.apply_mem_span_image_of_mem_span f.toLinearMap (s2 ⟨a, m⟩ ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap L F).injective).1 i))
  · obtain ⟨β, b, e⟩ := z2 ⟨a, m⟩
    have := Subalgebra.mem_map.2 ⟨_, e, (rfl : f _ = _)⟩
    rw [AlgHom.map_adjoin_singleton, map_smul] at this
    exact ⟨β, b, this⟩
variable [Algebra.IsAlgebraic k[X] F] [CharZero k] (uL : u ∈ L) (fd : FiniteDimensional k⟮(⟨u, uL⟩ : L)⟯ L)
include fd
theorem exists_conductor_dvd_derivative {θ : Derivation k F F} (θ1 : θ u = 1) : ∃ δ ≠ (0 : k[X]), (∀ a ∈ L, IsIntegral k[X] a → IsIntegral k[X] (aeval u δ * θ a)) ∧ ∃ z ∈ L, ∃ P : k[X][X], P.Monic ∧ aeval z P = 0 ∧
    (∀ a ∈ L, IsIntegral k[X] a → aeval u δ * a ∈ Algebra.adjoin k[X] {z}) ∧ ∃ γ ∈ L, IsIntegral k[X] γ ∧ γ * aeval z P.derivative = aeval u δ := by
  have : FaithfulSMul k[X] F := (faithfulSMul_iff_algebraMap_injective _ _).2 (funext hu ▸ transcendental_iff_injective.1 ut)
  obtain ⟨-, ⟨S, s1, s2⟩, z, zL, z1, z2⟩ := exists_finite_span_and_integral_generator_mem hu ut uL fd
  obtain ⟨α, α0, a⟩ := exists_common_smul_mem_submodule (Subalgebra.toSubmodule (integralClosure k[X] F)) S θ fun s _ => (Algebra.IsAlgebraic.isAlgebraic _).exists_integral_multiple
  obtain ⟨β, β0, b⟩ := exists_common_smul_mem_submodule (Subalgebra.toSubmodule (Algebra.adjoin k[X] {z})) S id fun s m => z2 s ((s2 0 (zero_mem _) isIntegral_zero).2 m)
  obtain ⟨γ, γ0, c⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := k[X]) (aeval z (minpoly k[X] z).derivative)⁻¹).exists_integral_multiple
  have n : aeval z (minpoly k[X] z).derivative ≠ 0 := fun o => (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero
    (fun e => (minpoly.natDegree_pos z1).ne' (derivative_eq_zero.1 e)) o).not_gt (degree_derivative_lt (minpoly.ne_zero z1))
  refine ⟨α * β * γ, by simp [*], fun x m i => ?_, z, zL, _, minpoly.monic z1, minpoly.aeval _ _, fun x m i => ?_, _, ?_, c.smul (α * β), ?_⟩
  · rw [← hu, ← Algebra.smul_def, mul_assoc, mul_comm, mul_smul]
    refine .smul _ (And.right (a := IsIntegral k[X] x) ?_)
    have := (s2 x m i).1
    clear m i
    induction this using Submodule.span_induction with
    | mem x m => exact ⟨s1 x m, a x m⟩
    | zero => simp [isIntegral_zero]
    | add x y _ _ i j => exact ⟨i.1.add j.1, by simpa using i.2.add j.2⟩
    | smul q x _ i =>
      refine ⟨i.1.smul q, (?_ : _ = α • θ (q • x)) ▸ (i.2.smul q).add (i.1.smul (α * derivative q))⟩
      simp only [Algebra.smul_def, hu, θ.leibniz, θ.map_aeval, θ1, Algebra.algebraMap_self, RingHom.id_apply, map_mul]; ring
  · rw [← hu, ← Algebra.smul_def, mul_right_comm, mul_smul]
    exact Subalgebra.smul_mem _ (Submodule.span_le.2 (show ↑S ⊆ ((Subalgebra.toSubmodule (Algebra.adjoin k[X] {z})).comap (β • LinearMap.id) : Set F) from b) (s2 x m i).1) _
  · rw [smul_smul, Algebra.smul_def, hu]
    exact mul_mem (aeval_mem_intermediateField uL _) (inv_mem (aeval_bivariate_mem_subring (fun q => hu q ▸ aeval_mem_intermediateField uL q) zL _))
  · rw [smul_smul, Algebra.smul_def, hu, inv_mul_cancel_right₀ n]
theorem finite_places_inter_over_roots [IsAlgClosed k] {β : k[X]} (β0 : β ≠ 0) : ∃ T : Set (Set F), T.Finite ∧ ∀ (V : ValuationSubring F) (c : k), IsPlaceTrivialOnConstants k V → hasValueAt₃ V u c → β.eval c = 0 → ↑V ∩ ↑L ∈ T := by
  obtain ⟨-, ⟨S, s1, s2⟩, -⟩ := exists_finite_span_and_integral_generator_mem hu ut uL fd
  choose P p1 p2 using fun s : S => s1 s s.2
  refine ⟨_, (finite_setOfPred_isRoot β0).biUnion fun c _ => (Set.Finite.pi' fun s => finite_setOfPred_isRoot ((p1 s).map (evalRingHom c)).ne_zero).image
    fun f => {a | a ∈ L ∧ ∃ V, IsPlaceTrivialOnConstants k V ∧ hasValueAt₃ V u c ∧ (∀ s : S, hasValueAt₃ V s.1 (f s)) ∧ a ∈ V}, fun V c h E z => Set.mem_biUnion z ?_⟩
  choose f hf using fun s : S => exists_hasValueAt_of_mem hu ut h (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) (s1 s s.2))
  refine ⟨f, fun s => eval_map_eq_zero_of_hasValueAt hu h E (hf s) (p2 s), Set.ext fun a => ⟨fun ⟨m, W, w1, w2, w3, w4⟩ => ⟨?_, m⟩, fun m => ⟨m.2, V, h, E, hf, m.1⟩⟩⟩
  exact mem_of_hasValueAt_generators hu ut h w1 E w2 uL (S := S) (δ := 1) (by simp) (fun a m i => by simpa using Algebra.span_le_adjoin _ _ (s2 a m i).1) (fun s n => ⟨_, hf ⟨s, n⟩, w3 ⟨s, n⟩⟩) m w4
end
variable {p : ℕ} [Fact p.Prime]
theorem exists_uniform_abs_bound_polynomial (q : (Qb p)[X]) : ∃ B, 0 ≤ B ∧ ∀ (E : Type) [Field E] (w : AbsoluteValue E ℝ) (φ : (Qb p)[X] →+* E), (∀ c, w (φ (C c)) = ‖c‖) → w (φ X) ≤ 1 → w (φ q) ≤ B := by
  induction q using Polynomial.induction_on with
  | C a => exact ⟨_, norm_nonneg a, fun _ _ _ _ h _ => (h a).le⟩
  | add p q a b => obtain ⟨A, a0, a⟩ := a; obtain ⟨B, b0, b⟩ := b; exact ⟨A + B, by positivity, fun E _ w φ h g => by rw [map_add]; exact (w.add_le _ _).trans (add_le_add (a E w φ h g) (b E w φ h g))⟩
  | monomial n a i => exact i.imp fun B i => ⟨i.1, fun E _ w φ h g => by rw [pow_succ, ← mul_assoc, map_mul, map_mul]; exact (mul_le_of_le_one_right (w.nonneg _) g).trans (i.2 E w φ h g)⟩
theorem exists_uniform_abs_bound_roots {P : (Qb p)[X][X]} (m : P.Monic) : ∃ B, 1 ≤ B ∧ ∀ (E : Type) [Field E] (w : AbsoluteValue E ℝ) (φ : (Qb p)[X] →+* E), (∀ c, w (φ (C c)) = ‖c‖) → w (φ X) ≤ 1 → ∀ a, P.eval₂ φ a = 0 → w a ≤ B := by
  choose B b0 b using exists_uniform_abs_bound_polynomial (p := p)
  refine ⟨max 1 (∑ i ∈ Finset.range P.natDegree, B (P.coeff i)), le_max_left _ _, fun E _ w φ h g a z => le_max_iff.2 ((le_total _ _).imp_right fun l => ?_)⟩
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_neg_eq] at z
  refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le l) P.natDegree)
  nth_rw 1 [← w.map_pow, ← z]
  rw [w.map_neg, Finset.sum_mul, ← map_mul, Finset.mul_sum]
  refine (w.sum_le _ _).trans (Finset.sum_le_sum fun i n => ?_)
  rw [mul_left_comm, ← pow_succ', map_mul, map_pow]
  exact mul_le_mul (b _ E w φ h g) (pow_le_pow_right₀ l (Finset.mem_range.1 n)) (by positivity) (b0 _)
variable {F : Type} [Field F] [Algebra (Qb p) F] {u a : F} {L : IntermediateField (Qb p) F}
variable (p u a) in
abbrev rgB (B : ℝ) : Prop := ∀ w, NormalizedValueCondition p w → w u ≤ 1 → w a ≤ B
theorem abs_aeval_eq_norm_leadingCoeff_mul_prod_roots {w : AbsoluteValue F ℝ} (h : NormalizedValueCondition p w) (q : (Qb p)[X]) : w (aeval a q) = ‖q.leadingCoeff‖ * (q.roots.map fun c => w (a - algebraMap _ F c)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
  simp [h.2, map_multiset_prod]
theorem norm_leadingCoeff_mul_pow_le_abs_aeval {w : AbsoluteValue F ℝ} {r : ℝ} (h : LiesOverDiscRadiusGe p w u r) (q : (Qb p)[X]) : ‖q.leadingCoeff‖ * r ^ q.natDegree ≤ w (aeval u q) := by
  rw [abs_aeval_eq_norm_leadingCoeff_mul_prod_roots h.1]
  have := Multiset.prod_map_le_prod_map₀ (s := q.roots) (fun _ => r) _ (fun _ _ => h.2.2.1.le) fun c _ => h.2.2.2 c
  rw [Multiset.map_const', Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree] at this
  gcongr
variable [Algebra (Qb p)[X] F] (hu : ∀ q, algebraMap (Qb p)[X] F q = aeval u q)
include hu
theorem exists_rgB_and_norm_root_le {P : (Qb p)[X][X]} (m : P.Monic) (z : aeval a P = 0) : ∃ B, 1 ≤ B ∧ rgB p u a B ∧ ∀ c e : Qb p, ‖c‖ ≤ 1 → (P.map (evalRingHom c)).eval e = 0 → ‖e‖ ≤ B := by
  obtain ⟨B, b1, b⟩ := exists_uniform_abs_bound_roots m
  exact ⟨B, b1, fun w h l => b F w _ (by simpa [hu] using h.2) (by simpa [hu] using l) a z,
    fun c e l y => b _ (NormedField.toAbsoluteValue _) (evalRingHom c) (fun c => by simp; skip) (by rw [coe_evalRingHom, eval_X]; exact l) e (eval_map (evalRingHom c) e ▸ y)⟩
theorem exists_norm_value_le_of_isIntegral (i : IsIntegral (Qb p)[X] a) : ∃ B, 1 ≤ B ∧ rgB p u a B ∧ ∀ V (c e : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖c‖ ≤ 1 → hasValueAt₃ V u c → hasValueAt₃ V a e → ‖e‖ ≤ B := by
  obtain ⟨P, m, z⟩ := i
  obtain ⟨B, b1, b2, b⟩ := exists_rgB_and_norm_root_le hu m z
  exact ⟨B, b1, b2, fun V c e h l E E' => b c e l (eval_map_eq_zero_of_hasValueAt hu h E E' z)⟩
theorem exists_separating_generator_values (ut : Transcendental (Qb p) u) [Algebra.IsAlgebraic (Qb p)[X] F] {z γ : F} (zL : z ∈ L) {P : (Qb p)[X][X]} (m : P.Monic) (z0 : aeval z P = 0) (γL : γ ∈ L) (γi : IsIntegral (Qb p)[X] γ) :
    ∃ B, 0 ≤ B ∧ ∀ V₀ (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V₀ → ‖c‖ ≤ 1 → hasValueAt₃ V₀ u c → ∃ h ∈ L, IsIntegral (Qb p)[X] h ∧ rgB p u h B ∧ V₀.valuation (h - γ * aeval z P.derivative) < 1 ∧
      ∀ V, IsPlaceTrivialOnConstants (Qb p) V → hasValueAt₃ V u c → V.valuation h < 1 ∨ ∃ e : Qb p, hasValueAt₃ V z e ∧ hasValueAt₃ V₀ z e := by
  obtain ⟨B, b1, b2, b⟩ := exists_rgB_and_norm_root_le hu m z0
  obtain ⟨G, g1, g, -⟩ := exists_norm_value_le_of_isIntegral hu γi
  have zi : IsIntegral (Qb p)[X] z := ⟨P, m, z0⟩
  refine ⟨G * (B + B) ^ P.natDegree, by positivity, fun V₀ c h l E => ?_⟩
  obtain ⟨e, E'⟩ := exists_hasValueAt_of_mem hu ut h (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) zi)
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 (eval_map_eq_zero_of_hasValueAt hu h E E' z0)
  have mQ : Q.Monic := (monic_X_sub_C e).of_mul_monic_left (hQ ▸ m.map _)
  refine ⟨γ * aeval z Q, mul_mem γL (aeval_mem_intermediateField zL Q), γi.mul ?_, fun w n o => ?_, ?_, fun V h' E₁ => ?_⟩
  · rw [aeval_eq_sum_range]
    exact .sum _ fun i _ => by rw [Algebra.smul_def]; exact (isIntegral_polynomial_algebraMap_const hu _).mul (zi.pow i)
  · rw [map_mul, abs_aeval_eq_norm_leadingCoeff_mul_prod_roots n, mQ.leadingCoeff, norm_one, one_mul]
    have := Multiset.prod_map_le_prod_map₀ (s := Q.roots) (fun c => w (z - algebraMap _ F c)) (fun _ => B + B) (fun _ _ => w.nonneg _) fun x r =>
      (w.sub_le_add _ _).trans (add_le_add (b2 w n o) ((n.2 x).trans_le (b c x l (by rw [hQ, eval_mul, (isRoot_of_mem_roots r).eq_zero, mul_zero]))))
    rw [Multiset.map_const', Multiset.prod_replicate] at this
    exact mul_le_mul (g w n o) (this.trans (pow_le_pow_right₀ (by linarith) ((card_roots' Q).trans ((natDegree_le_of_dvd (Dvd.intro_left _ hQ.symm) (m.map _).ne_zero).trans natDegree_map_le))))
      (Multiset.prod_nonneg (Multiset.forall_mem_map_iff.2 fun _ _ => w.nonneg _)) (by linarith)
  · have x := hasValueAt_aeval₂ hu h E E' P.derivative
    rw [← derivative_map, hQ] at x
    rw [← mul_sub]
    refine valuation_mul_lt_one_of_mem₄ (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) γi) ?_
    simpa using Valuation.map_sub_lt _ (hasValueAt_aeval h E' Q) x
  · obtain ⟨e', E₂⟩ := exists_hasValueAt_of_mem hu ut h' (mem_valuationSubring_of_isIntegral₁₄ hu h' (mem_place_of_valuation_sub_lt_one₃ h' E₁) zi)
    have x := eval_map_eq_zero_of_hasValueAt hu h' E₁ E₂ z0
    rw [hQ, eval_mul, mul_eq_zero, or_comm] at x
    refine x.imp (fun x => valuation_mul_lt_one_of_mem₄ (mem_valuationSubring_of_isIntegral₁₄ hu h' (mem_place_of_valuation_sub_lt_one₃ h' E₁) γi) (by simpa [x] using hasValueAt_aeval h' E₂ Q)) fun x => ⟨e, ?_, E'⟩
    rwa [← show e' = e by simpa [sub_eq_zero] using x]
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
