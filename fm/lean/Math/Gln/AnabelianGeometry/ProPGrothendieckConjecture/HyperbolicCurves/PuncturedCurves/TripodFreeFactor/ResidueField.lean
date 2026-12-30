import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.Directions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.GaussExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Polynomial
open ProPGrothendieck.CurveFamilyReduction (Ine)
theorem adjoin_simple_ne_zero_induction {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (y : Ω) (Z : Ω → Prop) (c : ∀ a ≠ 0, Z (algebraMap k Ω a)) (l : ∀ a, Z (y - algebraMap k Ω a))
    (m : ∀ a b, Z a → Z b → Z (a * b)) (i : ∀ a, Z a → Z a⁻¹) : ∀ z ∈ k⟮y⟯, z ≠ 0 → Z z := by
  have h : ∀ q : k[X], q ≠ 0 → Z (aeval y q) := fun q h0 => by
    rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    refine m _ _ (c _ (leadingCoeff_ne_zero.2 h0)) (Multiset.prod_induction Z _ m (by simpa using c 1 one_ne_zero) fun a ha => ?_)
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
    simpa using l b
  intro z hz h0
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k z).1 hz
  rw [div_eq_mul_inv]
  exact m _ _ (h r fun e => h0 (by simp [e])) (i _ (h s fun e => h0 (by simp [e])))
theorem valuation_eq_one_of_mem_of_inv_mem {Ω : Type} [Field Ω] {V : ValuationSubring Ω} {x : Ω} (h0 : x ≠ 0) (h : x ∈ V) (h' : x⁻¹ ∈ V) : V.valuation x = 1 := (NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ V x).2 ⟨h0, h, h'⟩
theorem mem_valuationSubring_of_valuation_le_one {Ω : Type} [Field Ω] {V : ValuationSubring Ω} {x : Ω} (h : V.valuation x ≤ 1) : x ∈ V := (V.valuation_le_one_iff x).1 h
theorem valuation_le_one_of_mem_valuationSubring {Ω : Type} [Field Ω] {V : ValuationSubring Ω} {x : Ω} (h : x ∈ V) : V.valuation x ≤ 1 := (V.valuation_le_one_iff x).2 h
theorem exists_valuation_sub_algebraMap_lt_one {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (d : Algebra.trdeg k Ω = 1) {V : ValuationSubring Ω} (h : V ≠ ⊤) (c : ∀ a, algebraMap k Ω a ∈ V)
    {x : Ω} (m : x ∈ V) : ∃ b, V.valuation (x - algebraMap k Ω b) < 1 := by
  by_contra! n
  have u : ∀ b, V.valuation (x - algebraMap k Ω b) = 1 := fun b => (valuation_le_one_of_mem_valuationSubring (sub_mem m (c b))).antisymm (n b)
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d x (SurfaceActionWeightCriterion.transcendental_of_liesOverGaussPoint (O := ⊤) ⟨fun a => iff_of_true (c a) trivial, fun a _ => u a⟩)
  refine h (valuationSubring_eq_top_of_isAlgebraic (A := k⟮x⟯) V fun a => ?_)
  by_cases o : a.1 = 0
  · exact (show algebraMap _ Ω a = 0 from o) ▸ zero_mem _
  exact mem_valuationSubring_of_valuation_le_one (adjoin_simple_ne_zero_induction x (V.valuation · = 1) (fun a o => valuation_eq_one_of_mem_of_inv_mem ((_root_.map_ne_zero _).2 o) (c a) (map_inv₀ (algebraMap k Ω) a ▸ c _)) u
    (fun a b e f => by simp [e, f]) (fun a e => by simp [e]) a.1 a.2 o).le
theorem exists_gs_of_transcendental₂ {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (O : ValuationSubring k) (n : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1) {x : Ω} (h : Transcendental k x) :
    ∃ R, SurfaceActionWeightCriterion.LiesOverGaussPoint O x R := by
  obtain ⟨π, hπ⟩ := CurveFamilyReduction.exists_residue_allPlacesRational O
  have := HigherDimensionalSources.isAlgClosed_residue_of_surjective₂ (IsLocalRing.residue_surjective (R := O))
  have : CharZero (IsLocalRing.ResidueField O) := charZero_of_inj_zero fun m e => by_contra fun o => by
    rw [← map_natCast (IsLocalRing.residue O), HigherDimensionalSources.residue_eq_zero_iff_valuation_lt_one₇ IsLocalRing.residue_surjective] at e
    exact e.ne (by simpa using n m o)
  let M : NodalCurveReduction.CoordinatisedFunctionField k := ⟨RatFunc k⟩
  let i : M.F →ₐ[k] Ω := k⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x h).toAlgHom
  obtain ⟨Φ⟩ := NodalCurveReduction.gaussFamilyFirstStatement_holds k _ O π hπ M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
  obtain ⟨v, -⟩ := (NodalCurveReduction.gaussValueGroupApproximation_holds k _ O π hπ M Unit _ _ Φ fun _ => one_ne_zero).1 ()
  obtain ⟨R, g⟩ := NodalCurveReduction.exists_valuationSubring_prolongation (i : M.F →+* Ω) (Φ.R v)
  have := (SurfaceActionWeightCriterion.gs_map_iff g i.commutes O M.x).2 ((SurfaceActionWeightCriterion.ga_zero_one_iff_gs O M _).1 (Φ.ga v))
  exact ⟨R, by simpa [i, M, NodalCurveReduction.CoordinatisedFunctionField.x] using this⟩
theorem exists_algEquiv_restrict_of_fixes_base₂ {A Ω Ω' : Type} [Field A] [Field Ω] [Algebra A Ω] [IsAlgClosed Ω] [h : Algebra.IsAlgebraic A Ω] [Field Ω'] (J : Ω →+* Ω') (τ : Ω' ≃+* Ω')
    (f : ∀ a, τ (J (algebraMap A Ω a)) = J (algebraMap A Ω a)) : ∃ σ : Ω ≃ₐ[A] Ω, ∀ z, τ (J z) = J (σ z) := by
  let _ := J.toAlgebra
  let _ := (J.comp (algebraMap A Ω)).toAlgebra
  have : IsScalarTower A Ω Ω' := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure A Ω := ⟨inferInstance, h⟩
  exact ⟨(AlgEquiv.ofRingEquiv (R := A) f).restrictNormal Ω, fun z => (AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (R := A) f) Ω z).symm⟩
section
variable {k Ω Ω' : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] {V : ValuationSubring Ω} {J : Ω →+* Ω'} {y : Ω} {R : ValuationSubring Ω'}
  (c : ∀ a, algebraMap k Ω a ∈ V) (r : ∀ x ∈ V, ∃ b, V.valuation (x - algebraMap k Ω b) < 1) (j : ∀ a, J (algebraMap k Ω a) = algebraMap Ω Ω' (algebraMap k Ω a))
include c r j
omit [IsAlgClosed k] in
theorem exists_unit_approx_of_mem_adjoin : ∀ z ∈ Ω⟮J y⟯, z ≠ 0 → ∃ b ≠ 0, ∃ a ∈ k⟮y⟯, ∀ R, SurfaceActionWeightCriterion.LiesOverGaussPoint V (J y) R → R.valuation (J a) = 1 ∧ R.valuation (z / algebraMap Ω Ω' b - J a) < 1 := by
  refine adjoin_simple_ne_zero_induction _ _ (fun a o => ⟨a, o, 1, one_mem _, fun R _ => by simp [o]⟩) (fun a => ?_) ?_ ?_
  · by_cases m : a ∈ V
    · obtain ⟨b, e⟩ := r a m
      refine ⟨1, one_ne_zero, _, sub_mem (mem_adjoin_simple_self k y) (_root_.algebraMap_mem _ b), fun R g => ?_⟩
      rw [map_sub, j, map_one, div_one, sub_sub_sub_cancel_left, ← map_sub, SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ g.1, V.valuation.map_sub_swap]
      exact ⟨g.2 _ (c b), e⟩
    · have o : a ≠ 0 := fun e => m (e ▸ V.zero_mem)
      refine ⟨-a, neg_ne_zero.2 o, 1, one_mem _, fun R g => ⟨by simp, ?_⟩⟩
      have := (_root_.map_ne_zero (algebraMap Ω Ω')).2 o
      rw [show (J y - algebraMap Ω Ω' a) / algebraMap Ω Ω' (-a) - J 1 = -(J y * algebraMap Ω Ω' a⁻¹) by simp only [map_neg, map_one, map_inv₀]; field_simp; ring, Valuation.map_neg, map_mul,
        show R.valuation (J y) = 1 by simpa using g.2 0 V.zero_mem, one_mul, SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ g.1, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, inv_inv]
      exact .inr m
  · rintro z w ⟨b, b0, a, m, e⟩ ⟨b', b0', a', m', e'⟩
    refine ⟨_, mul_ne_zero b0 b0', _, mul_mem m m', fun R g => ?_⟩
    obtain ⟨e1, e2⟩ := e R g
    obtain ⟨e3, e4⟩ := e' R g
    refine ⟨by simp [e1, e3], ?_⟩
    rw [map_mul, map_mul, ← div_mul_div_comm]
    generalize z / _ = z at *
    generalize w / _ = w at *
    rw [show z * w - J a * J a' = (z - J a) * (w - J a') + ((z - J a) * J a' + J a * (w - J a')) by ring]
    refine R.valuation.map_add_lt ?_ (R.valuation.map_add_lt ?_ ?_) <;> simp only [map_mul, e1, e3, one_mul, mul_one, e2, e4]
    exact mul_lt_one_of_lt_of_le e2 e4.le
  · rintro z ⟨b, b0, a, m, e⟩
    refine ⟨_, inv_ne_zero b0, _, inv_mem m, fun R g => ?_⟩
    obtain ⟨e1, e2⟩ := e R g
    refine ⟨by simp [e1], ?_⟩
    rw [map_inv₀, map_inv₀, inv_div_inv, ← inv_div]
    generalize z / _ = z at *
    have e3 : R.valuation z = 1 := (Valuation.map_eq_of_sub_lt _ (e1 ▸ e2)).trans e1
    rw [inv_sub_inv (fun o => by simp [o] at e3) (fun o => by simp [o] at e1), map_div₀, map_mul, e1, e3, Valuation.map_sub_swap]
    simpa using e2
omit [IsAlgClosed k] in
theorem exists_valuation_eq_const_of_mem_adjoin : ∀ z ∈ Ω⟮J y⟯, z ≠ 0 → ∃ b ≠ 0, ∀ R, SurfaceActionWeightCriterion.LiesOverGaussPoint V (J y) R → R.valuation z = R.valuation (algebraMap Ω Ω' b) := fun z m o => by
  obtain ⟨b, b0, a, -, e⟩ := exists_unit_approx_of_mem_adjoin c r j z m o
  refine ⟨b, b0, fun R g => ?_⟩
  have := (Valuation.map_eq_of_sub_lt _ ((e R g).1 ▸ (e R g).2)).trans (e R g).1
  rwa [map_div₀, div_eq_one_iff_eq (by simpa using b0)] at this
omit r [IsAlgClosed Ω] in
theorem mem_of_isAlgebraic_over_adjoin [Algebra.IsAlgebraic k⟮y⟯ Ω] (g : SurfaceActionWeightCriterion.LiesOverGaussPoint V (J y) R) (a : Ω) : J a ∈ R := by
  refine (valuationSubring_eq_top_of_isAlgebraic (A := k⟮y⟯) (R.comap J) fun a => ?_).ge (ValuationSubring.mem_top a)
  by_cases o : a.1 = 0
  · exact (show algebraMap _ Ω a = 0 from o) ▸ zero_mem _
  refine mem_valuationSubring_of_valuation_le_one (V := R) (adjoin_simple_ne_zero_induction y (fun z => R.valuation (J z) = 1) (fun a o => ?_) (fun b => ?_) (fun a b e f => by simp [e, f]) (fun a e => by simp [e]) a.1 a.2 o).le
  · rw [j, SurfaceActionWeightCriterion.valuation_map_eq_one_iff g.1]
    exact valuation_eq_one_of_mem_of_inv_mem ((_root_.map_ne_zero _).2 o) (c a) (map_inv₀ (algebraMap k Ω) a ▸ c _)
  · rw [map_sub, j]
    exact g.2 _ (c b)
variable [CharZero Ω] [IsAlgClosed Ω'] [Algebra.IsAlgebraic Ω⟮J y⟯ Ω'] (g : SurfaceActionWeightCriterion.LiesOverGaussPoint V (J y) R)
include g
omit [IsAlgClosed k] in
theorem exists_algEquiv_conj_of_gs {R' : ValuationSubring Ω'} (g' : SurfaceActionWeightCriterion.LiesOverGaussPoint V (J y) R') : ∃ γ : Ω' ≃ₐ[Ω] Ω', γ (J y) = J y ∧ ∀ z, γ z ∈ R' ↔ z ∈ R := by
  have := (isGalois_and_compactSpace_of_isAlgClosed Ω⟮J y⟯ Ω').1
  obtain ⟨γ, h⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := Ω⟮J y⟯) R R' (SetLike.ext fun z => by
    change z.1 ∈ R ↔ z.1 ∈ R'
    by_cases o : z.1 = 0
    · simp [o]
    obtain ⟨b, -, e⟩ := exists_valuation_eq_const_of_mem_adjoin c r j _ z.2 o
    rw [← R.valuation_le_one_iff, ← R'.valuation_le_one_iff, e R g, e R' g', R.valuation_le_one_iff, R'.valuation_le_one_iff, g.1, g'.1])
  exact ⟨γ.restrictScalars Ω, γ.commutes (AdjoinSimple.gen _ _), h⟩
omit [IsAlgClosed k] [CharZero Ω] [IsAlgClosed Ω'] in
theorem exists_valuation_algebraMap_mul_eq_one {z : Ω'} (o : z ≠ 0) : ∃ b, R.valuation (algebraMap Ω Ω' b * z) = 1 := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := Ω⟮J y⟯) z)
  obtain ⟨n, n0, u, u0, e⟩ := NodalCurveReduction.exists_valuation_mul_pow_eq_one (L := Ω⟮J y⟯) (R.comap (algebraMap (Ω⟮J y⟯)⟮z⟯ Ω')) (f := AdjoinSimple.gen _ z) fun e => o (congrArg Subtype.val e)
  replace e : R.valuation (u.1 * z ^ n) = 1 := (SurfaceActionWeightCriterion.valuation_map_eq_one_iff (e := algebraMap (Ω⟮J y⟯)⟮z⟯ Ω') (V := R) (fun _ => Iff.rfl) _).2 e
  obtain ⟨b, -, f⟩ := exists_valuation_eq_const_of_mem_adjoin c r j _ u.2 fun e => u0 (Subtype.ext e)
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b (Nat.pos_of_ne_zero n0)
  rw [map_mul, f R g, ← map_mul, map_pow, ← mul_pow, map_pow] at e
  exact ⟨b, (pow_eq_one_iff_left n0).1 e⟩
variable [Algebra.IsAlgebraic k⟮y⟯ Ω]
theorem residue_surjective_and_exists_lift : (∀ z ∈ R, ∃ a, R.valuation (z - J a) < 1) ∧ ∀ σ : Ω ≃ₐ[k⟮y⟯] Ω, ∃ γ : Ω' ≃ₐ[Ω] Ω', SurfaceActionWeightCriterion.PreservesValuationSubring₃ γ R ∧ ∀ a, γ (J a) = J (σ a) := by
  have := (isGalois_and_compactSpace_of_isAlgClosed Ω⟮J y⟯ Ω').1
  have t := mem_of_isAlgebraic_over_adjoin c j g
  have s := IsLocalRing.residue_surjective (R := R)
  generalize IsLocalRing.residue R = ρ at s
  have eq : ∀ z w : R, ρ z = ρ w ↔ R.valuation (z - w) < 1 := fun z w => by rw [← sub_eq_zero, ← map_sub, HigherDimensionalSources.residue_eq_zero_iff_valuation_lt_one₇ s]; rfl
  let ψ := ρ.comp (J.codRestrict R t)
  let _ := ψ.toAlgebra
  have jm : ∀ a ∈ k⟮y⟯, J a ∈ Ω⟮J y⟯ := fun a m => by
    induction m using adjoin_induction with
    | mem y hy => obtain rfl := hy; exact mem_adjoin_simple_self _ _
    | algebraMap a => rw [j]; exact _root_.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  obtain ⟨al, li⟩ := HigherDimensionalSources.residue_automorphism_lifts_decomposition (F := Ω⟮J y⟯) (F0 := k⟮y⟯) s fun w => ⟨by rintro ⟨a, rfl⟩; exact ⟨⟨_, t a⟩, ⟨⟨_, jm _ a.2⟩, rfl⟩, rfl⟩, by
    rintro ⟨⟨_, m⟩, ⟨z, rfl⟩, rfl⟩
    by_cases o : z = 0
    · subst o
      exact ⟨0, (map_zero _).trans (map_zero ρ).symm⟩
    obtain ⟨b, b0, a, ma, e⟩ := exists_unit_approx_of_mem_adjoin c r j _ z.2 fun e => o (Subtype.ext e)
    obtain ⟨e1, e2⟩ := e R g
    have e3 := (Valuation.map_eq_of_sub_lt _ (e1 ▸ e2)).trans e1
    have e4 := e3
    rw [map_div₀, div_eq_one_iff_eq (by simpa using b0)] at e4
    have mb := mem_valuationSubring_of_valuation_le_one (e4.ge.trans (valuation_le_one_of_mem_valuationSubring m))
    obtain ⟨d, e5⟩ := r b ((g.1 b).1 mb)
    rw [← SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ g.1, map_sub, ← j] at e5
    refine ⟨algebraMap k _ d * ⟨a, ma⟩, ?_⟩
    rw [map_mul]
    refine (congrArg₂ (· * ·) ((eq ⟨_, mb⟩ ⟨_, t _⟩).2 e5) ((eq ⟨_, mem_valuationSubring_of_valuation_le_one e3.le⟩ ⟨_, t _⟩).2 e2)).symm.trans ?_
    rw [← map_mul]
    exact congrArg ρ (Subtype.ext (mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 b0)))⟩
  have : Algebra.IsAlgebraic Ω (IsLocalRing.ResidueField R) := .tower_top (K := k⟮y⟯) _
  have bj := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω) (K := IsLocalRing.ResidueField R)
  refine ⟨fun z m => (bj.2 (ρ ⟨z, m⟩)).imp fun a e => (eq ⟨z, m⟩ ⟨_, t a⟩).1 e.symm, fun σ => ?_⟩
  let e : Ω ≃ₐ[k⟮y⟯] _ := .ofBijective (IsScalarTower.toAlgHom _ Ω _) bj
  obtain ⟨γ, h1, h2⟩ := li (e.autCongr σ)
  obtain ⟨σ', h3⟩ := exists_algEquiv_restrict_of_fixes_base₂ (A := k⟮y⟯) J γ.toRingEquiv fun a => γ.commutes ⟨_, jm _ a.2⟩
  refine ⟨γ.restrictScalars Ω, h1, fun a => (h3 a).trans (congrArg J (bj.1 ?_))⟩
  obtain ⟨z, z', e1, e2, e3⟩ := h2 (e a)
  rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply, e.symm_apply_apply] at e3
  refine .trans ((eq ⟨_, t _⟩ z').2 ?_) e3
  change R.valuation (J _ - _) < 1
  rw [← h3, e2]
  exact (congrArg _ (map_sub γ _ _).symm).trans_lt ((FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ R γ h1 _).trans_lt ((eq ⟨_, t a⟩ z).1 e1.symm))
theorem exists_finite_fixes_of_kp (z : Ω') : ∃ S : Set Ω, S.Finite ∧ ∀ γ : Ω' ≃ₐ[Ω] Ω', SurfaceActionWeightCriterion.PreservesValuationSubring₃ γ R → (∀ a ∈ S, γ (J a) = J a) → γ z = z := by
  have H : ∀ w : Ω', ∃ a, w ≠ z → ∃ b, R.valuation (algebraMap Ω Ω' b * (w - z)) = 1 ∧ R.valuation (algebraMap Ω Ω' b * (w - z) - J a) < 1 := fun w => by
    by_cases o : w = z
    · exact ⟨0, (absurd o ·)⟩
    obtain ⟨b, e⟩ := exists_valuation_algebraMap_mul_eq_one c r j g (sub_ne_zero.2 o)
    obtain ⟨a, f⟩ := (residue_surjective_and_exists_lift c r j g).1 _ (mem_valuationSubring_of_valuation_le_one e.le)
    exact ⟨a, fun _ => ⟨b, e, f⟩⟩
  choose a ha using H
  have fin := Polynomial.rootSet_finite (minpoly Ω⟮J y⟯ z) Ω'
  refine ⟨insert y (a '' _), (fin.image a).insert y, fun γ kp fx => by_contra fun o => ?_⟩
  let δ : Ω' ≃ₐ[Ω⟮J y⟯] Ω' := .ofRingEquiv (f := γ.toRingEquiv) fun u => (adjoin_simple_le_iff (K := fixedField (Subgroup.zpowers γ))).2
    (by rintro ⟨_, n, rfl⟩; exact (MulAction.stabilizer _ (J y)).zpow_mem (x := γ) (fx y (.inl rfl)) n) u.2 ⟨γ, Subgroup.mem_zpowers γ⟩
  have rt : ∀ n : ℕ, (δ ^ n) z ∈ (minpoly Ω⟮J y⟯ z).rootSet Ω' := fun n => mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral z), by
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  obtain ⟨b, e1, e2⟩ := ha _ o
  have f := fx _ (.inr ⟨_, by simpa using rt 1, rfl⟩)
  have st : ∀ n : ℕ, R.valuation (algebraMap Ω Ω' b * ((δ ^ n) z - z) - n * J (a (γ z))) < 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ R δ kp] at ih
      convert R.valuation.map_add_lt ih e2 using 2
      simp only [map_sub, map_mul, map_natCast, pow_succ', AlgEquiv.mul_apply]
      rw [show δ (J (a (γ z))) = J (a (γ z)) from f, show δ (algebraMap Ω Ω' b) = _ from γ.commutes b, show δ z = γ z from rfl]
      push_cast; ring
  obtain ⟨m, n, lt, e⟩ := fin.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (δ ^ n) z) rt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := R.valuation.map_sub_lt (st m) (st (m + d + 1))
  rw [← e, sub_sub_sub_cancel_left, ← sub_mul, map_mul, Valuation.map_eq_of_sub_lt _ (((R.valuation.map_sub_swap _ _).trans_lt e2).trans_eq e1.symm), e1, mul_one,
    show ((m + d + 1 : ℕ) : Ω') - m = J (d + 1 : ℕ) by rw [map_natCast]; push_cast; ring, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, _root_.map_eq_zero] at this
  exact this.elim (Nat.cast_ne_zero.2 d.succ_ne_zero) (· (mem_of_isAlgebraic_over_adjoin c j g _))
end
end ProPGrothendieck.HyperbolicCurves
