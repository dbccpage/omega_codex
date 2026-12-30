import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ArchimedeanValuation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantsInClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part09

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup Multiplicative ProPGrothendieck.MeasureValuedCocycles
open Polynomial in
theorem exists_gauss_valuationSubring {k A F : Type} [Field k] [Field A] [Field F] [Algebra k A] [CharZero k] [CharZero A] [IsAlgClosed k] (j : RatFunc A →+* F) {Y : ValuationSubring A} (h : ∀ c, algebraMap k A c ∈ Y) :
    ∃ W : ValuationSubring F, (∀ c, c ∈ Y ↔ j (algebraMap A _ c) ∈ W) ∧ ∀ g, j (constExt k A g) ∈ W := by
  let P := RingHom.ker (mapRingHom (IsLocalRing.residue Y))
  have : P.IsPrime := RingHom.ker_isPrime _
  let e : Y[X] →+* F := (j.comp (algebraMap A[X] _)).comp (mapRingHom Y.subtype)
  have i : Function.Injective e := (j.injective.comp (RatFunc.algebraMap_injective A)).comp (map_injective _ Subtype.val_injective)
  have u := fun y : P.primeCompl => IsUnit.mk0 (e y) ((map_ne_zero_iff e i).2 fun z => y.2 (z ▸ zero_mem P))
  obtain ⟨W, a, b⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime P) u)
  have c : ∀ q, e q ∈ W ∧ (W.valuation (e q) = 1 ↔ q ∉ P) := fun q => by
    rw [← IsLocalization.lift_eq (M := P.primeCompl) (S := Localization.AtPrime P) u q]
    exact ⟨a _, (W.valuation_eq_one_iff ⟨_, a _⟩).symm.trans ((isUnit_map_iff (RingHom.codRestrict _ _ a) _).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ P q))⟩
  have d : ∀ x : Y, e (C x) = j (algebraMap A _ x) := fun x => by simp [e]
  refine ⟨W, fun x => ⟨fun m => d ⟨x, m⟩ ▸ (c _).1, fun m => by_contra fun n => ?_⟩, fun g => ?_⟩
  · have y := (Y.mem_or_inv_mem x).resolve_left n
    have x0 : x ≠ 0 := fun z => n (z ▸ zero_mem _)
    refine (c (C ⟨_, y⟩)).2.1 (((W.valuation_le_one_iff _).2 (c _).1).eq_of_not_lt fun l => ?_) ?_
    · rw [d, ← W.mem_nonunits_iff, W.mem_nonunits_iff_or] at l
      simp_all
    · simpa [P, IsLocalRing.residue_eq_zero_iff] using Y.coe_mem_nonunits_iff.1 (Y.mem_nonunits_iff_or.2 (.inr (show (x⁻¹)⁻¹ ∉ Y by rwa [inv_inv])))
  have t : ∀ q : k[X], e (q.map ((algebraMap k A).codRestrict Y h)) = j (constExt k A (algebraMap _ _ q)) := fun q => by rw [disj_constExt_alg]; simp [e, Polynomial.map_map]; rfl
  rw [← g.num_div_denom, map_div₀, map_div₀, ← t, ← t, ← W.valuation_le_one_iff, map_div₀, (c (g.denom.map _)).2.2 fun z => g.denom_ne_zero (by simpa [P, Polynomial.map_map] using z), div_one,
    W.valuation_le_one_iff]
  exact (c _).1
section
variable {k M Ω k' M' Ω' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [Field k'] [CharZero k'] [IsAlgClosed k'] [Field M'] [Algebra (RatFunc k') M']
  [FiniteDimensional (RatFunc k') M'] [Algebra k' M'] [IsScalarTower k' (RatFunc k') M'] [Field Ω'] [Algebra M' Ω'] [IsAlgClosure M' Ω'] [Algebra k' Ω'] [IsScalarTower k' M' Ω'] [Algebra k k']
theorem character_inertia_generator_eq_of_reduction {p : ℕ} [Fact p.Prime] {ι : M →+* M'} (ce : IsConstExt k k' ι) (e₁ : Ω ≃ₐ[k] k') {v : Ω →+* Ω'} (v1 : ∀ z, v (algebraMap M Ω z) = algebraMap M' Ω' (ι z))
    {b : (Ω' ≃ₐ[M'] Ω') →* (Ω ≃ₐ[M] Ω)} (b1 : Continuous b) (b2 : ∀ γ z, v (b γ z) = γ (v z)) (b3 : Function.Surjective b) {η : Place k' M'} {O W : ValuationSubring Ω'}
    (hO : O.comap (algebraMap _ _) = η.1) (v2 : ∀ z, O.valuation (v z - algebraMap k' Ω' (e₁ z)) < 1) {x : Place k M} {X : ValuationSubring Ω} (hX : X.comap (algebraMap _ _) = x.1)
    (hW : Gd v (X.comap e₁.symm.toRingHom) W) (nf : ∀ r ≠ 0, ∃ c z, z ≠ 0 ∧ algebraMap k' Ω' c * r / v z ∈ valuationPrincipalUnits W) (h1 : ∀ c ∈ X.comap e₁.symm.toRingHom, ∃ a,
      (X.comap e₁.symm.toRingHom).valuation (c - algebraMap k k' a) < 1) (U : Subgroup (Ω ≃ₐ[M] Ω)) (n : ℕ) (l : U.comap b →* Multiplicative (ZMod (p ^ n))) (o : IsOpen U.carrier)
    (lc : IsLocallyConstant l) (ur : ∀ V O' (δ : U.comap b), V ∉ Set.range (pt_up ce) → V ≠ η → Ine V O' δ.1 → l δ = 1) (δ δ' : U.comap b) (kw : ∀ z, z ∈ W ↔ δ'.1 z ∈ W) :
    (∀ V O', V ≠ x → Ine (pt_up ce V) O' δ.1 → b δ' = b δ → l δ' = l δ) ∧ ((∀ O' δ, Ine (pt_up ce x) O' δ → ∃ h, l ⟨δ, h⟩ = 1) → (∀ δ, Ine x X δ → δ ∈ U) →
      (∀ δ, Ine η O δ → b δ = 1) → ∀ ε, NuO p ε x X (b δ') → NuO p (algebraMap k k' ∘ ε) η O δ.1 → l δ' = l δ) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : CharZero M' := charZero_of_injective_algebraMap (algebraMap k' M').injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed M
  have : IsAlgClosed Ω' := IsAlgClosure.isAlgClosed M'
  have n0 := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨n0.ne'⟩
  obtain ⟨Z, _, _, _, _, _, _, _, _, _, _, _, z1, z2, z3, z4⟩ := exists_layer_isUniformiser_of_inertia_le k U o
  obtain ⟨Z', _, _, _, _, _, _, _, _, _, _, _, y1, y2, y3, y4⟩ := exists_layer_isUniformiser_of_inertia_le k' (U.comap b) (o.preimage b1)
  have : CharZero Z := charZero_of_injective_algebraMap (algebraMap k Z).injective
  have a1 := IsScalarTower.algebraMap_apply k M Ω
  have a2 := IsScalarTower.algebraMap_apply k' M' Ω'
  have a3 := IsScalarTower.algebraMap_apply k Z Ω
  have a4 := IsScalarTower.algebraMap_apply k' Z' Ω'
  have a5 := IsScalarTower.algebraMap_apply M Z Ω
  have a6 := IsScalarTower.algebraMap_apply M' Z' Ω'
  have vk : ∀ c, v (algebraMap k Ω c) = algebraMap k' Ω' (algebraMap k k' c) := fun c => by rw [a1, v1, ce.const, a2]
  have i := (algebraMap Z' Ω').injective
  obtain ⟨j, hj⟩ : ∃ j : Z →+* Z', ∀ z, algebraMap Z' Ω' (j z) = v (algebraMap Z Ω z) := by
    choose j hj using fun z => y3 (v (algebraMap Z Ω z)) fun γ m => let ⟨s, e⟩ := (z2 _).1 m; (b2 γ _).symm.trans (congrArg v (e ▸ s.commutes z))
    exact ⟨⟨⟨⟨j, i (by simp [hj])⟩, fun _ _ => i (by simp [hj])⟩, i (by simp [hj]), fun _ _ => i (by simp [hj])⟩, hj⟩
  have jm : ∀ z, j (algebraMap M Z z) = algebraMap M' Z' (ι z) := fun z => i (by rw [hj, ← a5, v1, a6])
  have cz : IsConstExt k k' j := ⟨fun g => by rw [IsScalarTower.algebraMap_apply _ M Z, jm, ce.base, ← IsScalarTower.algebraMap_apply], fun c => i (by rw [hj, ← a3, vk, a4]), by
    rw [← Module.finrank_mul_finrank _ M' Z', ← Module.finrank_mul_finrank _ M Z, ce.deg, y1, z1, U.index_comap_of_surjective b3]⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (p ^ n)
  obtain ⟨κ, k1⟩ : ∃ κ : Multiplicative (ZMod (p ^ n)) →* k, Function.Injective κ := ⟨(AddChar.zmodChar _ hξ.pow_eq_one).toMonoidHom,
    (injective_iff_map_eq_one _).2 fun a e => ((AddChar.zmodChar_primitive_of_primitive_root _ hξ).zmod_char_eq_one_iff _ a.toAdd).1 e⟩
  obtain ⟨r, r0, hr⟩ := FinitelyGeneratedFields.km M' Ω' (U.comap b) ((((v.comp (algebraMap k Ω)).toMonoidHom.comp κ).toHomUnits).comp l) (lc.comp ((v.comp (algebraMap k Ω)).toMonoidHom.comp κ).toHomUnits) fun g h => by
    show g.1 (v (algebraMap k Ω _)) = v (algebraMap k Ω _)
    rw [vk, a2, g.1.commutes]
  replace hr : ∀ g : U.comap b, g.1 r = v (algebraMap k Ω (κ (l g))) * r := hr
  obtain ⟨c, z, z0, hz⟩ := nf r r0
  have kp : ∀ a, κ a ^ p ^ n = 1 := fun a => by rw [← map_pow, show a ^ p ^ n = 1 by simpa using pow_card_eq_one (x := a), map_one]
  have sp : ∀ g : U.comap b, (∀ z, z ∈ W ↔ g.1 z ∈ W) → b g z = algebraMap k Ω (κ (l g)) * z := fun g w => by
    have := (div_mem_valuationPrincipalUnits_iff (valuation_map_eq_one_of_ne_zero v hW.2 z0)).1 hz
    have t := (valuation_map_lt_one_iff₆ g.1.toRingHom w _).2 this
    rw [show g.1.toRingHom _ = v (algebraMap k Ω (κ (l g))) * (algebraMap k' Ω' c * r - v z) + (v (algebraMap k Ω (κ (l g)) * z) - v (b g z)) by
      simp [hr, a2, b2]; ring] at t
    exact (eq_of_valuation_map_sub_lt_one v hW.2 (add_sub_cancel_left (_ * _) (v _ - v _) ▸ W.valuation.map_sub_lt t (by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (W.valuation_le_one ⟨_, hW.2 _⟩) zero_le this))).symm
  obtain ⟨f, hf⟩ := y3 (r ^ p ^ n) fun g m => by rw [map_pow, hr ⟨g, m⟩, mul_pow, ← map_pow, ← map_pow, kp]; simp
  have f0 : f ≠ 0 := fun e => pow_ne_zero _ r0 (by rw [← hf, e, map_zero])
  have gw : Gd j (X.comap e₁.symm.toRingHom) (W.comap (algebraMap Z' Ω')) := ⟨fun c => (hW.1 c).trans (a4 c ▸ .rfl), fun g => show algebraMap Z' Ω' _ ∈ W from hj g ▸ hW.2 _⟩
  obtain ⟨g, hg⟩ : ∃ g, algebraMap Z Ω g = z ^ p ^ n := by
    obtain ⟨a, m, d, m', d0, e⟩ := exists_mul_eq_mem_span_range_of_isConstExt cz (disj_basis cz) f
    obtain ⟨c', g, g0, u⟩ := exists_mul_div_mem_principalUnits_of_mem_adjoin cz.const h1 (IntermediateField.mem_adjoin_iff_div.2 ⟨a, Algebra.span_le_adjoin _ _ m, d, Algebra.span_le_adjoin _ _ m', eq_div_of_mul_eq d0 e⟩) f0
    replace u : algebraMap k' Ω' c' * r ^ p ^ n / v (algebraMap Z Ω g) ∈ valuationPrincipalUnits W := by simpa [valuationPrincipalUnits, hf, hj, ← a4] using (valuation_map_lt_one_iff₆ (algebraMap Z' Ω') (fun _ => .rfl) _).2 (u _ gw)
    have q := mul_mem (pow_mem hz (p ^ n)) (zpow_mem_valuationPrincipalUnits u (-1))
    have g1 := div_ne_zero (pow_ne_zero (p ^ n) z0) ((map_ne_zero (algebraMap Z Ω)).2 g0)
    rw [show _ * _ = algebraMap k' Ω' (c ^ p ^ n / c') / v (z ^ p ^ n / algebraMap Z Ω g) by simp only [map_div₀, map_pow, zpow_neg_one, div_pow, mul_pow]; field_simp,
      div_mem_valuationPrincipalUnits_iff (valuation_map_eq_one_of_ne_zero v hW.2 g1)] at q
    obtain ⟨s, t⟩ := h1 _ ((hW.1 _).2 (sub_add_cancel (algebraMap k' Ω' _) (v _) ▸ add_mem (W.mem_of_valuation_le_one _ q.le) (hW.2 _)))
    rw [← valuation_map_lt_one_iff₆ _ hW.1, map_sub, ← vk] at t
    exact ⟨algebraMap k Z s * g, by rw [map_mul, ← a3, eq_of_valuation_map_sub_lt_one v hW.2 (by simpa only [sub_sub_sub_cancel_left] using W.valuation.map_sub_lt q t : W.valuation (v (algebraMap k Ω s) - v (z ^ p ^ n / algebraMap Z Ω g)) < 1),
      div_mul_cancel₀ _ (div_ne_zero_iff.1 g1).2]⟩
  have rd : IsReductionUpToConstant k' j (W.comap (algebraMap Z' Ω')) f g := ⟨fun e => pow_ne_zero _ z0 (by rw [← hg, e, map_zero]), c ^ p ^ n, (valuation_map_lt_one_iff₆ (algebraMap Z' Ω') (fun _ => .rfl) _).1 (by
    simpa [hf, hj, hg, ← a4, div_pow, mul_pow] using (show W.valuation _ < 1 from pow_mem hz (p ^ n)))⟩
  obtain ⟨γ, g1⟩ := (y2 _).1 δ.2
  obtain ⟨ν, g2⟩ := (z2 _).1 δ'.2
  have fin : ∀ y u O₀ O' t t' τ τ' ζ, ReducesToPlace j (X.comap e₁.symm.toRingHom) y u → Ine y O₀ ν → Ine u O' γ → IsUnif y t → IsUnif u t' → τ ^ p ^ n = algebraMap Z Ω t →
      τ' ^ p ^ n = algebraMap Z' Ω' t' → ν τ = ζ * τ → γ τ' = v ζ * τ' → (∀ u' ≠ u, ReducesToPlace j (X.comap e₁.symm.toRingHom) y u' → ∀ V : Place k' M', u'.1.comap (algebraMap M' Z') = V.1 →
        ∀ O' (δ : U.comap b), Ine V O' δ.1 → l δ = 1) → l δ' = l δ := fun y u O₀ O' t t' τ τ' ζ d i1 i2 t1 t2 s1 s2 s3 s4 h => by
    have e1 := apply_root_eq_zpow_mul_of_dvd_ord_sub i1 t1 rd.1 n0 s1 s3 hg.symm (dvd_ord_reduction_sub_ord cz h1 (fun a w q w0 => (exists_valuation_pow_lt₂ hX _ (e₁.symm w) ((valuation_map_lt_one_iff₆ e₁.symm.toRingHom (fun _ => .rfl) a).2 q) (by simpa using w0)).imp fun m q => by
      rw [← map_pow, ← div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (by simpa using w0))), ← map_div₀] at q ⊢
      exact (valuation_map_lt_one_iff₆ e₁.symm.toRingHom (fun _ => .rfl) _).1 (by simpa using q)) gw d rd fun u' m d' => by
        obtain ⟨O', q⟩ := ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := Ω') u'.1
        obtain ⟨V, w⟩ := exists_place_eq_comap (M := M') (algebraMap_mem_and_ne_top_of_comap_eq_place q).1 (algebraMap_mem_and_ne_top_of_comap_eq_place q).2
        exact pow_dvd_ord_of_Ine_fixes_root q f0 hf.symm fun s m' => by
          simpa [h u' m d' V (by rw [← w, ← q, IsScalarTower.algebraMap_eq M' Z' Ω']; rfl) O' ⟨_, (y2 _).2 ⟨s, rfl⟩⟩ ⟨w, m'.2⟩] using hr ⟨_, (y2 _).2 ⟨s, rfl⟩⟩)
    have e2 := apply_root_eq_zpow_mul_of_dvd_ord_sub i2 t2 f0 n0 s2 s4 hf.symm (m := ord u f) (by simp)
    rw [show ν z = _ from (congrArg (· z) g2).trans (sp δ' kw), mul_left_inj' z0] at e1
    rw [show γ r = _ from (congrArg (· r) g1).trans (hr δ), mul_left_inj' r0, ← map_zpow₀, ← e1] at e2
    exact k1 ((algebraMap k Ω).injective (v.injective e2)).symm
  have gen : ∀ u' (φ : Z →ₐ[k] k') (V : Place k' M'), IsVal j u' φ → u'.1.comap (algebraMap M' Z') = V.1 → V ∉ Set.range (pt_up ce) ∧
      (V = η → ∀ z, φ (algebraMap M Z z) = e₁ (algebraMap M Ω z)) := fun u' φ V a e => by
    have t : ∀ z, V.1.valuation (ι z - algebraMap k' M' (φ (algebraMap M Z z))) < 1 := fun z => (valuation_map_lt_one_iff₆ (algebraMap M' Z') (W := u'.1) (fun _ => e ▸ .rfl) _).1 (by
      rw [map_sub, ← jm, show algebraMap M' Z' (algebraMap k' M' _) = algebraMap k' Z' _ from i (by rw [← a6, ← a2, a4])]; exact a _)
    refine ⟨fun ⟨T, q⟩ => T.2.2 (top_unique fun z _ => (show _ = T.1 from pt_up_over ce T).le (show ι z ∈ _ from q ▸ sub_add_cancel (ι z) _ ▸
      add_mem (V.1.mem_of_valuation_le_one _ (t z).le) (V.2.1 _))), fun q z => eq_of_valuation_map_sub_lt_one _ V.2.1 (sub_sub_sub_cancel_left _ _ (ι z) ▸ V.1.valuation.map_sub_lt ?_ (t z))⟩
    exact (valuation_map_lt_one_iff₆ (algebraMap M' Ω') (W := O) (fun _ => by rw [q, ← hO]; rfl) _).1 (by rw [map_sub, ← v1, ← a2]; exact v2 _)
  refine ⟨fun V O' m h e => ?_, fun h hU hη ε n1 n2 => ?_⟩
  · obtain ⟨u, q⟩ := exists_place_eq_comap (M := Z') (algebraMap_mem_and_ne_top_of_comap_eq_place h.1).1 (algebraMap_mem_and_ne_top_of_comap_eq_place h.1).2
    have w : (O'.comap v).comap (algebraMap M Ω) = V.1 := by rw [← show _ = V.1 from pt_up_over ce V, ← h.1]; exact SetLike.ext fun z => by simp [v1]
    obtain ⟨y, s⟩ := exists_place_eq_comap (M := Z) (algebraMap_mem_and_ne_top_of_comap_eq_place w).1 (algebraMap_mem_and_ne_top_of_comap_eq_place w).2
    have d : Over j u y := by show _ = _; rw [← q, ← s]; exact SetLike.ext fun z => by simp [hj]
    obtain ⟨t, ht⟩ := exists_isUnif_thm y
    obtain ⟨τ, s1⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap Z Ω t) n0
    have s2 := (div_mul_cancel₀ (ν τ) fun e : τ = 0 => ht.1 (by simpa [e, zero_pow n0.ne'] using s1.symm)).symm
    have s3 : ∀ z, v (ν z) = γ (v z) := fun z => (congrArg (v <| · z) (g2.trans e)).trans ((b2 _ z).trans (congrArg (· (v z)) g1.symm))
    have s4 : ∀ z, z ∈ O' ↔ γ z ∈ O' := fun z => (h.2 z).trans (g1 ▸ .rfl)
    refine fin y u _ O' t _ τ (v τ) _ (.inl d) ⟨s, fun z => (s4 _).trans (s3 z ▸ .rfl)⟩ ⟨q, s4⟩ ht (isUnif_over_thm cz d ht) s1 (by rw [← map_pow, s1, hj]) s2
      (by rw [← s3, ← map_mul, ← s2]) fun u' a d' T c O'' δ => d'.elim (fun d' => (a ((pt_up_eq cz d').trans (pt_up_eq cz d).symm)).elim) fun ⟨φ, c1, c2⟩ =>
        ur T O'' δ (gen _ φ T c1 c).1 fun c3 => m (place_eq_of_le₂ fun z c4 => hX.le ?_)
    simpa [(gen _ φ T c1 c).2 c3] using c2 (algebraMap M Z z) (s.le (show algebraMap Z Ω _ ∈ O'.comap v from a5 z ▸ w.ge c4))
  obtain ⟨u, q⟩ := exists_place_eq_comap (M := Z') (algebraMap_mem_and_ne_top_of_comap_eq_place hO).1 (algebraMap_mem_and_ne_top_of_comap_eq_place hO).2
  obtain ⟨y, s⟩ := exists_place_eq_comap (M := Z) (algebraMap_mem_and_ne_top_of_comap_eq_place hX).1 (algebraMap_mem_and_ne_top_of_comap_eq_place hX).2
  obtain ⟨t, ht⟩ := exists_isUnif_thm x
  obtain ⟨t', ht'⟩ := exists_isUnif_thm η
  obtain ⟨τ, s1⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) n0
  obtain ⟨τ', s2⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M' Ω' t') n0
  have d : IsVal j u (e₁.toAlgHom.comp (IsScalarTower.toAlgHom k Z Ω)) := fun z => (valuation_map_lt_one_iff₆ (algebraMap Z' Ω') (W := O) (fun _ => q ▸ .rfl) _).1 (by rw [map_sub, hj, ← a4]; exact v2 _)
  refine fin y u X O _ _ τ τ' _ (.inr ⟨_, d, fun z m => by simpa using s.ge m⟩) ⟨s, fun z => (n1.1.2 z).trans (g2 ▸ .rfl)⟩ ⟨q, fun z => (n2.1.2 z).trans (g1 ▸ .rfl)⟩ (z4 x y X t hX s hU ht)
    (y4 η u O t' hO q (fun δ m => show b δ ∈ U from hη δ m ▸ one_mem U) ht') (a5 t ▸ s1) (a6 t' ▸ s2) ((congrArg (· τ) g2).trans (n1.2 t n τ ht s1))
    ((congrArg (· τ') g1).trans ((n2.2 t' n τ' ht' s2).trans (by rw [v1, ce.const]; rfl))) fun u' a d' T c O'' δ => d'.elim (fun d' m => ?_) fun ⟨φ, c1, c2⟩ =>
      ur T O'' δ (gen _ φ T c1 c).1 fun c3 => a ?_
  · obtain rfl : T = pt_up ce x := pt_up_eq ce (SetLike.ext fun z => by
      rw [← c, ← hX, IsScalarTower.algebraMap_eq M Z Ω, ← ValuationSubring.comap_comap, s, ← d']; simp [jm])
    exact (h O'' δ m).2
  let ψ : Z →ₐ[M] Ω := ⟨e₁.symm.toRingHom.comp φ, fun z => e₁.symm_apply_eq.2 ((gen _ φ T c1 c).2 c3 z)⟩
  let σ := AlgEquiv.ofBijective (ψ.liftNormal Ω) (AlgHom.normal_bijective M Ω Ω _)
  have σ1 : ∀ z, σ (algebraMap Z Ω z) = e₁.symm (φ z) := ψ.liftNormal_commutes Ω
  have σ2 : (X.comap σ.toRingHom).comap (algebraMap M Ω) = x.1 := hX ▸ SetLike.ext fun z => by simp
  obtain ⟨y', s'⟩ := exists_place_eq_comap (M := Z) (algebraMap_mem_and_ne_top_of_comap_eq_place σ2).1 (algebraMap_mem_and_ne_top_of_comap_eq_place σ2).2
  obtain rfl : y = y' := place_eq_of_le₂ fun z m => s'.le (show σ _ ∈ X from σ1 z ▸ c2 z m)
  obtain ⟨ρ, w⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := Z) X _ (s.trans s'.symm)
  obtain ⟨μ, m⟩ := (z2 _).1 (hU (σ * ρ.restrictScalars M) ⟨hX, fun z => (w z).symm⟩)
  refine ((pts k' Z' j cz).1 _).unique ((AlgHom.ext fun z => e₁.symm_apply_eq.1 ?_ : φ = e₁.toAlgHom.comp (IsScalarTower.toAlgHom k Z Ω)) ▸ c1) d
  exact (σ1 z).symm.trans ((congrArg σ (ρ.commutes z).symm).trans ((congrArg (· (algebraMap Z Ω z)) m.symm).trans (μ.commutes z)))
end
end ProPGrothendieck.CuspidalExtension
end
noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.MeasureValuedCocycles
theorem exists_aut_fixing_adjoin_map_valuationSubring {A B F : Type} [Field A] [Field B] [Field F] [Algebra A F] [CharZero A] [IsAlgClosed F] {v : B →+* F} [Algebra.IsAlgebraic (IntermediateField.adjoin A (Set.range v)) F]
    {W W' : ValuationSubring F} (h : ∀ f ∈ IntermediateField.adjoin A (Set.range v), f ∈ W ↔ f ∈ W') :
    ∃ t : F ≃+* F, (∀ f ∈ IntermediateField.adjoin A (Set.range v), t f = f) ∧ ∀ z, z ∈ W ↔ t z ∈ W' := by
  have : IsAlgClosure (IntermediateField.adjoin A (Set.range v)) F := ⟨inferInstance, inferInstance⟩
  have : CharZero (IntermediateField.adjoin A (Set.range v)) := charZero_of_injective_algebraMap (algebraMap A _).injective
  obtain ⟨t, e⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := IntermediateField.adjoin A (Set.range v)) W W' (ValuationSubring.ext _ _ fun f => h f.1 f.2)
  exact ⟨t, fun f m => t.commutes ⟨f, m⟩, fun z => (e z).symm⟩
theorem exists_constantReduction_after_correction {k A B F M : Type} [Field k] [Field A] [Field B] [Field F] [Field M] [Algebra k A] [Algebra k B] [Algebra M F] [IsAlgClosure M F] [CharZero A] (u : A →+* F) {v : B →+* F}
    (hv : ∀ c, v (algebraMap k B c) = u (algebraMap k A c)) (g : ∀ S : Subfield F, (∀ a, u a ∈ S) → (∀ a, v a ∈ S) → ∀ z, algebraMap M F z ∈ S) {X : ValuationSubring A}
    (h1 : ∀ c ∈ X, ∃ a, X.valuation (c - algebraMap k A a) < 1) {W W' : ValuationSubring F} (a : (∀ c, c ∈ X ↔ u c ∈ W) ∧ ∀ g, v g ∈ W) (b : (∀ c, c ∈ X ↔ u c ∈ W') ∧ ∀ g, v g ∈ W') :
    (∃ t : F ≃ₐ[M] F, (∀ a, t (u a) = u a) ∧ (∀ a, t (v a) = v a) ∧ ∀ z, z ∈ W ↔ t z ∈ W') ∧ ∀ [IsAlgClosed A] [IsAlgClosed B] [CharZero B],
      (∀ r ≠ 0, ∃ c z, z ≠ 0 ∧ u c * r / v z ∈ valuationPrincipalUnits W) ∧ ∀ t : F ≃ₐ[M] F, (∀ a, t (u a) = u a) → (∀ a, t (v a) = v a) → (∀ z, z ∈ W ↔ t z ∈ W) → t = 1 := by
  let := u.toAlgebra
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed M
  have m := fun a => IntermediateField.subset_adjoin A (Set.range v) ⟨a, rfl⟩
  replace g := g (IntermediateField.adjoin A (Set.range v)).toSubfield (IntermediateField.algebraMap_mem _) m
  have : Algebra.IsAlgebraic (IntermediateField.adjoin A (Set.range v)) F := by
    let := ((algebraMap M F).codRestrict (IntermediateField.adjoin A (Set.range v)) g).toAlgebra
    have : IsScalarTower M (IntermediateField.adjoin A (Set.range v)) F := .of_algebraMap_eq fun _ => rfl
    exact .tower_top (K := M) _
  obtain ⟨t, e, w⟩ := exists_aut_fixing_adjoin_map_valuationSubring fun f => Gd_mem_iff_of_mem_adjoin hv h1 a b (f := f)
  refine ⟨⟨{ t with commutes' := fun z => e _ (g z) }, fun a => e _ (IntermediateField.algebraMap_mem _ a), fun a => e _ (m a), w⟩,
    fun r => exists_mul_div_mem_principalUnits_of_isAlgebraic hv h1 a (Algebra.IsAlgebraic.isAlgebraic r), fun t x y s => AlgEquiv.ext fun z => ?_⟩
  have : CharZero F := charZero_of_injective_algebraMap u.injective
  have : CharZero M := (algebraMap M F).charZero
  have := (MulAction.stabilizer (F ≃ₐ[M] F) z).quotient_finite_of_isOpen (stabilizer_isOpen_of_isIntegral z)
  obtain ⟨n, n0, -, q⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := MulAction.stabilizer (F ≃ₐ[M] F) z) Subgroup.index_ne_zero_of_finite t
  exact apply_eq_self_of_pow_apply_of_stabilises hv h1 a (MulSemiringAction.toRingAut _ F t) x y s z n0.ne' (map_pow (MulSemiringAction.toRingAut (F ≃ₐ[M] F) F) t n ▸ q)
theorem constantReduction_main : GenericPointSpecialisations := by
  intro p _ C
  obtain ⟨C', _, e₁, ι, v, b₁, b₂, b₀, η, O, ce, ek, v1, c1, c2, c0, s, k, a, hO, v2, d⟩ := exists_curve_over_functionField_diagonal_place C
  have : ∀ D : FunctionFieldGaloisData, CharZero D.Ω ∧ CharZero D.M ∧ IsAlgClosed D.Ω := fun D => ⟨(RingHom.charZero_iff D.c.injective).1 inferInstance,
    charZero_of_injective_algebraMap (algebraMap D.k D.M).injective, IsAlgClosure.isAlgClosed D.M⟩
  obtain ⟨_, _, _⟩ := this C
  obtain ⟨_, _, _⟩ := this C'
  have up := FunctionFieldAdelesRiemannRoch.pt_up_over ce
  have i : ∀ {V O' δ}, Ine (FunctionFieldAdelesRiemannRoch.pt_up ce V) O' δ → Ine V (O'.comap v) (b₀ δ) := fun {V O' δ} h => ⟨by
    rw [← show _ = V.1 from up V, ← h.1]; exact SetLike.ext fun z => by simp [v1], fun z => (h.2 _).trans (c0.2 δ z ▸ .rfl)⟩
  have G : Gpd p C C' (algebraMap _ _) b₁ b₂ b₀ ⟨_, FunctionFieldAdelesRiemannRoch.pt_up_inj ce⟩ η O := by
    refine ⟨c1.1, c2.1, c0.1, s, (FunctionFieldAdelesRiemannRoch.ext _ _ ι ce).1, k, fun δ => AlgEquiv.ext fun z => v.injective
      ((c2.2 _ z).trans (c0.2 δ z).symm), a, fun γ => (CurvesBelowTowersStatements.chi_eq p (C'.c.comp e₁.toRingHom) (b₁ γ).toRingEquiv γ.toRingEquiv (c1.2 γ)).symm, fun ⟨V, e⟩ => V.2.2 (top_unique fun z _ => ?_),
      hO, d, fun V O' δ n h => AlgEquiv.ext fun z => ?_, fun V O' δ h => ⟨_, i h⟩, fun ε V δ ⟨O', h, w⟩ => ⟨_, i h, fun t e r x y => v.injective ?_⟩, fun γ V V' h z z' e => ?_⟩
    · rw [← show _ = V.1 from up V, show FunctionFieldAdelesRiemannRoch.pt_up ce V = η from e, ← hO]
      show algebraMap _ _ (ι z) ∈ O
      rw [← v1, ← sub_add_cancel (v _) (C'.c (e₁ _))]
      exact add_mem (O.mem_of_valuation_le_one _ (v2 _).le) (hO.ge (η.2.1 _))
    · have m := map_mem_valuationSubring_of_isAlgebraic (M := C.M) v (W := O') fun z => by_contra fun y => n ⟨⟨V.1.comap ι, fun c => show ι _ ∈ V.1 from ce.const c ▸ V.2.1 _, fun o =>
        y (v1 z ▸ h.1.ge (o.ge (ValuationSubring.mem_top z)))⟩, (FunctionFieldAdelesRiemannRoch.pt_up_eq ce (by rfl)).symm⟩
      obtain ⟨c, w⟩ := fr_res h.1 (m z)
      have := (valuation_map_lt_one_iff₆ δ.toRingHom h.2 _).2 w
      rw [map_sub, show δ.toRingHom (algebraMap _ _ _) = _ from δ.commutes _, show δ.toRingHom _ = _ from (c0.2 δ z).symm] at this
      exact eq_of_valuation_map_sub_lt_one v m (sub_sub_sub_cancel_right (v (b₀ δ z)) (v z) _ ▸ O'.valuation.map_sub_lt this w)
    · rw [c0.2, w (ι t) e (v r) (isUnif_over_thm ce (up V) x) (by rw [← map_pow, y, v1]), map_mul, v1, ce.const]; rfl
    have r := γ.restrictNormal_commutes C'.M
    have j := (algebraMap C'.M C'.Ω).injective
    obtain rfl : γ.restrictNormal C'.M z = z' := j ((r z).trans e)
    exact SetLike.ext_iff.1 (congrArg Subtype.val (FunctionFieldAdelesRiemannRoch.pt_up_eq ce (V := V) (V' := ⟨(FunctionFieldAdelesRiemannRoch.pt_up ce V').1.comap (γ.restrictNormal C'.M).toRingHom, fun c => let ⟨c', o⟩ := C'.kp γ c
      show γ.restrictNormal C'.M _ ∈ _ from j ((r _).trans o) ▸ (FunctionFieldAdelesRiemannRoch.pt_up ce V').2.1 c', fun o => (FunctionFieldAdelesRiemannRoch.pt_up ce V').2.2 (top_unique fun z _ =>
        (γ.restrictNormal C'.M).apply_symm_apply z ▸ o.ge (ValuationSubring.mem_top _))⟩) (SetLike.ext fun y => by
        have o := ((b₂ γ).restrictNormal_commutes C.M y).symm
        rw [h y _ o, ← show _ = V'.1 from up V']
        exact iff_of_eq (congrArg (· ∈ (FunctionFieldAdelesRiemannRoch.pt_up ce V').1) (j ((r _).trans (by rw [← v1, ← c2.2, o, v1]))))))).symm z
  refine ⟨C', _, b₁, b₂, b₀, _, η, O, G, fun x X hX => ?_⟩
  obtain ⟨-, -, -, -, -, -, rs, -, -, nη, -, -, hη, -⟩ := G
  let := C.c.toAlgebra
  let := C'.c.toAlgebra
  have : IsScalarTower C.k C.M C.Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C'.k C'.M C'.Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨e, rfl⟩ : ∃ e : C.Ω ≃ₐ[C.k] C'.k, e.toRingEquiv = e₁ := ⟨{ e₁ with commutes' := ek }, rfl⟩
  have vk : ∀ c, v (algebraMap C.k C.Ω c) = C'.c (algebraMap C.k C'.k c) := fun c => (v1 _).trans (congrArg _ (ce.const c))
  have g : ∀ S : Subfield C'.Ω, (∀ a, C'.c a ∈ S) → (∀ a, v a ∈ S) → ∀ z, algebraMap C'.M C'.Ω z ∈ S := fun S y w z => by
    obtain ⟨a, m, d, m', d0, q⟩ := exists_mul_eq_mem_span_range_of_isConstExt ce (disj_basis ce) z
    have t := (Submodule.span_le (s := Set.range ι) (p := ((S.comap (algebraMap C'.M C'.Ω)).toIntermediateField y).toSubmodule)).2 (by rintro _ ⟨z, rfl⟩; exact show algebraMap _ _ (ι z) ∈ S from v1 z ▸ w _)
    rw [eq_div_of_mul_eq d0 q, map_div₀]
    exact div_mem (t m) (t m')
  have h1 : ∀ c ∈ X.comap e.symm.toRingHom, ∃ a, (X.comap e.symm.toRingHom).valuation (c - algebraMap C.k C'.k a) < 1 := fun c m => (fr_res hX m).imp fun a q =>
    (valuation_map_lt_one_iff₆ e.symm.toRingHom (fun _ => .rfl) _).1 (by rw [map_sub, show e.symm.toRingHom (algebraMap _ _ a) = _ from e.symm.commutes a]; exact q)
  obtain ⟨W, w1, w2⟩ := exists_gauss_valuationSubring (k := C.k) ((algebraMap C'.M C'.Ω).comp (algebraMap (RatFunc C'.k) _)) (Y := X.comap e.symm.toRingHom) fun c =>
    show e.symm _ ∈ X from (e.symm.commutes c).symm ▸ (algebraMap_mem_and_ne_top_of_comap_eq_place hX).1 c
  simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply C'.k _ C'.M, ← ce.base, ← v1] at w1 w2
  have hW : Gd v (X.comap e.symm.toRingHom) W := ⟨w1, map_mem_valuationSubring_of_isAlgebraic (M := C.M) v (map_mem_valuationSubring_of_isAlgebraic (M := RatFunc C.k) (v.comp (algebraMap _ _)) w2)⟩
  obtain ⟨nf, tr⟩ := (exists_constantReduction_after_correction C'.c vk g h1 hW hW).2
  have ad : ∀ γ : C'.G, (∀ z, z ∈ X ↔ b₁ γ z ∈ X) → ∃ t : C'.Ω ≃ₐ[C'.M] C'.Ω, b₀ t = 1 ∧ ∀ z, z ∈ W ↔ γ (t z) ∈ W := fun γ h => by
    obtain ⟨t, -, y, w⟩ := (exists_constantReduction_after_correction C'.c vk g h1 hW (W' := W.comap γ.toRingHom) ⟨fun c => by
      obtain ⟨c, rfl⟩ := e.surjective c
      exact .trans (by simpa using h c) ((hW.1 _).trans (iff_of_eq (congrArg (· ∈ W) (c1.2 γ c)))), fun z => show γ _ ∈ W from c2.2 γ z ▸ hW.2 _⟩).1
    exact ⟨t, AlgEquiv.ext fun z => v.injective ((c0.2 t z).trans (y z)), w⟩
  have k1 := fun δ => (k _).2 ⟨δ, rfl⟩
  let D : Subgroup (C'.Ω ≃ₐ[C'.M] C'.Ω) := ⟨⟨⟨{δ | ∀ z, z ∈ W ↔ δ z ∈ W}, fun u w z => (w z).trans (u _)⟩, fun _ => .rfl⟩, fun {δ} u z => by
    simpa using (u (δ.symm z)).symm⟩
  have bj : Function.Bijective (b₀.comp D.subtype) := ⟨(injective_iff_map_eq_one _).2 fun δ q => Subtype.ext (tr _ (fun _ => δ.1.commutes _)
    (fun z => (c0.2 _ z).symm.trans (congrArg (v <| · z) q)) δ.2), fun δ => by
      obtain ⟨δ, rfl⟩ := s δ
      obtain ⟨t, y, w⟩ := ad (δ.restrictScalars _) fun z => by rw [k1]; rfl
      exact ⟨⟨δ * t, w⟩, by simp [y]⟩⟩
  have : CompactSpace D := isCompact_iff_compactSpace.1 (IsClosed.isCompact (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun δ n => by
    obtain ⟨z, n⟩ := not_forall.1 n
    refine Filter.mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := C'.M) z).preimage (continuous_const_mul δ⁻¹)).mem_nhds (by simp)) fun t m q => n ?_
    exact (show t z = δ z from δ.symm_apply_eq.1 m) ▸ q z)))
  let f := MulEquiv.ofBijective _ bj
  have f1 : ∀ δ, b₀ (f.symm δ) = δ := f.apply_symm_apply
  have th : ∀ V O₀ δ, Ine V O₀ δ → ∃ O' δ', Ine (FunctionFieldAdelesRiemannRoch.pt_up ce V) O' δ' ∧ b₀ δ' = δ := fun V O₀ δ h => by
    obtain ⟨O', q⟩ := ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := C'.Ω) (FunctionFieldAdelesRiemannRoch.pt_up ce V).1
    obtain ⟨ρ, w⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := C.M) O₀ _ (h.1.trans (i (δ := 1) ⟨q, fun _ => .rfl⟩).1.symm)
    obtain ⟨ρ, rfl⟩ := s ρ
    obtain ⟨δ, rfl⟩ := s δ
    replace w : ∀ z, z ∈ O₀ ↔ ρ (v z) ∈ O' := fun z => (w z).symm.trans (c0.2 ρ z ▸ .rfl)
    have u : ∀ (τ : C'.Ω ≃ₐ[C'.M] C'.Ω) c, τ (C'.c c) ∈ O' := fun τ c => (congrArg (· ∈ O') (τ.commutes _)).mpr (q.ge ((FunctionFieldAdelesRiemannRoch.pt_up ce V).2.1 c))
    obtain ⟨t, y, -, z⟩ := (exists_constantReduction_after_correction v (fun c => (vk c).symm) (fun S a b => g S b a) (fun _ m => fr_res h.1 m) (W := O'.comap ρ.toRingHom) (W' := O'.comap (ρ * δ).toRingHom) ⟨w, u ρ⟩
      ⟨fun c => (h.2 c).trans ((w _).trans (c0.2 δ c ▸ .rfl)), u _⟩).1
    exact ⟨_, δ * t, ⟨q ▸ SetLike.ext fun z => by simp, z⟩, AlgEquiv.ext fun z => v.injective (by rw [c0.2, c0.2, AlgEquiv.mul_apply, y])⟩
  refine ⟨D.subtype.comp f.symm, continuous_subtype_val.comp (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := f.toEquiv) (c0.1.comp continuous_subtype_val)), f1,
    fun x₁ x₂ y z => ?_, th, fun U n l o _ lc ur => ⟨fun V O' δ δ' m h q => (character_inertia_generator_eq_of_reduction ce e v1 c0.1 c0.2 s hO v2 hX hW nf h1 U n l o lc ur δ δ' (q ▸ (f.symm _).2)).1 V O' m h (q ▸ f1 _),
      fun h ε ν δ δ' _ n1 n2 q => (character_inertia_generator_eq_of_reduction ce e v1 c0.1 c0.2 s hO v2 hX hW nf h1 U n l o lc ur δ δ' (q ▸ (f.symm _).2)).2 h (fun δ m => let ⟨O', t, a, b⟩ := th x X δ m
        b ▸ (h O' t a).1) (fun δ => hη η O δ nη) ε ((show b₀ δ' = ν from q ▸ f1 ν) ▸ n1) n2⟩⟩
  obtain ⟨γ, rfl, d2, -⟩ := d x₁
  obtain ⟨δ, q⟩ := s { ((b₁ γ)⁻¹ * x₂).toRingEquiv with commutes' := fun z => (b₁ γ).symm_apply_eq.2 (y z).symm }
  obtain ⟨t, t1, t2⟩ := ad (γ * δ.restrictScalars _) (by simpa [k1] using z)
  obtain ⟨γ', g1, g2, g3⟩ : ∃ γ' : C'.G, b₁ γ' = b₁ γ ∧ b₂ γ' = x₂ ∧ ∀ z, z ∈ W ↔ γ' z ∈ W := ⟨γ * δ.restrictScalars _ * t.restrictScalars _, by simp [k1], by
    rw [map_mul, map_mul, rs, rs, t1, q, d2]; exact AlgEquiv.ext fun z => (b₁ γ).apply_symm_apply _, t2⟩
  refine ⟨γ', g1, g2, fun δ δ' m => ?_⟩
  obtain ⟨μ, w⟩ := (k (γ' * (f.symm δ).1.restrictScalars _ * γ'⁻¹)).1 (by simp [k1])
  refine .trans (congrArg (·.1.restrictScalars C'.L) (f.symm_apply_eq.2 (AlgEquiv.restrictScalars_injective C.L ?_) : f.symm δ' = ⟨μ, fun z => ?_⟩)) w
  swap
  · exact m.trans (.symm ((rs μ).symm.trans (by rw [w, map_mul, map_mul, map_inv, g2, rs, f1])))
  · rw [show μ z = _ from congrArg (· z) w, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← g3]
    exact .trans (by simpa using (g3 (γ'.symm z)).symm) ((f.symm δ).2 _)
end ProPGrothendieck.CuspidalExtension
