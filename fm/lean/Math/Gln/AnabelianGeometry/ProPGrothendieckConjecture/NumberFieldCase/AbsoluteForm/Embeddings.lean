import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.EmbeddingFixedElements

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.W
open NumberField Polynomial
open scoped Pointwise
theorem em_ev {q : ℕ} [Fact q.Prime] (τ : ℕ) (h : q ∣ τ) : ∃ e : PowerSeries ℤ_[q] →+* ℤ_[q], ∀ f, e f = 0 ↔ PowerSeries.X - (τ : PowerSeries ℤ_[q]) ∣ f := by
  have d : (X - C (τ : ℤ_[q])).IsDistinguishedAt (IsLocalRing.maximalIdeal _) := ⟨⟨fun {n} hn => by
    rw [natDegree_X_sub_C, Nat.lt_one_iff] at hn
    rw [hn, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    simpa using Nat.cast_dvd_cast h⟩, monic_X_sub_C _⟩
  refine ⟨(RingHomClass.toRingHom (d.algEquivQuotient.symm.trans (quotientSpanXSubCAlgEquiv _))).comp (Ideal.Quotient.mk _), fun f => ?_⟩
  rw [RingHom.comp_apply, RingHom.coe_coe, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.coe_sub, coe_X, coe_C, map_natCast]

theorem em_L {k Ω E R L D : Type} [Field k] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field E] [IsAlgClosed E] [CommRing R] [IsDomain R] [WfDvdMonoid R] [Field L] [Algebra R L] [IsFractionRing R L]
    [Algebra L E] [Field D] [CharZero D] [Algebra ℚ[X] k] [IsFractionRing ℚ[X] k] [Algebra k Ω] [Algebra ℚ[X] Ω] [IsScalarTower ℚ[X] k Ω] [Algebra.IsAlgebraic k Ω] [Algebra k E]
    (x : R) (τ : ℕ) (hx : algebraMap L E (algebraMap R L x) = algebraMap k E (algebraMap ℚ[X] k X)) (e : R →+* D) (ke : ∀ f, e f = 0 ↔ x - τ ∣ f)
    (V : ValuationSubring Ω) (hQ : ∀ c, algebraMap ℚ Ω c ∈ V) (hu : V.valuation (algebraMap ℚ[X] Ω X - τ) < 1) (s : Ω →ₐ[k] Ω) (hs : ∀ x, V.valuation x < 1 → V.valuation (s x) < 1)
    (hc : ∀ g : ℚ[X], g ≠ 0 → (g.map (algebraMap ℚ D)).Splits → ∀ c, aeval c g = 0 → s c = c) (a : Ω) (ha : ∀ θ : Ω →ₐ[k] E, θ a ∈ (algebraMap L E).range) : s a = a := by
  have := RingHom.ker_isPrime e
  let O := Localization.AtPrime (RingHom.ker e)
  let φ := (algebraMap L E).comp (algebraMap R L)
  have φi : Function.Injective φ := (algebraMap L E).injective.comp (IsFractionRing.injective R L)
  have u1 : ∀ y : (RingHom.ker e).primeCompl, IsUnit (φ y) := fun y => Ne.isUnit fun z => y.2 (by rw [(map_eq_zero_iff _ φi).1 z]; exact zero_mem _)
  have u2 : ∀ y : (RingHom.ker e).primeCompl, IsUnit (e y) := fun y => Ne.isUnit y.2
  have u3 : ∀ y : nonZeroDivisors ℤ, IsUnit (Int.castRingHom O y) := fun y => by
    have := IsLocalization.map_units O (⟨(y.1 : R), by simp⟩ : (RingHom.ker e).primeCompl)
    simpa using this
  let j : O →+* E := IsLocalization.lift u1
  let ev : O →+* D := IsLocalization.lift u2
  let i : ℚ[X] →+* O := eval₂RingHom (IsLocalization.lift u3) (algebraMap R O x)
  have jr : ∀ r, j (algebraMap R O r) = φ r := IsLocalization.lift_eq u1
  have er : ∀ r, ev (algebraMap R O r) = e r := IsLocalization.lift_eq u2
  have ji : Function.Injective j := (IsLocalization.lift_injective_iff u1).2 fun a b => ⟨fun h => by rw [← jr, h, jr], fun h => by rw [φi h]⟩
  have iπ : i (X - C (τ : ℚ)) = algebraMap R O (x - τ) := by simp [i]
  have ex : e x = τ := by simpa [sub_eq_zero] using (ke _).2 dvd_rfl
  have ij : j.comp i = (algebraMap k E).comp (algebraMap ℚ[X] k) := ringHom_ext' (Subsingleton.elim _ _) (by simpa [i, jr, φ] using hx)
  have he : ev.comp i = (algebraMap ℚ D).comp (evalRingHom τ) := ringHom_ext' (Subsingleton.elim _ _) (by simp [i, er, ex])
  have k0 : algebraMap ℚ[X] k (X - C (τ : ℚ)) ≠ 0 := by simpa only [ne_eq, FaithfulSMul.algebraMap_eq_zero_iff] using X_sub_C_ne_zero _
  have pe : φ (x - τ) = algebraMap k E (algebraMap ℚ[X] k (X - C (τ : ℚ))) := by rw [← jr, ← iπ]; exact RingHom.congr_fun ij _
  have pw : ∀ y ∈ (algebraMap L E).range, ∀ᶠ n in Filter.atTop, φ (x - τ) ^ n * y ∈ j.range := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨c, b, b0, rfl⟩ := IsFractionRing.div_surjective (A := R) y
    obtain ⟨n, d, hd, rfl⟩ := WfDvdMonoid.max_power_factor' (nonZeroDivisors.ne_zero b0) (x := x - τ) fun h => (h.map e).ne_zero ((ke _).2 dvd_rfl)
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
    let d' : (RingHom.ker e).primeCompl := ⟨d, fun z => hd ((ke _).1 z)⟩
    refine ⟨IsLocalization.mk' O ((x - τ) ^ l * c) d', (IsLocalization.lift_mk'_spec u1 _ _ _).2 ?_⟩
    have n1 : φ d ≠ 0 := (u1 d').ne_zero
    have n2 : φ (x - τ) ≠ 0 := pe ▸ (_root_.map_ne_zero _).2 k0
    rw [map_div₀]
    change _ = φ d * (_ * (φ c / φ _))
    simp only [map_mul, map_pow]
    field_simp
    ring
  have fin : (Set.range fun θ : Ω →ₐ[k] E => θ a).Finite := by rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly]; exact rootSet_finite _ _
  obtain ⟨n, hn⟩ := ((Filter.eventually_all_finite fin).2 fun y ⟨θ, h⟩ => pw y (h ▸ ha θ)).exists
  have := em_V i j ji (RingHom.congr_fun ij) ev τ (RingHom.congr_fun he) (fun y hy => by
    obtain ⟨⟨c, d⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker e).primeCompl y
    have := (IsLocalization.lift_mk'_spec u2 c 0 d).1 hy
    rw [iπ]
    change _ ∣ IsLocalization.mk' O c d
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact (_root_.map_dvd _ ((ke c).1 (by simpa using this))).mul_right _) V hQ (by simpa using hu) s hs hc
    (algebraMap k Ω (algebraMap ℚ[X] k (X - C (τ : ℚ))) ^ n * a) fun θ => by
      rw [map_mul, map_pow, θ.commutes, ← pe]; exact hn _ ⟨θ, rfl⟩
  rw [map_mul, map_pow, s.commutes] at this
  exact mul_left_cancel₀ (pow_ne_zero _ ((_root_.map_ne_zero _).2 k0)) this

theorem exists_valuationSubring_centre_eq_prime {R E : Type} [CommRing R] [Field E] (φ : R →+* E) (φi : Function.Injective φ) (P : Ideal R) [P.IsPrime] : ∃ V : ValuationSubring E, ∀ f, φ f ∈ V ∧ (V.valuation (φ f) < 1 ↔ f ∈ P) := by
  have u1 : ∀ y : P.primeCompl, IsUnit (φ y) := fun y => Ne.isUnit fun z => y.2 (by rw [(map_eq_zero_iff _ φi).1 z]; exact zero_mem _)
  obtain ⟨V, h, l⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime P) u1)
  refine ⟨V, fun f => ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime P) u1]
  refine ⟨h _, ((V.valuation_lt_one_iff ⟨_, h _⟩).symm.trans ?_).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P f)⟩
  exact not_congr (isUnit_map_iff (RingHom.codRestrict _ V.toSubring h) _)

theorem em_lt {Ω : Type} [Field Ω] (V : ValuationSubring Ω) (x : Ω) : V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or

theorem em_z (de : CharacterOverDisc) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {L E F Ω : Type} [Field L] [Algebra (PowerSeries ℤ_[q]) L] [IsFractionRing (PowerSeries ℤ_[q]) L] [Field E] [Algebra L E] [IsAlgClosure L E]
    [Field F] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (pq : p ≠ q) (hζ : ∃ ζ : ℚ_[q], IsPrimitiveRoot ζ p) (θ : Ω →+* E) (hF : ∀ f, θ (algebraMap F Ω f) ∈ (algebraMap L E).range)
    (u : Ω) (hu : θ u = algebraMap L E (algebraMap (PowerSeries ℤ_[q]) L PowerSeries.X)) (z : (Ω ≃ₐ[F] Ω) →* Multiplicative ℤ_[p]) (zc : Continuous z)
    (hz : ∀ V : ValuationSubring Ω, (∀ c, algebraMap ℚ Ω c ∈ V) → V.valuation u < 1 → MulAction.stabilizer _ V ≤ z.ker) (a : Ω) (ha : a ∈ IntermediateField.fixedField z.ker) : θ a ∈ (algebraMap L E).range := by
  let _ := θ.toAlgebra
  let _ := (θ.comp (algebraMap F Ω)).toAlgebra
  have : IsScalarTower F Ω E := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero (PowerSeries ℤ_[q]) := charZero_of_injective_ringHom PowerSeries.C_injective
  have : CharZero F := (algebraMap F Ω).charZero
  have : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective (PowerSeries ℤ_[q]) L)
  let r : (E ≃ₐ[L] E) →* (E ≃ₐ[F] E) := ⟨⟨fun g => { g with commutes' := fun f => by obtain ⟨y, hy⟩ := hF f; change g (θ _) = θ _; rw [← hy, g.commutes] }, rfl⟩, fun _ _ => rfl⟩
  let ρ := (AlgEquiv.restrictNormalHom Ω).comp r
  have hρ : ∀ g x, θ (ρ g x) = g (θ x) := fun g x => (r g).restrictNormal_commutes Ω x
  have ρc : Continuous ρ := RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun t x => (RestrictedRamification.eventually_algEquiv_apply_eq₃ t (θ x)).mono fun s e => θ.injective (by rw [hρ, hρ, e])
  have := RingHom.ker_isPrime (PowerSeries.constantCoeff (R := ℤ_[q]))
  obtain ⟨V, hV⟩ := exists_valuationSubring_centre_eq_prime ((algebraMap L E).comp (algebraMap (PowerSeries ℤ_[q]) L)) ((algebraMap L E).injective.comp (IsFractionRing.injective _ L)) (RingHom.ker PowerSeries.constantCoeff)
  have st := hz (V.comap θ) (fun c => by
    have d := (em_lt V _).not.1 ((hV c.den).2.not.2 (by simp))
    push Not at d
    rw [ValuationSubring.mem_comap, eq_ratCast, Rat.cast_def, map_div₀, div_eq_mul_inv, map_intCast, map_natCast]
    exact mul_mem (intCast_mem _ _) (by simpa using d.2)) (by
    have := (em_lt V _).1 ((hV PowerSeries.X).2.2 (by simp))
    rw [em_lt, ValuationSubring.mem_comap, map_inv₀, ← _root_.map_eq_zero θ, hu]
    exact this)
  have z1 := de p q L E (z.comp ρ) V pq hζ (zc.comp ρc) hV fun g hg => st (by
    rw [MulAction.mem_stabilizer_iff] at hg ⊢
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← map_inv, AlgEquiv.smul_def, hρ, ← AlgEquiv.smul_def,
      ← ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hg])
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (θ a)).2 fun g => ?_
  rw [← hρ]
  exact congrArg θ (ha ⟨ρ g, DFunLike.congr_fun z1 g⟩)

theorem em_big {K : Type} [Field K] [NumberField K] (x : K) : ∀ᶠ q in Filter.atTop, ∀ (_ : Fact q.Prime) (κ : K →+* ℚ_[q]), κ x ∈ Set.range (algebraMap ℤ_[q] ℚ_[q]) := by
  obtain ⟨N, N0, hN⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  filter_upwards [Filter.eventually_gt_atTop N.natAbs] with q hq _ κ
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((hN.map κ.toIntAlgHom).tower_top (A := ℤ_[q]))
  obtain ⟨v, hv⟩ : IsUnit (N : ℤ_[q]) := PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h =>
    hq.not_ge (Nat.le_of_dvd (Int.natAbs_pos.2 N0) (Int.natCast_dvd.1 ((PadicInt.norm_int_lt_one_iff_dvd _).1 h)))))
  refine ⟨v⁻¹ * t, mul_left_cancel₀ (Int.cast_ne_zero.2 N0) ?_⟩
  rw [← map_intCast (algebraMap ℤ_[q] ℚ_[q]), ← map_mul, ← hv, v.mul_inv_cancel_left, hv, ht]
  simp

theorem em_y {K A D E : Type} [Field K] [CommRing A] [Field D] [Field E] (α : A →+* D) (αi : Function.Injective α) (κ : K →+* D) (φ : PowerSeries A →+* E) (φi : Function.Injective φ)
    (ι : D →+* E) (hι : ∀ c, ι (α c) = φ (PowerSeries.C c)) (P : K[X][X]) (Pm : P.Monic) (sep : (P.map (evalRingHom 0)).Separable) (spl : (P.map (evalRingHom 0)).Splits)
    (h1 : ∀ n m, κ ((P.coeff n).coeff m) ∈ Set.range α) (h2 : ∀ r ∈ (P.map (evalRingHom 0)).roots, κ r ∈ Set.range α ∧ κ (eval r (derivative (P.map (evalRingHom 0))))⁻¹ ∈ Set.range α)
    (y : E) (hy : P.eval₂ (eval₂RingHom (ι.comp κ) (φ PowerSeries.X)) y = 0) : y ∈ φ.range := by
  classical
  have l : P.map (mapRingHom κ) ∈ lifts (mapRingHom α) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun m => ?_)
    rw [coeff_map, coe_mapRingHom, coeff_map]; exact h1 n m
  obtain ⟨Q, e, -, Qm⟩ := lifts_and_natDegree_eq_and_monic l (Pm.map _)
  let T := Q.map coeToPowerSeries.ringHom
  have e1 : T.map φ = P.map (eval₂RingHom (ι.comp κ) (φ PowerSeries.X)) := by
    have := congrArg (Polynomial.map (eval₂RingHom ι (φ PowerSeries.X))) e
    rw [Polynomial.map_map, Polynomial.map_map] at this
    rw [Polynomial.map_map]
    convert this.symm.symm using 2 <;> ext <;> simp [hι]
  have e2 : T.map (α.comp PowerSeries.constantCoeff) = (P.map (evalRingHom 0)).map κ := by
    have := congrArg (Polynomial.map (evalRingHom 0)) e
    rw [Polynomial.map_map, Polynomial.map_map] at this
    rw [Polynomial.map_map, Polynomial.map_map]
    convert this.symm.symm using 2 <;> ext <;> simp
  have hen : ∀ r ∈ (P.map (evalRingHom 0)).roots, ∃ t, T.IsRoot t ∧ α (PowerSeries.constantCoeff t) = κ r := fun r hr => by
    obtain ⟨⟨c, hc⟩, d, hd⟩ := h2 r hr
    have ev : ∀ (G : (PowerSeries A)[X]) (G' : K[X]), G.map (α.comp PowerSeries.constantCoeff) = G'.map κ → α (PowerSeries.constantCoeff (eval (PowerSeries.C c) G)) = κ (eval r G') := fun G G' h => by
      rw [← eval₂_at_apply κ, ← eval_map, ← h, eval_map, ← RingHom.comp_apply, ← eval₂_at_apply, ← hc]; simp
    have r0 := (mem_roots'.1 hr).2
    obtain ⟨t, ht, tc⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) T (Qm.map _) (PowerSeries.C c)
      (Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 (αi (by rw [ev _ _ e2, r0, map_zero, map_zero])))) (IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.2 (IsUnit.of_mul_eq_one d (αi (by
        rw [map_mul, ev _ (derivative (P.map (evalRingHom 0))) (by rw [← derivative_map, e2, derivative_map]), hd, ← map_mul, mul_inv_cancel₀, map_one, map_one]
        exact sep.eval₂_derivative_ne_zero (RingHom.id _) r0)))))
    refine ⟨t, ht, ?_⟩
    have := PowerSeries.X_dvd_iff.1 (Ideal.mem_span_singleton.1 tc)
    rw [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at this
    rw [this, hc]
  choose! t t1 t2 using hen
  have Tm : (T.map φ).Monic := (Qm.map _).map _
  have nd : ((P.map (evalRingHom 0)).roots.map fun r => φ (t r)).Nodup := (nodup_roots sep).map_on fun a ha b hb h => κ.injective (by rw [← t2 a ha, φi h, t2 b hb])
  have le : ((P.map (evalRingHom 0)).roots.map fun r => φ (t r)) ≤ (T.map φ).roots := (Multiset.le_iff_subset nd).2 fun x hx => by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots Tm.ne_zero).2 (t1 r hr).map
  have eq := Multiset.eq_of_le_of_card_le le (by
    rw [Multiset.card_map, ← spl.natDegree_eq_card_roots, Pm.natDegree_map, ← Pm.natDegree_map (eval₂RingHom (ι.comp κ) (φ PowerSeries.X)), ← e1]
    exact card_roots' _)
  have : y ∈ (T.map φ).roots := (mem_roots Tm.ne_zero).2 (by rw [e1, IsRoot, eval_map, hy])
  rw [← eq] at this
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 this
  exact ⟨_, rfl⟩

theorem isAlgebraic_of_isIntegralElem {k B Ω : Type} [Field k] [CommRing B] [Field Ω] [Algebra k Ω] (ψ : B →+* Ω) (h : ∀ b, IsAlgebraic k (ψ b)) {a : Ω} (ha : ψ.IsIntegralElem a) : IsAlgebraic k a := by
  obtain ⟨f, fm, fa⟩ := ha
  have : IsIntegral (algebraicClosure k Ω) a := ⟨f.map (ψ.codRestrict (algebraicClosure k Ω) fun b => mem_algebraicClosure_iff.2 (h b)), fm.map _, by rw [eval₂_map]; exact fa⟩
  exact (isIntegral_trans a this).isAlgebraic

open IntermediateField in
theorem em_sub {Ω : Type} [Field Ω] [CharZero Ω] (K : IntermediateField ℚ Ω) (u y : Ω) (S : Subfield Ω) (hK : ∀ x ∈ K, x ∈ S) (hu : u ∈ S) (hy : y ∈ S) : ∀ x ∈ K ⊔ ℚ⟮u, y⟯, x ∈ S :=
  show K ⊔ ℚ⟮u, y⟯ ≤ S.toIntermediateField (fun c => SubfieldClass.ratCast_mem S c) from sup_le hK (adjoin_le_iff.2 (Set.insert_subset hu (Set.singleton_subset_iff.2 hy)))

theorem em_tr {q : ℕ} [Fact q.Prime] {E : Type} [Field E] [CharZero E] (φ : PowerSeries ℤ_[q] →+* E) (φi : Function.Injective φ) : ∃ ψ : ℚ[X] →+* E, Function.Injective ψ ∧ ψ X = φ PowerSeries.X := by
  have xt : Transcendental ℚ (φ PowerSeries.X) := fun h => by
    obtain ⟨f, f0, hf⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 h
    have e : (aeval (φ PowerSeries.X) : ℤ[X] →ₐ[ℤ] E).toRingHom = φ.comp (coeToPowerSeries.ringHom.comp (mapRingHom (Int.castRingHom ℤ_[q]))) := ringHom_ext' (Subsingleton.elim _ _) (by simp)
    have := (map_eq_zero_iff _ φi).1 ((RingHom.congr_fun e f).symm.trans hf)
    exact f0 ((Polynomial.map_eq_zero_iff Int.cast_injective).1 (coe_eq_zero_iff.1 this))
  exact ⟨(aeval (φ PowerSeries.X) : ℚ[X] →ₐ[ℚ] E), transcendental_iff_injective.1 xt, aeval_X _⟩

theorem em_of (de : CharacterOverDisc) : SplitModelLargePrimes := by
  intro p _ Ω _ _ _ F _ _ _ tr K u y P z fK ⟨ζ, ζK, hζ⟩ hF Pm Py sep spl zc hz
  classical
  have : NumberField K := {}
  have alg : ∀ (k : Type) [Field k] [Algebra k Ω], IsAlgebraic k u → ∀ x ∈ F, IsAlgebraic k x := fun k _ _ hu x hx => by
    have aK : ∀ c : K, IsAlgebraic k (c : Ω) := fun c => isAlgebraic_of_isIntegralElem (algebraMap ℚ Ω) (fun b => mem_algebraicClosure_iff.1 (SubfieldClass.ratCast_mem _ b)) ((Algebra.IsIntegral.isIntegral c).map K.val)
    refine mem_algebraicClosure_iff.1 (em_sub K u y (algebraicClosure k Ω).toSubfield (fun c hc => mem_algebraicClosure_iff.2 (aK ⟨c, hc⟩)) (mem_algebraicClosure_iff.2 hu)
      (mem_algebraicClosure_iff.2 (isAlgebraic_of_isIntegralElem _ (fun b => mem_algebraicClosure_iff.1 ?_) ⟨P, Pm, Py⟩)) x (hF ▸ hx))
    rw [coe_eval₂RingHom, eval₂_eq_sum_range]
    exact sum_mem fun n _ => mul_mem (mem_algebraicClosure_iff.2 (aK _)) (pow_mem (mem_algebraicClosure_iff.2 hu) _)
  have ut : Transcendental ℚ u := fun h => by
    have : Algebra.IsAlgebraic ℚ F := ⟨fun x => (isAlgebraic_algebraMap_iff (algebraMap F Ω).injective).1 (alg ℚ h x x.2)⟩
    exact zero_ne_one (trdeg_eq_zero.symm.trans tr)
  let k := FractionRing ℚ[X]
  let _ : Algebra ℚ[X] Ω := (aeval u).toRingHom.toAlgebra
  have uX : algebraMap ℚ[X] Ω X = u := aeval_X u
  let _ : Algebra k Ω := (IsFractionRing.lift (g := algebraMap ℚ[X] Ω) (transcendental_iff_injective.1 ut)).toAlgebra
  have : IsScalarTower ℚ[X] k Ω := .of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap _ x).symm
  have uk : algebraMap k Ω (algebraMap ℚ[X] k X) = u := by rw [← IsScalarTower.algebraMap_apply, uX]
  have : Algebra.IsAlgebraic k Ω := ⟨fun a => isAlgebraic_of_isIntegralElem (algebraMap F Ω) (fun b => alg k (uk ▸ isAlgebraic_algebraMap _) b b.2) (Algebra.IsIntegral.isIntegral a)⟩
  filter_upwards [Filter.eventually_gt_atTop p, (Filter.eventually_all_finset P.coeffs).2 fun c _ => (Filter.eventually_all_finset c.coeffs).2 fun x _ => em_big x,
    (Filter.eventually_all_finset (P.map (evalRingHom 0)).roots.toFinset).2 fun r _ => (em_big r).and (em_big (eval r (derivative (P.map (evalRingHom 0))))⁻¹)] with q pq b1 b2
  rintro ⟨hq, sq⟩ τ V w s qτ hQ hu hw qw su sV sw
  let L := FractionRing (PowerSeries ℤ_[q])
  let E := AlgebraicClosure L
  let φ := (algebraMap L E).comp (algebraMap (PowerSeries ℤ_[q]) L)
  have φi : Function.Injective φ := (algebraMap L E).injective.comp (IsFractionRing.injective _ L)
  let ι0 : ℚ_[q] →+* L := IsFractionRing.lift (g := (algebraMap _ L).comp PowerSeries.C) ((IsFractionRing.injective (PowerSeries ℤ_[q]) L).comp PowerSeries.C_injective)
  let ι := (algebraMap L E).comp ι0
  have hι : ∀ c, ι (algebraMap ℤ_[q] ℚ_[q] c) = φ (PowerSeries.C c) := fun c => congrArg (algebraMap L E) (IsFractionRing.lift_algebraMap _ c)
  have : CharZero E := charZero_of_injective_ringHom ι.injective
  obtain ⟨ψ, ψi, ψX⟩ := em_tr φ φi
  let _ : Algebra k E := (IsFractionRing.lift ψi).toAlgebra
  have hx : φ PowerSeries.X = algebraMap k E (algebraMap ℚ[X] k X) := ((IsFractionRing.lift_algebraMap ψi X).trans ψX).symm
  have bij : Function.Bijective (fun κ : K →+* ℚ_[q] => ι.comp κ) := (Nat.bijective_iff_injective_and_card _).2
    ⟨fun a b h => (RingHom.cancel_left ι.injective).1 h, by rw [sq, Nat.card_eq_fintype_card, Embeddings.card]⟩
  have main : ∀ a ∈ IntermediateField.fixedField z.ker, ∀ θ : Ω →ₐ[k] E, θ a ∈ (algebraMap L E).range := fun a ha θ => by
    obtain ⟨κ, hκ⟩ := bij.2 ((θ : Ω →+* E).comp (algebraMap K Ω))
    have θu : θ u = φ PowerSeries.X := by rw [← uk, θ.commutes, hx]
    refine em_z de pq.ne ⟨κ ⟨ζ, ζK⟩, (IsPrimitiveRoot.of_map_of_injective (f := algebraMap K Ω) hζ (algebraMap K Ω).injective).map_of_injective κ.injective⟩ (θ : Ω →+* E)
      (fun f : F => em_sub K u y ((algebraMap L E).fieldRange.comap (θ : Ω →+* E)) (fun c hc => ⟨_, RingHom.congr_fun hκ ⟨c, hc⟩⟩) ⟨_, θu.symm⟩ ?_ f.1 (hF.le f.2)) u θu z zc hz a ha
    obtain ⟨t, ht⟩ := em_y (algebraMap ℤ_[q] ℚ_[q]) (IsFractionRing.injective _ _) κ φ φi ι hι P Pm sep spl (fun n m => by
      by_cases c0 : (P.coeff n).coeff m = 0
      · exact ⟨0, by simp [c0]⟩
      · exact b1 _ (coeff_mem_coeffs fun h => c0 (by simp [h])) _ (coeff_mem_coeffs c0) hq κ)
      (fun r hr => ⟨(b2 r (Multiset.mem_toFinset.2 hr)).1 hq κ, (b2 r (Multiset.mem_toFinset.2 hr)).2 hq κ⟩) (θ y) (by
        have := congrArg (θ : Ω →+* E) Py
        rw [hom_eval₂, map_zero] at this
        refine Eq.trans (congrArg (eval₂ · (θ y) P) ?_) this
        refine ringHom_ext (fun c => ?_) (by simp [θu])
        simpa using RingHom.congr_fun hκ c)
    exact ⟨_, ht⟩
  obtain ⟨e, ke⟩ := em_ev τ qτ
  let s0 : Ω →ₐ[k] Ω := { (s : Ω →+* Ω) with
    commutes' := RingHom.congr_fun (f := (s : Ω →+* Ω).comp (algebraMap k Ω)) (g := algebraMap k Ω) (IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (ringHom_ext' (Subsingleton.elim _ _) (by simp [uk, su]))) }
  have fx : ∀ a ∈ IntermediateField.fixedField z.ker, s a = a := fun a ha => em_L (L := L) PowerSeries.X τ hx ((algebraMap ℤ_[q] ℚ_[q]).comp e)
    (fun f => (map_eq_zero_iff _ (IsFractionRing.injective ℤ_[q] ℚ_[q])).trans (ke f)) V hQ (uX ▸ hu) s0 (fun x h => by
      rw [em_lt] at h ⊢
      refine h.imp (fun h => by rw [h, map_zero]) fun h h' => h ?_
      rw [← map_inv₀, ← sV] at h'
      exact ValuationSubring.smul_mem_pointwise_smul_iff.1 h') (em_q q w hw qw s sw) a (main a ha)
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  refine ⟨{ s with commutes' := fun f => fx _ (IntermediateField.algebraMap_mem _ f) }, rfl, ?_⟩
  rw [← MonoidHom.mem_ker]
  refine (InfiniteGalois.fixingSubgroup_fixedField ⟨z.ker, isClosed_singleton.preimage zc⟩).le ?_
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fx
end ProPGrothendieck.NumberFieldCase₂.W
