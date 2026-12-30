import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part09
namespace ComplementsTheory
section
namespace IdelicClassFields
namespace S
variable (h1 : T.FirstNormIndexInequality) (hF : T.HeckeFunctionalEquation₂)
theorem ng : T.NormGroupProperties := normGroup_properties (locUnr herbrand_holds)
include hF
theorem i2 : T.SecondNormIndexInequality := secondNormIndexInequality_holds hF sumL ng openSub locNm
include h1
theorem rc : T.Recip := recip wa openSub idelicNormExistence_holds ng locNm h1 (i2 hF)
theorem cheb' : WeilGroupLocal.Cheb := cheb (rc h1 hF) hF sumL
theorem ge : WeilGroupLocal.GlobEx := globEx (rc h1 hF) wa openSub idelicNormExistence_holds ng locGal (locPow herbrand_holds) (sUnit herbrand_holds)
theorem hy : Hy :=
  { rc := rc h1 hF, wa := wa, os := openSub, ni := idelicNormExistence_holds, ng := ng, ge := ge h1 hF
    lg := locGlob (rc h1 hF) wa openSub idelicNormExistence_holds ng locGal (locPow herbrand_holds) (sUnit herbrand_holds) locNm (locAb herbrand_holds)
    rg := realGlob (rc h1 hF) wa openSub idelicNormExistence_holds ng locGal (locPow herbrand_holds) (sUnit herbrand_holds)
    ch := WeilGroupLocal.chevalley (WeilGroupLocal.chebotarev (cheb' h1 hF)) }
theorem classFieldTheory_holds : WeilGroupLocal.ClassFieldTheoryStatements := WeilGroupLocal.classFieldTheory_of_rec_of_existence (locRec (hy h1 hF)) (locEx (hy h1 hF)) (globRec (hy h1 hF)) (ge h1 hF)
end S
end IdelicClassFields
end
section
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain WeilGroupLocal WeilGroupLocal.F WithZero
noncomputable section
namespace IdelicClassFields
namespace I
open LinearMap
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K) in
def bl (w : Pl L) : Pl K := w.under (𝓞 K)
lemma mem_Tv' {v : Pl K} {w : Pl L} : w ∈ PlacesAboveAlong (algebraMap K L) v ↔ bl K w = v :=
  mem_placesAboveAlong_iff.trans ⟨fun h => HeightOneSpectrum.ext h, fun h => congrArg HeightOneSpectrum.asIdeal h⟩
lemma placeBelow_surjective₃ : Function.Surjective (bl K : Pl L → Pl K) := fun v => by
  have := v.isMaximal
  obtain ⟨Q, h1, h2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext h2.over.symm⟩
abbrev up (a : Kˣ) : Lˣ := Units.map (algebraMap K L).toMonoidHom a
lemma ord_algebraMap_eq_zero_iff_placeBelow (w : Pl L) (a : Kˣ) : og w (up a) = 0 ↔ og (bl K w) a = 0 := by
  obtain ⟨e, e0, he⟩ := Ov.val (mem_placesAboveAlong_iff.1 (mem_Tv'.2 (rfl : bl K w = _)))
  have : og w (up a) = e * og (bl K w) a := globalOrd_eq_iff.2 ((he a).trans (by rw [valuation_eq_exp_neg_globalOrd, ← WithZero.exp_nsmul]; simp))
  simp [this, e0]
variable (K L) in
lemma unr_ae : ∃ S : Set (Pl K), S.Finite ∧ ∀ w : Pl L, bl K w ∉ S → ∀ a : Kˣ, og w (up a) = og (bl K w) a := by
  let _ : Algebra (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
  have : Algebra.IsSeparable (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) := inferInstance
  refine ⟨_, (Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L))).image (bl K), fun w hw a => ?_⟩
  have := w.isPrime
  have : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := not_dvd_differentIdeal_iff.1 fun h => hw ⟨w, h, rfl⟩
  have : w.asIdeal.LiesOver (bl K w).asIdeal := ⟨rfl⟩
  have h := HeightOneSpectrum.valuation_liesOver L (bl K w) w (a : K)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (bl K w).ne_bot, Ideal.ramificationIdx_eq_one, pow_one] at h
  exact globalOrd_eq_iff.2 (h.symm.trans (valuation_eq_exp_neg_globalOrd _ _))
abbrev ra (g : L ≃ₐ[K] L) : RingAut L := MulSemiringAction.toRingAut (L ≃ₐ[K] L) L g
lemma placeBelow_galois_smul (g : L ≃ₐ[K] L) (w : Pl L) : bl K (pF (ra g) w) = bl K w :=
  HeightOneSpectrum.ext (Ideal.ext fun x => by
    change RingOfIntegers.mapRingHom (ra g).toRingHom (algebraMap _ _ x) ∈ w.asIdeal ↔ algebraMap _ _ x ∈ w.asIdeal
    rw [show RingOfIntegers.mapRingHom (ra g).toRingHom (algebraMap _ _ x) = algebraMap _ _ x from
      RingOfIntegers.ext (g.commutes x)])
variable [IsGalois K L] {g : L ≃ₐ[K] L} (hg : ∀ x, x ∈ Subgroup.zpowers g)
include hg
lemma pw (τ : L ≃ₐ[K] L) : ∃ k : ℕ, ra g ^ k = ra τ := by
  obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hg τ)
  exact ⟨k, (map_pow _ _ _).symm⟩
lemma placeBelow_eq_iff_exists_pow_smul (w w' : Pl L) : bl K w = bl K w' ↔ ∃ k : ℕ, (pF (ra g) ^ k) w = w' := by
  have e : ∀ k : ℕ, (pF (ra g) ^ k) w = pF (ra g ^ k) w := fun k => place_ext_valuation fun a => (finitePlacePerm_pow_valuation _ _ _ _).trans
    (val_cmp _ _ _).symm
  constructor
  · intro h
    have := w.isPrime; have := w'.isPrime
    have : w.asIdeal.LiesOver (bl K w).asIdeal := ⟨rfl⟩
    have : w'.asIdeal.LiesOver (bl K w).asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal h⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (bl K w).asIdeal w'.asIdeal w.asIdeal (L ≃ₐ[K] L)
    obtain ⟨k, hk⟩ := pw hg τ
    refine ⟨k, (e k).trans (HeightOneSpectrum.ext (Ideal.ext fun x => ?_))⟩
    rw [hk]
    change τ • x ∈ w.asIdeal ↔ _
    rw [← hτ, Ideal.smul_mem_pointwise_smul_iff]
  · rintro ⟨k, rfl⟩
    rw [e, ← map_pow, placeBelow_galois_smul]
lemma infinitePlace_comap_eq_iff_exists_pow_smul (w w' : InfinitePlace L) :
    w.comap (algebraMap K L) = w'.comap (algebraMap K L) ↔ ∃ k : ℕ, (pI (ra g) ^ k) w = w' := by
  constructor
  · intro h
    obtain ⟨τ, rfl⟩ := InfinitePlace.exists_smul_eq_of_comap_eq h
    obtain ⟨k, hk⟩ := pw hg τ⁻¹
    exact ⟨k, InfinitePlace.ext _ _ fun x => by rw [infinitePlacePerm_pow_apply, hk]; rfl⟩
  · rintro ⟨k, rfl⟩
    refine InfinitePlace.ext _ _ fun x => ?_
    rw [InfinitePlace.comap_apply, InfinitePlace.comap_apply, infinitePlacePerm_pow_apply, ← map_pow]
    exact congrArg w ((g ^ k).commutes x).symm
lemma generator_pow_finrank_eq_one : ra g ^ Module.finrank K L = 1 := by
  rw [← map_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one', map_one]
lemma algebraMap_norm_eq_prod_generator_pow₂ (x : L) : algebraMap K L (Algebra.norm K x) = ∏ i ∈ Finset.range (Module.finrank K L), (ra g ^ i) x := by
  rw [Algebra.norm_eq_prod_automorphisms, ← IsCyclic.image_range_card hg, IsGalois.card_aut_eq_finrank,
    Finset.prod_image]
  · exact Finset.prod_congr rfl fun i _ => by rw [← map_pow]; rfl
  · rw [← IsGalois.card_aut_eq_finrank, ← orderOf_eq_card_of_forall_mem_zpowers hg, Finset.coe_range]
    exact pow_injOn_Iio_orderOf
omit hg
variable (L) in
def eI (v : InfinitePlace K) : ℕ := if v.IsUnramifiedIn L then 1 else 2
lemma infinite_localDegree_mul_card_eq_finrank (v : InfinitePlace K) :
    eI L v * (Finset.univ.filter fun w : InfinitePlace L => w.comap (algebraMap K L) = v).card = Module.finrank K L := by
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group _ w, mul_comm,
    ← Nat.card_eq_fintype_card (α := MulAction.stabilizer _ w), InfinitePlace.card_stabilizer, eI,
    InfinitePlace.isUnramifiedIn_comap, ← Set.toFinset_card]
  congr 2
  · ext w'; simp [InfinitePlace.mem_orbit_iff, eq_comm]
variable (L) in
def SUnitNorms (S : Set (Pl K)) : Subgroup Kˣ := ((bl K ⁻¹' S : Set (Pl L)).unit L).map (Units.map (Algebra.norm K : L →* K))
include hg in
theorem glob (H : T.HerbrandMultiplicativity) (S : Finset (Pl K)) (big : Big (S : Set (Pl K)))
    (hu : ∀ w : Pl L, bl K w ∉ S → ∀ a : Kˣ, og w (up a) = og (bl K w) a) (e : Pl K → ℕ)
    (he : ∀ v ∈ S, e v * (PlacesAboveAlong (algebraMap K L) v).card = Module.finrank K L) :
    (SUnitNorms L S).relIndex ((S : Set (Pl K)).unit K) * Module.finrank K L = (∏ v : InfinitePlace K, eI L v) * ∏ v ∈ S, e v := by
  have hn : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
  let T : Set (Pl L) := bl K ⁻¹' S
  have hT : ∀ w, pF (ra g) w ∈ T ↔ w ∈ T := fun w => by simp only [T, Set.mem_preimage, placeBelow_galois_smul]
  have : Finite T := (S.biUnion (PlacesAboveAlong (algebraMap K L))).finite_toSet.subset fun w hw =>
    Finset.mem_biUnion.2 ⟨_, hw, mem_Tv'.2 rfl⟩
  have := Fintype.ofFinite T
  have a := herbrandQuotient_permutationModule _ (infinitePlacePerm_pow_eq_one (generator_pow_finrank_eq_one hg)) _ InfinitePlace.comap_surjective (eI L) (infinitePlace_comap_eq_iff_exists_pow_smul hg) infinite_localDegree_mul_card_eq_finrank hn
  have b := herbrandQuotient_permutationModule ((pF (ra g)).subtypePerm hT) (by
      rw [Equiv.Perm.subtypePerm_pow]; exact Equiv.ext fun x => Subtype.ext (congrArg (· x.1) (finitePlacePerm_pow_eq_one (generator_pow_finrank_eq_one hg))))
    (fun w => (⟨bl K w.1, w.2⟩ : S)) (fun v => by
      obtain ⟨w, hw⟩ := placeBelow_surjective₃ (L := L) v.1
      exact ⟨⟨w, show bl K w ∈ S from hw ▸ v.2⟩, Subtype.ext hw⟩) (fun v => e v)
    (fun w w' => by simp only [Subtype.ext_iff, placeBelow_eq_iff_exists_pow_smul hg, Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply])
    (fun v => by
      rw [← he v v.2]
      congr 1
      refine Finset.card_bij (fun w _ => w.1) (fun w hw => mem_Tv'.2 (congrArg Subtype.val (Finset.mem_filter.1 hw).2))
        (fun _ _ _ _ => Subtype.ext) fun w hw => ⟨⟨w, show bl K w ∈ S from mem_Tv'.1 hw ▸ v.2⟩, ?_, rfl⟩
      simpa [Subtype.ext_iff] using mem_Tv'.1 hw) hn
  have := herbrandQuotient_sUnits H (ra g) (generator_pow_finrank_eq_one hg) hn hT
    (a ▸ Finset.prod_ne_zero_iff.2 fun v _ => Nat.cast_ne_zero.2 fun z => hn (by rw [← infinite_localDegree_mul_card_eq_finrank v, z, zero_mul]))
    (b ▸ Finset.prod_ne_zero_iff.2 fun v _ => Nat.cast_ne_zero.2 fun z => hn (by rw [← he v v.2, z, zero_mul]))
  have hN : ∀ x, vv (CyclicNormEndomorphism (sU (ra g) hT) (Module.finrank K L) x) = algebraMap K L (Algebra.norm K (vv x)) :=
    fun x => by rw [sUnitValue_cyclicNormEndomorphism, algebraMap_norm_eq_prod_generator_pow₂ hg]
  have H0 : h0 (sU (ra g) hT) (Module.finrank K L) = (SUnitNorms L S).relIndex ((S : Set (Pl K)).unit K) := by
    refine idx _ _ _ _ (Units.map (algebraMap K L).toMonoidHom) (Units.map_injective (algebraMap K L).injective)
      (fun u => ⟨?_, ?_⟩) fun u => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨Additive.ofMul ⟨x, hx⟩, rfl⟩, hN _⟩
    · rintro ⟨_, ⟨x, rfl⟩, e⟩; exact ⟨_, ⟨_, x.toMul.2, rfl⟩, Units.ext (by rw [← e, hN]; rfl)⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Additive.ofMul ⟨up x, mem_unit.2 fun w hw => (ord_algebraMap_eq_zero_iff_placeBelow w x).2 (mem_unit.1 hx _ hw)⟩, sUnitValue_injective ?_, rfl⟩
      rw [sUnitValue_action_sub_one]
      exact (congrArg (· / _) (g.commutes x)).trans (div_self (up x : Lˣ).ne_zero)
    · rintro ⟨x, hx, e⟩
      have h1 := sUnitValue_action_sub_one (ra g) hT x
      rw [show (sU (ra g) hT - 1) x = 0 from hx, e, eq_div_iff u.ne_zero] at h1
      have h2 : g u = u := h1.symm.trans (one_mul _)
      obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (u : L)).2 fun f =>
        (Subgroup.zpowers_le (H := MulAction.stabilizer _ (u : L))).2 h2 (hg f)
      have a0 : a ≠ 0 := by rintro rfl; exact u.ne_zero (by simpa using ha.symm)
      have h3 : up (Units.mk0 a a0) = x.toMul.1 := Units.ext (ha.trans e.symm)
      refine ⟨Units.mk0 a a0, mem_unit.2 fun v hv => ?_, Units.ext ha⟩
      obtain ⟨w, rfl⟩ := placeBelow_surjective₃ (L := L) v
      rw [← ord_algebraMap_eq_zero_iff_placeBelow, h3]
      exact mem_unit.1 x.toMul.2 w hv
  have H1 : h1 (sU (ra g) hT) (Module.finrank K L) = 1 := by
    refine AddSubgroup.relIndex_eq_one.2 fun x hx => ?_
    have : IsCyclic (L ≃ₐ[K] L) := ⟨g, hg⟩
    have h1 := hN x
    rw [show CyclicNormEndomorphism _ _ x = 0 from hx] at h1
    obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg (x := vv x)
      ((algebraMap K L).injective (h1.symm.trans (map_one _).symm))
    have h2 : y = x.toMul.1 * Units.map (ra g).toMonoidHom y :=
      Units.ext ((div_eq_iff (Units.map (ra g).toMonoidHom y).ne_zero).1 hy)
    have h3 : ∀ w ∉ T, og (pF (ra g) w) y = og w y := fun w hw => by
      have := congrArg (og w) h2
      rw [globalOrd_mul, mem_unit.1 x.toMul.2 w hw, zero_add, ← globalOrd_finitePlacePerm] at this
      exact this.symm
    have h4 : ∀ w ∉ T, ∀ w', bl K w = bl K w' → og w' y = og w y := fun w hw w' e => by
      obtain ⟨k, rfl⟩ := (placeBelow_eq_iff_exists_pow_smul hg _ _).1 e
      clear e
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, h3, ih]
        exact show bl K _ ∉ S from (placeBelow_eq_iff_exists_pow_smul hg _ _).2 ⟨k, rfl⟩ ▸ hw
    choose r hr using placeBelow_surjective₃ (K := K) (L := L)
    obtain ⟨c, hc⟩ := big.div (fun v => og (r v) y)
      ((Function.LeftInverse.injective hr).tendsto_cofinite.eventually (eventually_globalOrd_eq_zero y))
    refine ⟨Additive.ofMul ⟨up c * y⁻¹, mem_unit.2 fun w hw => ?_⟩, sUnitValue_injective ?_⟩
    · rw [globalOrd_mul, hu w hw, hc _ hw, ← zpow_neg_one, globalOrd_zpow, h4 w hw _ (hr _).symm]; ring
    · rw [sUnitValue_action_sub_one, ← hy]
      change g (algebraMap K L c * (y⁻¹ : Lˣ)) / (algebraMap K L c * (y⁻¹ : Lˣ)) = _
      have := (up c : Lˣ).ne_zero
      have : algebraMap K L c ≠ 0 := this
      have := y.ne_zero
      simp only [map_mul, AlgEquiv.commutes, Units.val_inv_eq_inv_val, map_inv₀]
      field_simp
  rw [a, b, hq, H0, H1, Finset.prod_coe_sort S fun v => (e v : ℚ)] at this
  rw [Nat.cast_one, div_one] at this
  exact_mod_cast this
end I
end IdelicClassFields
end
end
section
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain WeilGroupLocal WeilGroupLocal.F TB9 TC9
noncomputable section
namespace IdelicClassFields
namespace I
variable {k L : Fld}
abbrev alg (h : k ≤ L) : Algebra k L := (IntermediateField.inclusion h).toRingHom.toAlgebra
lemma ab_over (h : AbG k L) : GalOver k L := ⟨h.1, fun g hg n hn => by
  simpa using mul_mem (h.2.2 g hg n (Gal_anti h.1 hn)) hn⟩
lemma map_mem (h : GalOver k L) (g : Gal k) (x : L) : (g : G) x ∈ L := mem_of_fixed fun n hn => by
  have := mem_Gal.1 (h.2 _ (inv_mem g.2) n hn) x x.2
  simpa [AlgEquiv.symm_apply_eq] using this
variable [NumberField k] [NumberField L]
lemma gal_res (h : GalOver k L) : letI := alg h.1; IsGalois k L ∧ ∃ r : Gal k →* (L ≃ₐ[k] L),
    Function.Surjective r ∧ (∀ g x, (r g x : Qb) = (g : G) x) ∧ ∀ g, r g = 1 ↔ (g : G) ∈ Gal L := by
  let _ := alg h.1
  let f : Gal k → L →ₐ[k] L := fun g =>
    { toRingHom := ((g : G).toRingEquiv.toRingHom.comp (algebraMap L Qb)).codRestrict L (map_mem h g)
      commutes' := fun a => Subtype.ext (mem_Gal.1 g.2 _ a.2) }
  have : FiniteDimensional k L := Module.Finite.of_restrictScalars_finite ℚ k L
  let r : Gal k →* (L ≃ₐ[k] L) := MonoidHom.mk' (fun g => AlgEquiv.ofBijective (f g) (f g).bijective)
    fun _ _ => AlgEquiv.ext fun _ => rfl
  have rk : ∀ g, r g = 1 ↔ (g : G) ∈ Gal L := fun g => ⟨fun e => mem_Gal.2 fun x hx =>
    congrArg Subtype.val (AlgEquiv.congr_fun e ⟨x, hx⟩), fun e => AlgEquiv.ext fun x => Subtype.ext (mem_Gal.1 e x x.2)⟩
  have h1 : Nat.card r.range = Module.finrank k L := by
    rw [← Subgroup.index_ker, ← index_Gal h.1, show r.ker = (Gal L).subgroupOf (Gal k) from Subgroup.ext rk]; rfl
  have h2 := r.range.card_le_card_group
  have h3 : Nat.card (L ≃ₐ[k] L) ≤ Module.finrank k L := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  exact ⟨IsGalois.of_card_aut_eq_finrank _ _ (by omega), r,
    MonoidHom.range_eq_top.1 (Subgroup.eq_top_of_card_eq _ (by omega)), fun _ _ => rfl, rk⟩
lemma gal_gen (h : GalOver k L) (c : IsCyclicQuotient (Gal k) (Gal L)) :
    letI := alg h.1; ∃ g : L ≃ₐ[k] L, ∀ x, x ∈ Subgroup.zpowers g := by
  let _ := alg h.1
  obtain ⟨-, r, rs, -, rk⟩ := gal_res h
  obtain ⟨σ, hσ, c⟩ := c
  refine ⟨r ⟨σ, hσ⟩, fun x => ?_⟩
  obtain ⟨g, rfl⟩ := rs x
  obtain ⟨n, hn⟩ := c g g.2
  have := (rk (((⟨σ, hσ⟩ : Gal k) ^ n)⁻¹ * g)).2 (by simpa using hn)
  rw [map_mul, map_inv, map_zpow, inv_mul_eq_one] at this
  exact ⟨n, this⟩
omit [NumberField k] [NumberField L] in
lemma loc_ab {x y : Pt} (l : x.FieldWithPlaceLe y) (h : AbG x.k y.k) : x.IsAbelianLocalExtension y := ⟨l, fun a ha b hb => by
  rw [ab_D l]
  exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), h.2.2 a ha.2 b hb.2⟩⟩
omit [NumberField k] [NumberField L] in
lemma loc_cyc {x y : Pt} (l : x.FieldWithPlaceLe y) (h : GalOver x.k y.k) (c : IsCyclicQuotient (Gal x.k) (Gal y.k)) : IsCyclicQuotient x.D y.D := by
  let _ := alg h.1
  obtain ⟨-, r, -, -, rk⟩ := gal_res h
  have : IsCyclic (y.k ≃ₐ[x.k] y.k) := ⟨gal_gen h c⟩
  let χ := r.comp (Subgroup.inclusion (loc_le : x.D ≤ _))
  obtain ⟨⟨_, σ, rfl⟩, hσ⟩ := IsCyclic.exists_generator (α := χ.range)
  refine ⟨σ, σ.2, fun g hg => ?_⟩
  obtain ⟨n, hn⟩ := hσ ⟨_, ⟨g, hg⟩, rfl⟩
  refine ⟨n, ?_⟩
  rw [ab_D l]
  refine Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (zpow_mem σ.2 n)) hg, ?_⟩
  have : χ ((σ ^ n)⁻¹ * ⟨g, hg⟩) = 1 := by
    rw [map_mul, map_inv, map_zpow, inv_mul_eq_one]
    exact congrArg Subtype.val hn
  have := (rk _).1 this
  rwa [Subgroup.coe_inclusion, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] at this
variable (L) in
def yV (v : Pl k) : Pt := ptP L inferInstance (ptV k v).P (ptV k v).max
variable (L) in
def LocalNormSubgroup (v : Pl k) : Subgroup (AdicCompletionAt v)ˣ := NmS (ptV k v) (yV L v)
omit [NumberField L] in
lemma norm_image_eq_localNormSubgroup (h : GalOver k L) [NumberField L] (v : Pl k) {P hP ho} {y : Pt}
    (l : Pt.FieldWithPlaceLe ⟨k, inferInstance, v, P, hP, ho⟩ y) (e : y.k = L) :
    Pt.LocalNormSet ⟨k, inferInstance, v, P, hP, ho⟩ y = (LocalNormSubgroup L v : Set (AdicCompletionAt v)ˣ) := by
  have l0 : (ptV k v).FieldWithPlaceLe (yV L v) := ⟨h.1, rfl⟩
  have := (ptV k v).max
  obtain ⟨s, hs, rfl⟩ := trans_primes k (ptV k v).P P ((ptV k v).ov.trans ho.symm)
  obtain ⟨y1, l1, h1, h2⟩ := pull_pt (x := ptV k v) hs l
  have : y1.D = (yV L v).D := Subgroup.ext fun g => by
    have := h1 (s * g * s⁻¹)
    rw [show s⁻¹ * (s * g * s⁻¹) * s = g by group, ab_D l, e] at this
    rw [← this, ab_D l0, Subgroup.mem_inf, Subgroup.mem_inf]
    exact and_congr ((mem_D_smul (x := ptV k v) (hP' := hP) (ho' := ho) hs).trans
      (by rw [show s⁻¹ * (s * g * s⁻¹) * s = g by group])) ⟨fun a => show g ∈ Gal L by simpa [mul_assoc] using h.2 _ (inv_mem hs) _ a, h.2 _ hs _⟩
  exact h2.symm.trans ((Loc.localNormGroup_mono l0 l1 this.le).antisymm (Loc.localNormGroup_mono l1 l0 this.ge) |>.trans
    (Loc.coe_localNormSubgroup l0).symm)
lemma localNorm_card (h : AbG k L) (c : IsCyclicQuotient (Gal k) (Gal L)) (v : Pl k) : letI := alg h.1;
    (LocalNormSubgroup L v).index * (PlacesAboveAlong (algebraMap k L) v).card = Module.finrank k L := by
  let _ := alg h.1
  rw [← finrank_sum (c := algebraMap k L) v, mul_comm, ← smul_eq_mul, ← Fintype.card_coe, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w _ => ?_
  have ho : (ptV L w.1).P.under (𝓞 k) = v.asIdeal := by
    rw [← mem_placesAboveAlong_iff.1 w.2, show w.1.asIdeal = _ from (ptV L w.1).ov.symm]; ext; rfl
  let x : Pt := ⟨k, inferInstance, v, _, (ptV L w.1).max, ho⟩
  have l : x.FieldWithPlaceLe (ptV L w.1) := ⟨h.1, rfl⟩
  rw [show LocalNormSubgroup L v = NmS x (ptV L w.1) from SetLike.ext' ((norm_image_eq_localNormSubgroup (ab_over h) v l rfl).symm.trans
    (Loc.coe_localNormSubgroup l).symm)]
  exact (locCyc IdelicClassFields.herbrand_holds _ _ (loc_ab l h) (loc_cyc l (ab_over h) c)).trans
    (locDeg l ((isExt_iff (x := x) (y := ptV L w.1) h.1).2 (isCompletionExtension_placesAboveAlong w))).symm
lemma unr_iff (h : GalOver k L) {v : InfinitePlace k} (hv : v.IsReal) : letI := alg h.1;
    v.IsUnramifiedIn L ↔ ∀ c, IsConjAt k v c → c ∈ Gal L := by
  let _ := alg h.1
  obtain ⟨-, r, -, re, rk⟩ := gal_res h
  constructor
  · rintro u c ⟨φ, rfl, hc⟩
    have ck : c ∈ Gal k := mem_Gal.2 fun x hx => φ.injective ((hc x).trans
      (RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1 hv) ⟨x, hx⟩))
    have : ComplexEmbedding.IsConj (φ.comp (algebraMap L Qb)) (r ⟨c, ck⟩) := RingHom.ext fun x =>
      (hc x).symm.trans (congrArg φ (re ⟨c, ck⟩ x).symm)
    exact (rk _).1 (this.isUnramified_mk_iff.1 (u _ rfl))
  · rintro u w rfl
    let φ := ComplexEmbedding.lift Qb w.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    have e : ∀ x : L, φ x = w.embedding x := ComplexEmbedding.lift_algebraMap_apply Qb w.embedding
    have := u c ⟨φ, by
      refine Eq.trans ?_ (congrArg (·.comap (algebraMap k L)) w.mk_embedding); rw [InfinitePlace.comap_mk]; congr 1; ext x; exact e (algebraMap k L x), hc⟩
    refine InfinitePlace.IsReal.isUnramified _ (InfinitePlace.isReal_iff.2 (RingHom.ext fun x => ?_))
    rw [← e, ComplexEmbedding.conjugate_coe_eq, ← e, ← hc, mem_Gal.1 this x x.2]
def RealNormSubgroup (h : k ≤ L) (v : {w : InfinitePlace k // w.IsReal}) : Subgroup ℝˣ :=
  letI := alg h; if v.1.IsUnramifiedIn L then ⊤ else Units.posSubgroup ℝ
lemma localTerm_prod (h : k ≤ L) : letI := alg h; ∏ v, (RealNormSubgroup h v).index = ∏ v : InfinitePlace k, eI L v := by
  let _ := alg h
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ InfinitePlace.IsReal, Finset.prod_eq_one (s := Finset.filter (¬ InfinitePlace.IsReal ·) _),
    mul_one, Finset.prod_subtype (p := InfinitePlace.IsReal) (F := inferInstance) _ (by simp)]
  · refine Finset.prod_congr rfl fun v _ => ?_
    unfold RealNormSubgroup eI
    split_ifs
    · exact Subgroup.index_top
    · exact Units.index_posSubgroup ℝ
  · intro v hv
    refine if_pos fun w e => InfinitePlace.isUnramified_iff.2 (.inr ?_)
    rw [e]; exact InfinitePlace.not_isReal_iff_isComplex.1 (Finset.mem_filter.1 hv).2
lemma mem_ideleNormSubgroup_iff_local (h : GalOver k L) (a : IdeleGroup₂ k) :
    a ∈ NmI k L ↔ (∀ v, evI v a ∈ LocalNormSubgroup L v) ∧ ∀ v, a.1.1 v ∈ RealNormSubgroup h.1 v := by
  refine and_congr (forall_congr' fun v => ⟨fun H => ?_, fun H P hP ho y l e => ?_⟩) (forall_congr' fun v => ?_)
  · exact (Set.ext_iff.1 (norm_image_eq_localNormSubgroup h v (hP := (ptV k v).max) (ho := (ptV k v).ov) (y := yV L v) ⟨h.1, rfl⟩ rfl) _).1
      (H _ (ptV k v).max (ptV k v).ov (yV L v) ⟨h.1, rfl⟩ rfl)
  · exact (Set.ext_iff.1 (norm_image_eq_localNormSubgroup h v l e) _).2 H
  · unfold RealNormSubgroup
    split_ifs with u
    · exact iff_of_true (fun c a b => (b ((unr_iff h v.2).1 u c a)).elim) trivial
    · rw [unr_iff h v.2] at u
      push Not at u
      obtain ⟨c, a, b⟩ := u
      exact ⟨fun H => H c a b, fun H _ _ _ => H⟩
lemma unit_ae (h : GalOver k L) : ∃ S : Set (Pl k), S.Finite ∧ ∀ v ∉ S, LocalUnitGroup v ≤ LocalNormSubgroup L v := by
  obtain ⟨n, n0, hn⟩ := ram_finite L
  refine ⟨_, Ideal.finite_factors (I := Ideal.span {(n : 𝓞 k)}) (by simpa using n0), fun v hv u hu => ?_⟩
  have l0 : (ptV k v).FieldWithPlaceLe (yV L v) := ⟨h.1, rfl⟩
  refine Subgroup.subset_closure (locUnr IdelicClassFields.herbrand_holds _ _ l0 (fun g hg => ?_) u hu)
  rw [ab_D l0]
  refine ⟨⟨Ine_le_Dec _ hg.1, hg.2⟩, hn _ (fun e => hv ?_) hg.1⟩
  rw [Set.mem_setOf_eq, Ideal.dvd_span_singleton, show v.asIdeal = _ from (ptV k v).ov.symm]
  exact Ideal.mem_comap.2 ((map_natCast (algebraMap (𝓞 k) AlgebraicIntegers₂) n).symm ▸ e)
end I
end IdelicClassFields
end
end
section
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain WeilGroupLocal WeilGroupLocal.F TB9 TC9
noncomputable section
namespace IdelicClassFields
namespace I
lemma mem_of {A : Type} [CommGroup A] {U : Subgroup A} {x y : A} (h : x * y⁻¹ ∈ U) (h' : x ∈ U) : y ∈ U := by
  simpa using mul_mem (inv_mem h) h'
lemma mem_of' {A : Type} [CommGroup A] {U : Subgroup A} {x y z t : A} (h : x⁻¹ * y ∈ U) (h' : z ∈ U)
    (h'' : x * t⁻¹ ∈ U) : y * z * t⁻¹ ∈ U := by
  have := mul_mem (mul_mem h h') h''
  rwa [mul_assoc x⁻¹, mul_mul_mul_comm, inv_mul_cancel, one_mul] at this
lemma abs_idx {A B : Type} [CommGroup A] [CommGroup B] (p : B →* A) (N U : Subgroup A) (V W : Subgroup B)
    (hV : ∀ a, a ∈ V ↔ p a ∈ U) (hU : ∀ a, ∃ u, (p u)⁻¹ * a ∈ U) (hN : ∀ b ∈ N, ∃ β, p β ∈ N ∧ b * (p β)⁻¹ ∈ U)
    (l : W ≤ N.comap p ⊓ V) {n : ℕ} (gl : W.relIndex V * n = N.relIndex U) (z : N.relIndex U ≠ 0) :
    W.relIndex (N.comap p ⊓ V) ≠ 0 ∧ (N ⊔ p.range).index = n * W.relIndex (N.comap p ⊓ V) := by
  have i2 : (N ⊔ p.range).index = (N ⊔ p.range).relIndex U := by
    rw [← Subgroup.relIndex_sup_right, show U ⊔ (N ⊔ p.range) = ⊤ from eq_top_iff.2 fun a _ => ?_,
      Subgroup.relIndex_top_right]
    obtain ⟨u, hu⟩ := hU a
    simpa using mul_mem (Subgroup.mem_sup_right (Subgroup.mem_sup_right ⟨u, rfl⟩ : _ ∈ N ⊔ p.range) :
      _ ∈ U ⊔ (N ⊔ p.range)) (Subgroup.mem_sup_left hu)
  have l' : V.map p ≤ U := by rintro _ ⟨a, ha, rfl⟩; exact (hV a).1 ha
  have i3 : (N ⊔ p.range) ⊓ U = V.map p ⊔ N ⊓ U := by
    refine le_antisymm (fun a ha => ?_) (sup_le (le_inf ((V.map_le_range p).trans le_sup_right) l')
      (inf_le_inf_right _ le_sup_left))
    obtain ⟨b, hb, _, ⟨u, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ha.1
    obtain ⟨β, b1, b2⟩ := hN b hb
    refine Subgroup.mem_sup.2 ⟨_, ⟨u * β, (hV _).2 ?_, rfl⟩, _, Subgroup.mem_inf.2 ⟨mul_mem hb (inv_mem b1), b2⟩, ?_⟩
    · simpa [mul_comm, mul_left_comm, mul_assoc] using U.mul_mem ha.2 (U.inv_mem b2)
    · simp [mul_comm, mul_left_comm]
  have i4 : N.relIndex U = (N.comap p).relIndex V * (N ⊔ p.range).index := by
    rw [i2, ← Subgroup.inf_relIndex_right N, ← Subgroup.inf_relIndex_right (N ⊔ p.range),
      ← Subgroup.relIndex_mul_relIndex (N ⊓ U) ((N ⊔ p.range) ⊓ U) U (inf_le_inf_right _ le_sup_left) inf_le_right,
      Subgroup.relIndex_comap]
    congr 1
    rw [i3, Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_right, inf_assoc, inf_eq_right.2 l',
      Subgroup.inf_relIndex_right]
  have i5 := Subgroup.relIndex_mul_relIndex _ _ V l inf_le_right
  rw [Subgroup.inf_relIndex_right] at i5
  rw [← i5] at gl
  refine ⟨fun e => z (by rw [← gl, e, zero_mul, zero_mul]), ?_⟩
  rw [i4] at gl z
  apply mul_left_cancel₀ (left_ne_zero_of_mul z)
  rw [← gl]; ring
section
variable {K : Type} [Field K] [NumberField K] {T : Set (Pl K)}
lemma mem_US' {a : IdeleGroup₂ K} : a ∈ UnitIdelesOutside T ↔ ∀ v ∉ T, od (evI v a) = 0 := by
  simp only [mem_unitIdelesOutside_iff, ← mem_localUnitGroup_iff_ord, mem_localUnitGroup_iff_valued]
lemma Big.exists_principal_inv_mul_mem_unitIdeles (h : Big T) (a : IdeleGroup₂ K) : ∃ u, (principalIdele₃ K u)⁻¹ * a ∈ UnitIdelesOutside T := by
  obtain ⟨u, hu⟩ := h.div (fun v => od (evI v a))
    ((FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2.mono fun v hv => mem_localUnitGroup_iff_valued.2 hv)
  refine ⟨u, mem_US'.2 fun v hv => ?_⟩
  rw [map_mul, map_inv, localOrd_mul, ← zpow_neg_one, localOrd_zpow, ← hu v hv, og]; ring
lemma mem_sUnitIdeles_of_finitePart_eq_one {a : IdeleGroup₂ K} (h : a.2 = 1) : a ∈ UnitIdelesOutside T := mem_unitIdelesOutside_iff.2 fun v _ => by rw [coe_ideleComponent₂, h]; exact map_one _
lemma singleIdele_mem_sUnitIdeles {v : Pl K} {b} (h : v ∉ T → b ∈ LocalUnitGroup v) : atI v b ∈ UnitIdelesOutside T := mem_unitIdelesOutside_iff.2 fun w hw => by
  by_cases e : w = v
  · subst e; rw [(isLocalIdeleAt_localIdele w b).self]; exact mem_localUnitGroup_iff_valued.1 (h hw)
  · rw [(isLocalIdeleAt_localIdele v b).ne e]; exact map_one _
def jS (S : Finset (Pl K)) : IdeleGroup₂ K →* (∀ v : S, (AdicCompletionAt v.1)ˣ) × ({w : InfinitePlace K // w.IsReal} → ℝˣ) :=
  (MonoidHom.pi fun v : S => evI v.1).prod ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))
lemma map_sProjection_sUnitIdeles_eq_top (S : Finset (Pl K)) : (UnitIdelesOutside (S : Set (Pl K))).map (jS S) = ⊤ := by
  refine eq_top_iff.2 fun ⟨b, r⟩ _ => ⟨((r, 1), 1) * ∏ v : S, atI v.1 (b v),
    mul_mem (mem_sUnitIdeles_of_finitePart_eq_one rfl) (prod_mem fun v _ => singleIdele_mem_sUnitIdeles fun h => (h v.2).elim), Prod.ext (funext fun w => ?_) ?_⟩
  · change evI w.1 _ = b w
    rw [map_mul, show evI w.1 (((r, 1), 1) : IdeleGroup₂ K) = 1 from Units.ext rfl, one_mul, map_prod,
      Finset.prod_eq_single w (fun v _ h => (isLocalIdeleAt_localIdele _ _).ne fun e => h (Subtype.ext e.symm)) (by simp),
      (isLocalIdeleAt_localIdele _ _).self]
  · change r * (∏ v : S, atI v.1 (b v)).1.1 = r
    rw [Prod.fst_prod, Finset.prod_eq_one fun v _ => (isLocalIdeleAt_localIdele _ _).1]; simp
lemma idx_pi {I : Type} [Fintype I] {A : I → Type} [∀ i, CommGroup (A i)] (H : ∀ i, Subgroup (A i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp_rw [Subgroup.index, ← Nat.card_pi]
  refine Nat.card_congr ((Quotient.congrRight (fun x y ↦ ?_)).trans (Setoid.piQuotientEquiv _).symm)
  rw [QuotientGroup.leftRel_pi]
lemma relIndex_comap_sProjection_eq_prod_index (S : Finset (Pl K)) (A : ∀ v : Pl K, Subgroup (AdicCompletionAt v)ˣ) (R : {w : InfinitePlace K // w.IsReal} → Subgroup ℝˣ) :
    (((Subgroup.pi Set.univ fun v : S => A v.1).prod (Subgroup.pi Set.univ R)).comap (jS S)).relIndex (UnitIdelesOutside S) =
      (∏ v, (R v).index) * ∏ v ∈ S, (A v).index := by
  rw [Subgroup.relIndex_comap, map_sProjection_sUnitIdeles_eq_top, Subgroup.relIndex_top_right, Subgroup.index_prod, mul_comm,
    ← Finset.prod_coe_sort S fun v => (A v).index, idx_pi R]
  exact congrArg _ (idx_pi (A := fun v : S => (AdicCompletionAt v.1)ˣ) fun v => A v.1)
end
variable {k L : Fld} [NumberField k] [NumberField L]
lemma norm_unitIdeles {h : k ≤ L} {n} (hn : T.IsIdelicNorm h n) (S : Set (Pl k)) {a} :
    letI := alg h; a ∈ UnitIdelesOutside (bl k ⁻¹' S) → n a ∈ UnitIdelesOutside S := by
  let _ := alg h
  intro ha
  refine (openSub L ((UnitIdelesOutside S).comap n) ((isOpen_unitIdelesOutside S).preimage hn.1)).2.2.2 a (fun w => ?_) fun w => ?_
  · let w' : PlacesAboveAlong (algebraMap k L) (bl k w) := ⟨w, mem_Tv'.2 rfl⟩
    let _ := (exT w').toAlgebra
    rw [Subgroup.mem_comap, hn.2.2.1 (bl k w) w w'.2 (evI w a) (Units.map (Algebra.norm (AdicCompletionAt (bl k w))) (evI w a))
      (localNorm_eq_of_isCompletionExtension (x := ptV k (bl k w)) (y := ptV L w) h (isCompletionExtension_placesAboveAlong w') _).symm]
    exact singleIdele_mem_sUnitIdeles fun e => mem_localUnitGroup_iff_valued.2 ((isCompletionExtension_placesAboveAlong w').norm_unit_of_isCompletionExtension (mem_unitIdelesOutside_iff.1 ha w e))
  · rw [Subgroup.mem_comap, hn.2.2.2.1]; exact mem_sUnitIdeles_of_finitePart_eq_one rfl
theorem master (h : AbG k L) (c : IsCyclicQuotient (Gal k) (Gal L)) (S₀ : Set (Pl k)) (h0 : S₀.Finite) : letI := alg h.1
    ∃ S : Set (Pl k), S₀ ⊆ S ∧ ∃ m, m ≠ 0 ∧ (IdelicNormGroup k L).index = (Gal L).relIndex (Gal k) * m ∧
      (m = 1 → ∀ a ∈ S.unit k, principalIdele₃ k a ∈ NmI k L → a ∈ SUnitNorms L S) := by
  let _ := alg h.1
  have hG := ab_over h
  have := (gal_res hG).1
  obtain ⟨g, hg⟩ := gal_gen hG c
  obtain ⟨S1, f1, b1⟩ := exists_big k
  obtain ⟨S2, f2, b2⟩ := exists_big L
  obtain ⟨S3, f3, b3⟩ := unr_ae k L
  obtain ⟨S4, f4, b4⟩ := unit_ae hG
  obtain ⟨S, hS⟩ := ((((h0.union f1).union (f2.image (bl k))).union f3).union f4).exists_finset_coe
  have B1 : Big (S : Set (Pl k)) := b1.mono fun v hv => hS ▸ by simp [hv]
  have B2 : Big (bl k ⁻¹' S : Set (Pl L)) := b2.mono fun v hv =>
    show bl k v ∈ (S : Set (Pl k)) from hS ▸ .inl (.inl (.inr ⟨v, hv, rfl⟩))
  have gl := glob hg IdelicClassFields.herbrand_holds S B1 (fun w hw => b3 w fun e => hw (show _ ∈ (S : Set (Pl k)) from hS ▸ by simp [e]))
    (fun v => (LocalNormSubgroup L v).index) fun v _ => localNorm_card h c v
  have B4 : ∀ v ∉ S, LocalUnitGroup v ≤ LocalNormSubgroup L v := fun v hv => b4 v fun e => hv (show _ ∈ (S : Set (Pl k)) from hS ▸ by simp [e])
  obtain ⟨n, hn⟩ := idelicNormExistence_holds k L h.1
  let N := n.range ⊔ C0 k
  have hN : ∀ a, a ∈ NmI k L ↔ a ∈ N := hn.2.2.2.2.2 hG
  have hNG : IdelicNormGroup k L = N ⊔ (principalIdele₃ k).range := by
    rw [IdelicNormGroup, show NmI k L = (N : Set _) from Set.ext hN, Subgroup.closure_eq]
  let U := UnitIdelesOutside (S : Set (Pl k))
  let V := (S : Set (Pl k)).unit k
  have hV : ∀ a, a ∈ V ↔ principalIdele₃ k a ∈ U := fun a => mem_unit.trans mem_US'.symm
  have C0U : C0 k ≤ U := fun a ha => mem_sUnitIdeles_of_finitePart_eq_one ha.1
  have np : ∀ β : Lˣ, n (principalIdele₃ L β) * (principalIdele₃ k (Units.map (Algebra.norm k : L →* k) β))⁻¹ ∈ C0 k :=
    fun β => hn.2.1 β _ rfl
  have np' : ∀ β : Lˣ, principalIdele₃ k (Units.map (Algebra.norm k : L →* k) β) ∈ N := fun β =>
    mem_of (Subgroup.mem_sup_right (np β)) (Subgroup.mem_sup_left ⟨principalIdele₃ L β, rfl⟩)
  have i1 : N.relIndex U = (∏ v : InfinitePlace k, eI L v) * ∏ v ∈ S, (LocalNormSubgroup L v).index := by
    have : N ⊓ U = (((Subgroup.pi Set.univ fun v : S => LocalNormSubgroup L v.1).prod (Subgroup.pi Set.univ (RealNormSubgroup h.1))).comap
        (jS S)) ⊓ U := Subgroup.ext fun a => and_congr_left fun ha => by
      refine ((hN a).symm.trans (mem_ideleNormSubgroup_iff_local hG a)).trans
        (and_congr ⟨fun H v _ => H v, fun H v => ?_⟩ ⟨fun H v _ => H v, fun H v => H v trivial⟩)
      by_cases e : v ∈ S
      · exact H ⟨v, e⟩ trivial
      · exact B4 v e (mem_US'.1 ha v e)
    rw [← Subgroup.inf_relIndex_right, this, Subgroup.inf_relIndex_right, relIndex_comap_sProjection_eq_prod_index, localTerm_prod]
  have l : SUnitNorms L S ≤ N.comap (principalIdele₃ k) ⊓ V := by
    rintro _ ⟨β, hβ, rfl⟩
    refine ⟨np' β, (hV _).2 ?_⟩
    exact mem_of (C0U (np β)) (norm_unitIdeles hn _ (mem_US'.2 (mem_unit.1 hβ)))
  have n0 : Module.finrank k L ≠ 0 := Module.finrank_pos.ne'
  have z : N.relIndex U ≠ 0 := by
    rw [i1]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ z => n0 (by rw [← infinite_localDegree_mul_card_eq_finrank v, z, zero_mul]))
      (Finset.prod_ne_zero_iff.2 fun v _ z => n0 (by rw [← localNorm_card h c v, z, zero_mul]))
  obtain ⟨r1, r2⟩ := abs_idx (principalIdele₃ k) N U V _ hV B1.exists_principal_inv_mul_mem_unitIdeles (fun b hb => by
    obtain ⟨_, ⟨B, rfl⟩, z, hz, rfl⟩ := Subgroup.mem_sup.1 hb
    obtain ⟨β, hβ⟩ := B2.exists_principal_inv_mul_mem_unitIdeles B
    refine ⟨_, np' β, ?_⟩
    exact mem_of' (map_inv n _ ▸ map_mul n _ _ ▸ norm_unitIdeles hn _ hβ) (C0U hz) (C0U (np β))) l (gl.trans i1.symm) z
  refine ⟨S, fun v hv => hS ▸ by simp [hv], _, r1, by rw [hNG, r2, index_Gal h.1],
    fun e a ha hb => Subgroup.relIndex_eq_one.1 e (Subgroup.mem_inf.2 ⟨(hN _).1 hb, ha⟩)⟩
end I
end IdelicClassFields
namespace IdelicClassFields
open I
theorem first_inequality_classFieldTheory : T.FirstNormIndexInequality := fun k L _ h c => by
  have : NumberField L := { to_finiteDimensional := h.2.1 }
  obtain ⟨S, -, m, m0, e, -⟩ := master h c ∅ Set.finite_empty
  rw [e]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero m0)
theorem hasseF : T.HasseF := fun k L _ _ _ h c i a ha => by
  obtain ⟨S, hS, m, m0, e, H⟩ := master h c _ (Filter.eventually_cofinite.1 (eventually_globalOrd_eq_zero a))
  have n0 : (Gal L).relIndex (Gal k) ≠ 0 := by
    let _ := alg h.1
    have : FiniteDimensional k L := Module.Finite.of_restrictScalars_finite ℚ k L
    rw [index_Gal h.1]; exact Module.finrank_pos.ne'
  have : m = 1 := by
    rw [e] at i
    have := Nat.le_of_mul_le_mul_left (i.trans (mul_one _).ge) (Nat.pos_of_ne_zero n0)
    omega
  obtain ⟨b, -, rfl⟩ := H this a (mem_unit.2 fun v hv => not_not.1 (mt (@hS v) hv)) ha
  exact ⟨b, rfl⟩
end IdelicClassFields
end
end
section
open MeasureTheory Set Complex
noncomputable section
namespace IdelicClassFields
namespace Th
variable {ι : Type} [Fintype ι]
def halfOpenUnitCube (k : ι → ℤ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc (k i : ℝ) (k i + 1)}
lemma measurableSet_halfOpenUnitCube (k : ι → ℤ) : MeasurableSet (halfOpenUnitCube k) := by
  have : halfOpenUnitCube k = Set.pi univ fun i => Ioc (k i : ℝ) (k i + 1) := by ext; simp [halfOpenUnitCube]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
lemma hasSum_cube {F : (ι → ℝ) → ℂ} (hF : Integrable F) :
    HasSum (fun k : ι → ℤ => ∫ x in halfOpenUnitCube 0, F (x + fun i => (k i : ℝ))) (∫ x, F x) := by
  have U : (⋃ k : ι → ℤ, halfOpenUnitCube k) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.2 ⟨fun i => ⌈x i⌉ - 1, fun i => by
      push_cast; exact ⟨by linarith [Int.ceil_lt_add_one (x i)], by linarith [Int.le_ceil (x i)]⟩⟩
  have h := hasSum_integral_iUnion (μ := volume) (f := F) measurableSet_halfOpenUnitCube (fun k l hkl => ?_) (by rw [U]; exact hF.integrableOn)
  · rw [U, Measure.restrict_univ] at h
    refine h.congr_fun fun k => Eq.symm ?_
    rw [← (measurePreserving_add_right volume (fun i => (k i : ℝ))).setIntegral_preimage_emb
      (measurableEmbedding_addRight _)]
    congr 2; ext x; simp [halfOpenUnitCube, add_comm (x _)]
  · refine Set.disjoint_left.2 fun x h1 h2 => hkl (funext fun i => ?_)
    have a := h1 i; have b := h2 i
    have : (k i : ℝ) < l i + 1 := a.1.trans_le b.2
    have : (l i : ℝ) < k i + 1 := b.1.trans_le a.2
    have : k i < l i + 1 := by exact_mod_cast ‹(k i : ℝ) < l i + 1›
    have : l i < k i + 1 := by exact_mod_cast ‹(l i : ℝ) < k i + 1›
    omega
def ch (k : ι → ℤ) (x : ι → ℝ) : ℂ := cexp (2 * Real.pi * I * (∑ i, k i * x i : ℝ))
lemma torusCharacter_add_intCast (k l : ι → ℤ) (x : ι → ℝ) : ch k (x + fun i => (l i : ℝ)) = ch k x := by
  have : (∑ i, k i * (x + fun i => (l i : ℝ)) i : ℝ) = (∑ i, k i * x i : ℝ) + (∑ i, k i * l i : ℤ) := by
    simp [mul_add, Finset.sum_add_distrib]
  rw [ch, ch, this, ofReal_add, mul_add, Complex.exp_add, ofReal_intCast, mul_comm _ ((_ : ℤ) : ℂ),
    exp_int_mul_two_pi_mul_I, mul_one]
lemma norm_torusCharacter (k : ι → ℤ) (x : ι → ℝ) : ‖ch k x‖ = 1 := by
  rw [ch, norm_exp]; simp [-ofReal_sum]
lemma continuous_torusCharacter (k : ι → ℤ) : Continuous (ch k) := by unfold ch; fun_prop
lemma mFourier_coe_eq_torusCharacter (k : ι → ℤ) (x : ι → ℝ) : UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) = ch k x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ch, ← Complex.exp_sum]
  congr 1; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
theorem poisson0 {f : (ι → ℝ) → ℂ} (fc : Continuous f) (fi : Integrable f)
    (fb : ∀ K, IsCompact K → ∃ u : (ι → ℤ) → ℝ, Summable u ∧ ∀ x ∈ K, ∀ k, ‖f (x + fun i => (k i : ℝ))‖ ≤ u k)
    (fs : Summable fun k => ∫ x, f x * ch k x) :
    ∑' k : ι → ℤ, f (fun i => k i) = ∑' k, ∫ x, f x * ch k x := by
  let g : (ι → ℝ) → ℂ := fun x => ∑' k : ι → ℤ, f (x + fun i => (k i : ℝ))
  have gc : Continuous g := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨K, k1, k2⟩ := exists_compact_mem_nhds x
    obtain ⟨u, u1, u2⟩ := fb K k1
    exact (continuousOn_tsum (fun r => (by fun_prop : Continuous _).continuousOn) u1
      fun r y hy => u2 y hy r).continuousAt k2
  have gp (x) (l : ι → ℤ) : g (x + fun i => (l i : ℝ)) = g x := by
    refine (tsum_congr fun k => ?_).trans ((Equiv.addLeft l).tsum_eq (fun k : ι → ℤ => f (x + fun i => (k i : ℝ))))
    congr 1; ext i; simp [add_assoc]
  have hG (x : ι → ℝ) : g (fun i => Quotient.out (x i : UnitAddCircle)) = g x := by
    have this (i) : ∃ l : ℤ, Quotient.out (x i : UnitAddCircle) = x i + l := by
      obtain ⟨⟨_, l, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (AddSubgroup.zmultiples (1 : ℝ)) (x i)
      exact ⟨l, by simpa using h⟩
    choose l hl using this
    rw [← gp x l]; congr 1; ext i; exact hl i
  have q : IsOpenQuotientMap (Pi.map fun (_ : ι) (x : ℝ) => (x : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  let G : C(UnitAddTorus ι, ℂ) := ⟨fun t => g fun i => Quotient.out (t i), by
    rw [← q.continuous_comp_iff]; convert gc using 1; ext x; exact hG x⟩
  have GG (x : ι → ℝ) : G (fun i => x i) = g x := hG x
  have co (k) : UnitAddTorus.mFourierCoeff G k = ∫ x, f x * ch (-k) x := by
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ 0]
    have hi : Integrable fun x => f x * ch (-k) x :=
      fi.mul_bdd (c := 1) (continuous_torusCharacter _).aestronglyMeasurable (.of_forall fun x => (norm_torusCharacter _ _).le)
    have e : {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} = halfOpenUnitCube 0 := by ext; simp [halfOpenUnitCube]
    obtain ⟨u, u1, u2⟩ := fb (Icc 0 1) isCompact_Icc
    have sub : halfOpenUnitCube (0 : ι → ℤ) ⊆ Icc 0 1 := fun x h =>
      ⟨fun i => by simpa using (h i).1.le, fun i => by simpa using (h i).2⟩
    have fin : IsFiniteMeasure (volume.restrict (halfOpenUnitCube (0 : ι → ℤ))) :=
      ⟨by simpa using (measure_mono sub).trans_lt isCompact_Icc.measure_lt_top⟩
    rw [e]
    refine HasSum.unique ?_ (hasSum_cube hi)
    refine hasSum_integral_of_dominated_convergence (fun l _ => u l)
      (fun l => Continuous.aestronglyMeasurable (by have := continuous_torusCharacter (-k); fun_prop)) (fun l => ?_)
      (.of_forall fun _ => u1) (integrable_const _) ?_
    · filter_upwards [ae_restrict_mem (measurableSet_halfOpenUnitCube 0)] with x hx
      rw [norm_mul, norm_torusCharacter, mul_one]; exact u2 x (sub hx) l
    · filter_upwards [ae_restrict_mem (measurableSet_halfOpenUnitCube 0)] with x hx
      simp only [torusCharacter_add_intCast, GG, mFourier_coe_eq_torusCharacter, smul_eq_mul]; rw [mul_comm]
      exact (Summable.of_norm_bounded u1 (u2 x (sub hx))).hasSum.mul_right _
  have := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := G)
    (by rw [funext co]; exact (Equiv.neg _).summable_iff.2 fs) (fun i => ((0 : ι → ℝ) i : UnitAddCircle))
  rw [GG] at this
  simp only [mFourier_coe_eq_torusCharacter, co, ch, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, exp_zero, smul_eq_mul, mul_one] at this
  rw [← (Equiv.neg _).tsum_eq fun k => ∫ x, f x * ch k x]
  simpa [g, ch] using this.tsum_eq.symm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma map_basis (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure] (F : E → ℂ) :
    (Integrable F μ → Integrable fun x => F (b.equivFun.symm x)) ∧
    ∫ x, F x ∂μ = μ.real (ZSpan.fundamentalDomain b) * ∫ x, F (b.equivFun.symm x) := by
  have := Module.Finite.of_basis b
  let e := b.equivFunL.symm
  have h := Measure.isAddLeftInvariant_eq_smul μ (volume.map e)
  set c := μ.addHaarScalarFactor (volume.map e)
  have c0 : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have me := e.toHomeomorph.measurableEmbedding
  have v : μ.real (ZSpan.fundamentalDomain b) = c := by
    rw [h, measureReal_nnreal_smul_apply, Measure.real]
    erw [me.map_apply]
    have : e ⁻¹' ZSpan.fundamentalDomain b = Set.pi univ fun _ => Ico 0 1 := by
      ext x
      have : ⇑(b.repr (e x)) = x := b.equivFun.apply_symm_apply x
      simp [ZSpan.fundamentalDomain, this]
    erw [this]; simp [volume_pi_pi]
  constructor
  · intro hF
    rw [h] at hF
    exact me.integrable_map_iff.1 ((integrable_smul_measure (by simpa using c0.ne') (by simp)).1 hF)
  · rw [v]; conv_lhs => rw [h]
    rw [integral_smul_nnreal_measure]; erw [me.integral_map]; rfl
theorem poisson (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℂ} (fc : Continuous f)
    (fi : Integrable f μ) (fb : ∀ K, IsCompact K → ∃ u : (ι → ℤ) → ℝ, Summable u ∧ ∀ x ∈ K, ∀ k,
      ‖f (x + b.equivFun.symm fun i => (k i : ℝ))‖ ≤ u k)
    (fs : Summable fun k => ∫ x, f x * ch k (b.equivFun x) ∂μ) :
    μ.real (ZSpan.fundamentalDomain b) * ∑' k : ι → ℤ, f (b.equivFun.symm fun i => k i) =
      ∑' k, ∫ x, f x * ch k (b.equivFun x) ∂μ := by
  have ec : Continuous b.equivFun.symm := b.equivFunL.symm.continuous
  have h (k) := (map_basis b μ fun x => f x * ch k (b.equivFun x)).2
  simp only [LinearEquiv.apply_symm_apply] at h
  have c0 : (μ.real (ZSpan.fundamentalDomain b) : ℂ) ≠ 0 := by
    have := Module.Finite.of_basis b
    exact_mod_cast (measureReal_ne_zero_iff (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne).2
      (ZSpan.measure_fundamentalDomain_ne_zero b)
  simp only [h] at fs ⊢
  rw [tsum_mul_left, poisson0 (f := fun x => f (b.equivFun.symm x)) (fc.comp ec) ((map_basis b μ f).1 fi) ?_
    ((summable_mul_left_iff c0).1 fs)]
  intro K hK
  obtain ⟨u, u1, u2⟩ := fb _ (hK.image ec)
  exact ⟨u, u1, fun x hx k => by rw [map_add]; exact u2 _ ⟨x, hx, rfl⟩ k⟩
end Th
end IdelicClassFields
end
end
section
open MeasureTheory Set Complex
open scoped Real
noncomputable section
namespace IdelicClassFields
namespace Th
lemma int_exp (g : ℝ → ℂ) : ∫ y in Ioi 0, g y = ∫ x, (Real.exp x : ℂ) * g (Real.exp x) := by
  rw [← Real.range_exp, ← image_univ, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp [abs_of_pos (Real.exp_pos _), -ofReal_exp]
lemma integral_exp_neg_mul_exp_sq_eq_Gamma {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    ∫ u : ℝ, cexp (-(a * Real.exp u ^ 2 : ℝ)) * cexp (2 * z * u) = 1 / 2 * ((1 / a : ℂ) ^ z * Gamma z) := by
  rw [← integral_cpow_mul_exp_neg_mul_Ioi hz (by simpa using ha), int_exp]
  have := Measure.integral_comp_mul_left (fun x : ℝ => (Real.exp x : ℂ) * ((Real.exp x : ℂ) ^ (z - 1) *
    cexp (-(a * Real.exp x)))) 2
  rw [show (1 / 2 : ℂ) = ((|(2 : ℝ)⁻¹| : ℝ) : ℂ) by rw [abs_of_pos (by norm_num)]; norm_num, ← real_smul, ← this]
  congr 1; ext u
  rw [ofReal_exp (2 * u), ← mul_assoc, cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simp; positivity) (by simp; positivity),
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; rw [← Complex.exp_nat_mul]; push_cast; ring
def gR (o : Prop) [Decidable o] (u x : ℝ) : ℂ :=
  (if o then ((Real.exp u * x : ℝ) : ℂ) else 1) * cexp (-(π * x ^ 2 * Real.exp u ^ 2 : ℝ))
def gC (u : ℝ) (z : ℂ) : ℂ := cexp (-(2 * π * ‖z‖ ^ 2 * Real.exp u ^ 2 : ℝ))
lemma pw {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (1 / ((a * b ^ 2 : ℝ) : ℂ)) ^ z = (a : ℂ) ^ (-z) * (b : ℂ) ^ (-(2 * z)) := by
  have h (c : ℝ) (hc : 0 < c) (w : ℂ) : (c : ℂ) ^ w = cexp (Real.log c * w) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hc.ne'), ofReal_log hc.le]
  rw [← ofReal_one, ← ofReal_div, h _ (by positivity), h _ ha, h _ hb, ← Complex.exp_add,
    one_div, Real.log_inv, Real.log_mul ha.ne' (by positivity), Real.log_pow]
  congr 1; push_cast; ring
lemma pw0 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (1 / ((a * b : ℝ) : ℂ)) ^ z = (a : ℂ) ^ (-z) * (b : ℂ) ^ (-z) := by
  have h (c : ℝ) (hc : 0 < c) (w : ℂ) : (c : ℂ) ^ w = cexp (Real.log c * w) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hc.ne'), ofReal_log hc.le]
  rw [← ofReal_one, ← ofReal_div, h _ (by positivity), h _ ha, h _ hb, ← Complex.exp_add,
    one_div, Real.log_inv, Real.log_mul ha.ne' hb.ne']
  congr 1; push_cast; ring
lemma mellin_complexGaussian_eq_GammaComplex {z : ℂ} (hz : z ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ u : ℝ, gC u z * cexp (s * (2 * u : ℝ)) = 1 / 4 * Gammaℂ s * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s) := by
  have n : 0 < ‖z‖ := norm_pos_iff.2 hz
  have := integral_exp_neg_mul_exp_sq_eq_Gamma (a := 2 * π * ‖z‖ ^ 2) (by positivity) hs
  rw [pw0 (by positivity) (by positivity)] at this
  simp only [gC, show ∀ u : ℝ, s * (2 * u : ℝ) = 2 * s * u from fun u => by push_cast; ring]
  rw [this, Gammaℂ_def]; push_cast; ring
lemma mellin_realGaussian_eq_GammaReal (o : Prop) [Decidable o] {x : ℝ} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ u : ℝ, gR o u x * cexp (s * u) = 1 / 2 * Gammaℝ (s + if o then 1 else 0) *
      ((if o then (SignType.sign x : ℂ) else 1) * ((|x| : ℝ) : ℂ) ^ (-s)) := by
  have n : 0 < |x| := abs_pos.2 hx
  have h (z : ℂ) (hz : 0 < z.re) := integral_exp_neg_mul_exp_sq_eq_Gamma (a := π * |x| ^ 2) (by positivity) (z := z / 2) (by simpa using hz)
  simp only [pw Real.pi_pos n] at h
  simp only [sq_abs] at h
  unfold gR
  split_ifs
  · have := h (s + 1) (by simp; linarith)
    have e : ∀ u : ℝ, ((Real.exp u * x : ℝ) : ℂ) * cexp (-(π * x ^ 2 * Real.exp u ^ 2 : ℝ)) * cexp (s * u) =
        x * (cexp (-(π * x ^ 2 * Real.exp u ^ 2 : ℝ)) * cexp (2 * ((s + 1) / 2) * u)) := fun u => by
      rw [show 2 * ((s + 1) / 2) * u = s * u + u by ring, Complex.exp_add, ofReal_mul, ofReal_exp u]; ring
    simp only [e]
    rw [integral_const_mul, this, Gammaℝ_def, show -(2 * ((s + 1) / 2)) = -s + -1 by ring,
      cpow_add _ _ (by exact_mod_cast n.ne'), cpow_neg_one, neg_div]
    have : (x : ℂ) = (SignType.sign x : ℂ) * (|x| : ℝ) := by
      have := congrArg (ofReal) (sign_mul_abs x).symm
      rw [this]; rcases lt_or_gt_of_ne hx with h | h <;> simp [h]
    have n' : ((|x| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n.ne'
    conv_lhs => enter [1]; rw [this]
    field_simp
  · have := h s hs
    simp only [one_mul, add_zero, show 2 * (s / 2) = s by ring] at this ⊢
    rw [this, Gammaℝ_def, neg_div]; ring
lemma sq_cpow_two_inv' {t : ℝ} (h : 0 < t := by positivity) : ((t : ℂ) ^ 2) ^ (2⁻¹ : ℂ) = t :=
  sq_cpow_two_inv (by simpa using h)
lemma fourier_realGaussian (o : Prop) [Decidable o] (u y : ℝ) :
    ∫ x : ℝ, gR o u x * cexp (2 * π * I * (x * y : ℝ)) = (if o then I else 1) * (Real.exp (-u) : ℝ) * gR o (-u) y := by
  set t := Real.exp u with ht
  have t0 : 0 < t := Real.exp_pos u
  have t' : (t : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have p' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let b : ℂ := -(π * t ^ 2 : ℝ)
  let c : ℂ := 2 * π * I * y
  have hb : b.re < 0 := by simp only [b, neg_re, ofReal_re, neg_lt_zero]; positivity
  have e (x : ℝ) : cexp (-(π * x ^ 2 * t ^ 2 : ℝ)) * cexp (2 * π * I * (x * y : ℝ)) = cexp (b * x ^ 2 + c * x + 0) := by
    rw [← Complex.exp_add]; congr 1; simp only [b, c]; push_cast; ring
  have h0 : ∫ x : ℝ, cexp (b * x ^ 2 + c * x + 0) = (t⁻¹ : ℝ) * cexp (-(π * y ^ 2 * t⁻¹ ^ 2 : ℝ)) := by
    rw [integral_cexp_quadratic hb]
    congr 1
    · rw [show (π : ℂ) / -b = ((t⁻¹ : ℝ) : ℂ) ^ 2 by simp only [b]; push_cast; field_simp]
      rw [one_div, sq_cpow_two_inv'] 
    · congr 1; simp only [b, c]; push_cast; field_simp; rw [I_sq]; ring
  have i0 := integrable_cexp_quadratic' hb c 0
  have i1 : Integrable fun x : ℝ => x * cexp (b * x ^ 2 + c * x + 0) := by
    have := (integrable_mul_cexp_neg_mul_sq (b := -b) (by simpa using hb)).mul_bdd (c := 1)
      (g := fun x : ℝ => cexp (c * x)) (by fun_prop) (.of_forall fun x => by rw [norm_exp]; simp [c])
    refine this.congr (.of_forall fun x => ?_)
    simp [Complex.exp_add, mul_assoc]
  have h1 : 2 * b * (∫ x : ℝ, x * cexp (b * x ^ 2 + c * x + 0)) + c * ∫ x : ℝ, cexp (b * x ^ 2 + c * x + 0) = 0 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i0.const_mul _)]
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ?_) ((i1.const_mul _).add (i0.const_mul _)) i0
    have := (((((hasDerivAt_id (x : ℂ)).pow 2).const_mul b).add ((hasDerivAt_id (x : ℂ)).const_mul c)).add_const 0).cexp.comp_ofReal
    convert this using 1
    · rfl
    · simp; ring
  simp only [gR, Real.exp_neg, ← ht]
  split_ifs
  · simp only [mul_assoc _ _ (cexp _), e, ofReal_mul t, mul_assoc (t : ℂ)]
    rw [integral_const_mul]
    have b0 : 2 * b ≠ 0 := by simp [b, t', p']
    apply mul_left_cancel₀ b0
    rw [mul_left_comm, eq_neg_of_add_eq_zero_left h1, h0]
    simp only [b, c]; push_cast; field_simp
  · simp only [one_mul, e, h0]
lemma fourier_complexGaussian (u : ℝ) (y : ℂ) :
    ∫ z : ℂ, gC u z * cexp (2 * π * I * (2 * (z * y).re : ℝ)) = 1 / 2 * (Real.exp (-(2 * u)) : ℝ) * gC (-u) y := by
  set t := Real.exp u with ht
  have t0 : 0 < t := Real.exp_pos u
  have t' : (t : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have p' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (2 * π * t ^ 2 : ℝ))
    (by rw [ofReal_re]; positivity) (4 * π * I) (starRingEnd ℂ y)
  rw [show Real.exp (-(2 * u)) = t⁻¹ ^ 2 by rw [ht, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring]
  simp only [gC, Real.exp_neg, ← ht]
  convert this using 2
  · ext z; rw [← Complex.exp_add]; congr 1; simp; ring
  · simp; field_simp
  · congr 1; simp only [norm_conj]; push_cast; field_simp; rw [I_sq]; ring
end Th
end IdelicClassFields
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Real Classical
noncomputable section
namespace IdelicClassFields
namespace Th
attribute [-instance] AdelicPlaces.fintype_realPlace AdelicPlaces.fintype_complexPlace
variable {K : Type} [Field K] [NumberField K]
abbrev ComplexInfinitePlace (K : Type) [Field K] : Type := {w : InfinitePlace K // w.IsComplex}
def GG (p : Finset (RealInfinitePlace K)) (u : InfinitePlace K → ℝ) (x : mixedSpace K) : ℂ :=
  (∏ w : RealInfinitePlace K, gR (w ∈ p) (u w) (x.1 w)) * ∏ w : ComplexInfinitePlace K, gC (u w) (x.2 w)
def nu (u : InfinitePlace K → ℝ) : ℝ := ∑ w : RealInfinitePlace K, u w + ∑ w : ComplexInfinitePlace K, 2 * u w
def tr (x : mixedSpace K) : ℝ := ∑ w, x.1 w + ∑ w, 2 * (x.2 w).re
lemma nu_eq (u : InfinitePlace K → ℝ) : nu u = ∑ w, mult w * u w := by
  rw [sum_eq_sum_add_sum]; simp [nu]
lemma tr_emb (a : K) : tr (mixedEmbedding K a) = (Algebra.trace ℚ K a : ℚ) := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := a)
  rw [← (RingHom.equivRatAlgHom K ℂ).sum_comp, ← (indexEquiv K).sum_comp] at h
  apply ofReal_injective
  rw [ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), h]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, tr, add_conj]
lemma prod_ite_p (p : Finset (RealInfinitePlace K)) (f : RealInfinitePlace K → ℂ) : ∏ w, (if w ∈ p then f w else 1) = ∏ w ∈ p, f w := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]
lemma G_four (p : Finset (RealInfinitePlace K)) (u) (y : mixedSpace K) :
    ∫ x, GG p u x * cexp (2 * π * I * tr (x * y)) =
      I ^ p.card * (2⁻¹ ^ nrComplexPlaces K) * Real.exp (-nu u) * GG p (-u) y := by
  have e (x : mixedSpace K) : GG p u x * cexp (2 * π * I * tr (x * y)) =
      (∏ w : RealInfinitePlace K, gR (w ∈ p) (u w) (x.1 w) * cexp (2 * π * I * (x.1 w * y.1 w : ℝ))) *
      ∏ w : ComplexInfinitePlace K, gC (u w) (x.2 w) * cexp (2 * π * I * (2 * (x.2 w * y.2 w).re : ℝ)) := by
    simp only [GG, tr, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, ← ofReal_sum, ofReal_add, mul_add,
      Complex.exp_add, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
    ring
  simp only [e]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : RealInfinitePlace K → ℝ => ∏ w : RealInfinitePlace K, gR (w ∈ p) (u w) (x w) *
    cexp (2 * π * I * (x w * y.1 w : ℝ))) (fun x : ComplexInfinitePlace K → ℂ => ∏ w : ComplexInfinitePlace K, gC (u w) (x w) *
    cexp (2 * π * I * (2 * (x w * y.2 w).re : ℝ))),
    integral_fintype_prod_volume_eq_prod (fun (w : RealInfinitePlace K) (x : ℝ) => gR (w ∈ p) (u w) x * cexp (2 * π * I * (x * y.1 w : ℝ))),
    integral_fintype_prod_volume_eq_prod (fun (w : ComplexInfinitePlace K) (x : ℂ) => gC (u w) x * cexp (2 * π * I * (2 * (x * y.2 w).re : ℝ)))]
  simp only [fourier_realGaussian, fourier_complexGaussian]
  simp only [Finset.prod_mul_distrib, prod_ite_p, Finset.prod_const, GG, nu, ← ofReal_prod, ← Real.exp_sum,
    neg_add, Real.exp_add, Finset.sum_neg_distrib, Pi.neg_apply, ofReal_mul, one_div, Finset.card_univ]
  ring
def c0 (K : Type) [Field K] [NumberField K] : ℂ := (1 / 2) ^ nrRealPlaces K * (1 / 4) ^ nrComplexPlaces K
lemma c0_ne : c0 K ≠ 0 := by simp [c0]
lemma prod_cpow {ι : Type} (S : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) (z : ℂ) :
    ∏ i ∈ S, (f i : ℂ) ^ z = ((∏ i ∈ S, f i : ℝ) : ℂ) ^ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, ofReal_mul,
      mul_cpow_ofReal_nonneg (h a) (Finset.prod_nonneg fun i _ => h i)]
lemma Gam_eq (p : Finset (RealInfinitePlace K)) (s : ℂ) : Gam p s =
    Gammaℂ s ^ nrComplexPlaces K * ∏ w : RealInfinitePlace K, Gammaℝ (s + if w ∈ p then 1 else 0) := by
  unfold Gam; congr!
lemma G_gam (p : Finset (RealInfinitePlace K)) {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ u, GG p u (mixedEmbedding K x) * cexp (s * nu u) =
      c0 K * Gam p s * (sgn p x * ((|(Algebra.norm ℚ x : ℚ)| : ℝ) : ℂ) ^ (-s)) := by
  let f : InfinitePlace K → ℝ → ℂ := fun w t => if h : w.IsReal then
    gR (⟨w, h⟩ ∈ p) t (embedding_of_isReal h x) * cexp (s * t) else gC t (w.embedding x) * cexp (s * (2 * t : ℝ))
  have f1 (w : RealInfinitePlace K) : f w = fun t => gR (w ∈ p) t (embedding_of_isReal w.2 x) * cexp (s * t) := by
    ext t; simp only [f, dif_pos w.2]
  have f2 (w : ComplexInfinitePlace K) : f w = fun t => gC t (w.1.embedding x) * cexp (s * (2 * t : ℝ)) := by
    ext t; simp only [f, dif_neg (not_isReal_iff_isComplex.2 w.2)]
  have e (u) : GG p u (mixedEmbedding K x) * cexp (s * nu u) = ∏ w, f w (u w) := by
    rw [prod_eq_prod_mul_prod]
    simp only [f1, f2, GG, nu, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, ← ofReal_sum, ofReal_add, mul_add,
      Complex.exp_add, mixedEmbedding_apply_isReal, mixedEmbedding_apply_isComplex]
    ring
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod f, prod_eq_prod_mul_prod]
  have n : (|(Algebra.norm ℚ x : ℚ)| : ℝ) = (∏ w : RealInfinitePlace K, |embedding_of_isReal w.2 x|) * ∏ w : ComplexInfinitePlace K, ‖w.1.embedding x‖ ^ 2 := by
    have := prod_eq_abs_norm x
    rw [prod_eq_prod_mul_prod, Rat.cast_abs] at this
    rw [← this]; simp only [← Real.norm_eq_abs, norm_embedding_of_isReal, norm_embedding_eq]; simp
  simp only [f1, f2, mellin_realGaussian_eq_GammaReal _ ((map_ne_zero _).2 hx) hs, mellin_complexGaussian_eq_GammaComplex ((map_ne_zero _).2 hx) hs, Finset.prod_mul_distrib,
    prod_ite_p, Finset.prod_const, Finset.card_univ, c0, Gam_eq, sgn]
  rw [n, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) (by positivity), prod_cpow _ _ (fun _ => by positivity),
    prod_cpow _ _ (fun _ => by positivity)]
  ring
def lg (e : K) : InfinitePlace K → ℝ := fun w => Real.log (w e)
lemma G_unit (p : Finset (RealInfinitePlace K)) (u) {e : K} (he : e ≠ 0) (x : mixedSpace K) :
    GG p u (mixedEmbedding K e * x) = sgn p e * GG p (u + lg e) x := by
  have h (w : InfinitePlace K) : Real.exp ((u + lg e) w) = Real.exp (u w) * w e := by
    simp [lg, Real.exp_add, Real.exp_log (pos_iff.2 he)]
  rw [GG, GG, sgn, ← prod_ite_p p, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    have : w.1 e = |embedding_of_isReal w.2 e| := by rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
    simp only [gR, h, this, Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal, mul_pow, sq_abs]
    have h0 : embedding_of_isReal w.2 e ≠ 0 := (map_ne_zero _).2 he
    generalize embedding_of_isReal w.2 e = y at *
    rw [← mul_assoc (ite _ _ _)]; congr 1
    · split_ifs
      · rcases lt_or_gt_of_ne h0 with h | h
        · simp [h, abs_of_neg h]; ring
        · simp [h, abs_of_pos h]; ring
      · simp
    · congr 3; ring
  · refine Finset.prod_congr rfl fun w _ => ?_
    simp only [gC, h, Prod.snd_mul, Pi.mul_apply, mixedEmbedding_apply_isComplex, norm_mul, norm_embedding_eq]
    congr 3; ring
lemma G_zero (p : Finset (RealInfinitePlace K)) (u) : GG p u 0 = if p = ∅ then 1 else 0 := by
  simp only [GG, gR, gC, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Finset.prod_mul_distrib, prod_ite_p]
  split_ifs with h
  · simp [h]
  · simp [h]
lemma G_cont (p : Finset (RealInfinitePlace K)) : Continuous fun z : (InfinitePlace K → ℝ) × mixedSpace K => GG p z.1 z.2 := by
  unfold GG gR gC
  refine (continuous_finsetProd _ fun w _ => ?_).mul (by fun_prop)
  split_ifs <;> fun_prop
lemma norm_realGaussian_le (o : Prop) [Decidable o] (u x : ℝ) : ‖gR o u x‖ ≤ Real.exp (-(Real.exp u * |x|) ^ 2) := by
  have p3 := Real.pi_gt_three
  rw [gR, norm_mul, ← ofReal_neg, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    show π * x ^ 2 * Real.exp u ^ 2 = π * (Real.exp u * |x|) ^ 2 by rw [mul_pow, sq_abs]; ring]
  have : ‖(if o then ((Real.exp u * x : ℝ) : ℂ) else 1)‖ ≤ Real.exp ((Real.exp u * |x|) ^ 2) := by
    split_ifs
    · rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      generalize Real.exp u * |x| = y
      nlinarith [Real.add_one_le_exp (y ^ 2), sq_nonneg (y - 1 / 2)]
    · simpa using by positivity
  refine (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [sq_nonneg (Real.exp u * |x|)]
lemma norm_complexGaussian_le (u : ℝ) (x : ℂ) : ‖gC u x‖ ≤ Real.exp (-(Real.exp u * ‖x‖) ^ 2) := by
  have p3 := Real.pi_gt_three
  rw [gC, ← ofReal_neg, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  nlinarith [sq_nonneg (Real.exp u * ‖x‖)]
lemma G_le (p : Finset (RealInfinitePlace K)) {u} {a : ℝ} (ha : 0 ≤ a) (h : ∀ w, a ≤ Real.exp (u w)) (x : mixedSpace K) :
    ‖GG p u x‖ ≤ Real.exp (-(a * ‖x‖) ^ 2) := by
  have : ‖GG p u x‖ ≤ Real.exp (-∑ w, (Real.exp (u w) * normAtPlace w x) ^ 2) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, prod_eq_prod_mul_prod, GG, norm_mul, norm_prod, norm_prod]
    gcongr with w _ w _
    · rw [normAtPlace_apply_of_isReal w.2]; exact norm_realGaussian_le _ _ _
    · rw [normAtPlace_apply_of_isComplex w.2]; exact norm_complexGaussian_le _ _
  refine this.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun w => normAtPlace w x
  rw [norm_eq_sup'_normAtPlace, hw]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ w))
  have := normAtPlace_nonneg w x
  gcongr; exact h w
end Th
end IdelicClassFields
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilGroupLocal.F
open scoped Real Classical
noncomputable section
namespace IdelicClassFields
namespace Th
attribute [-instance] AdelicPlaces.fintype_realPlace AdelicPlaces.fintype_complexPlace
variable {K : Type} [Field K] [NumberField K]
def Good (Φ : K → ℂ) : Prop := (∃ D : ℕ, 0 < D ∧ ∀ x, Φ x ≠ 0 → ∃ a : 𝓞 K, (a : K) = D * x) ∧ ∃ M, ∀ x, ‖Φ x‖ ≤ M
lemma summable_norm_mixedEmbedding_rpow_neg {b : ℝ} (hb : Module.finrank ℚ K < b) : Summable fun a : 𝓞 K => ‖mixedEmbedding K a‖ ^ (-b) := by
  have h := ZLattice.summable_norm_rpow (mixedEmbedding.integerLattice K) (-b) (by
    rw [ZLattice.rank ℝ, mixedEmbedding.finrank]; linarith)
  let φ : 𝓞 K → mixedEmbedding.integerLattice K := fun a => ⟨mixedEmbedding K a, a, rfl⟩
  exact h.comp_injective (i := φ) fun a a' e => by
    exact_mod_cast mixedEmbedding_injective K (congrArg Subtype.val e)
lemma Good.sum {Φ : K → ℂ} (h : Good Φ) {b : ℝ} (hb : Module.finrank ℚ K < b) :
    Summable fun x : K => ‖Φ x‖ * ‖mixedEmbedding K x‖ ^ (-b) := by
  obtain ⟨⟨D, D0, hD⟩, M, hM⟩ := h
  have D1 : (D : K) ≠ 0 := by exact_mod_cast D0.ne'
  have inj : Function.Injective fun a : 𝓞 K => (a : K) / D := fun a a' e => by
    exact_mod_cast (div_left_inj' D1).1 e
  rw [← inj.summable_iff fun x hx => ?_]
  · refine .of_nonneg_of_le (fun _ => by simp only [Function.comp]; positivity) (fun a => ?_)
      ((summable_norm_mixedEmbedding_rpow_neg hb).mul_left (M * (D : ℝ)⁻¹ ^ (-b)))
    have : mixedEmbedding K ((a : K) / D) = (D : ℝ)⁻¹ • mixedEmbedding K a := by
      rw [eq_inv_smul_iff₀ (by exact_mod_cast D0.ne'), Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ _ D1]
    simp only [Function.comp, this, _root_.norm_smul, norm_inv, Real.norm_natCast]
    rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    gcongr; exact hM _
  · by_contra h0
    obtain ⟨a, ha⟩ := hD x (by rintro e; simp [e] at h0)
    exact hx ⟨a, by simp only [ha]; field_simp⟩
lemma exp_le {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) : Real.exp (-y ^ 2) ≤ Real.exp (b ^ 2) * y ^ (-b) := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_add, Real.exp_le_exp]
  have := Real.log_le_sub_one_of_pos hy
  nlinarith [sq_nonneg (y - b), mul_le_mul_of_nonneg_left this hb]
lemma Good.rho {Φ : K → ℂ} (h : Good Φ) {b : ℝ} (hb : Module.finrank ℚ K < b) : ∃ ρ : K → ℝ, Summable ρ ∧
    (∀ x, 0 ≤ ρ x) ∧ ∀ x ≠ 0, ∀ a > 0, ‖Φ x‖ * Real.exp (-(a * ‖mixedEmbedding K x‖) ^ 2) ≤ ρ x * a ^ (-b) := by
  refine ⟨_, (h.sum hb).mul_left (Real.exp (b ^ 2)), fun _ => by positivity, fun x hx a ha => ?_⟩
  have : 0 < ‖mixedEmbedding K x‖ := norm_pos_iff.2 ((map_ne_zero _).2 hx)
  have e := exp_le (mul_pos ha this) ((Nat.cast_nonneg _).trans hb.le)
  rw [Real.mul_rpow ha.le this.le] at e
  refine (mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans_eq (by ring)
lemma Good.summable_norm_mul_exp_neg_sq_mixedEmbedding {Φ : K → ℂ} (h : Good Φ) {a : ℝ} (ha : 0 < a) :
    Summable fun x : K => ‖Φ x‖ * Real.exp (-(a * ‖mixedEmbedding K x‖) ^ 2) := by
  obtain ⟨ρ, h1, -, h2⟩ := h.rho (lt_add_one _)
  refine .of_norm_bounded_eventually (h1.mul_right (a ^ (-((Module.finrank ℚ K : ℝ) + 1)))) ?_
  filter_upwards [(finite_singleton (0 : K)).compl_mem_cofinite] with x hx
  rw [Real.norm_of_nonneg (by positivity)]; exact h2 x hx a ha
lemma exp_norm (u : InfinitePlace K → ℝ) (w) : Real.exp (-‖u‖) ≤ Real.exp (u w) :=
  Real.exp_le_exp.2 (neg_le_of_abs_le (norm_le_pi_norm u w))
lemma Good.summable_mul_gaussian_mixedEmbedding {Φ : K → ℂ} (h : Good Φ) (p u) : Summable fun x : K => Φ x * GG p u (mixedEmbedding K x) :=
  .of_norm_bounded (h.summable_norm_mul_exp_neg_sq_mixedEmbedding (Real.exp_pos (-‖u‖))) fun x => by
    rw [norm_mul]; gcongr; exact G_le p (Real.exp_pos _).le (exp_norm u) _
lemma sum_inj {κ : Type} {φ : κ → K} (hφ : Function.Injective φ) {D : ℕ} (D0 : 0 < D)
    (hD : ∀ k, ∃ a : 𝓞 K, (a : K) = D * φ k) {a : ℝ} (ha : 0 < a) :
    Summable fun k => Real.exp (-(a * ‖mixedEmbedding K (φ k)‖) ^ 2) := by
  have : Good (indicator (range φ) fun _ => (1 : ℂ)) := ⟨⟨D, D0, fun x hx => by
    obtain ⟨k, rfl⟩ := mem_of_indicator_ne_zero hx; exact hD k⟩, 1, fun x => by
      by_cases h : x ∈ range φ <;> simp [h]⟩
  simpa [Function.comp_def] using (this.summable_norm_mul_exp_neg_sq_mixedEmbedding ha).comp_injective hφ
lemma G_int (p : Finset (RealInfinitePlace K)) (u) : Integrable (GG p u) := by
  have h := G_four p u 1
  have : Integrable fun x => GG p u x * cexp (2 * π * I * tr (x * 1)) := .of_integral_ne_zero (by
    rw [h]; simp [GG, gR, gC, Finset.prod_eq_zero_iff]; intro _ _; split_ifs <;> simp)
  have c : Continuous (fun x => GG p u x) := (G_cont p).comp₂ continuous_const continuous_id
  refine this.mono c.aestronglyMeasurable (.of_forall fun x => ?_)
  simp [norm_exp]
abbrev IntegralBasisIndex (K : Type) [Field K] [NumberField K] := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
def dl (k : IntegralBasisIndex K → ℤ) : K := (integralBasis K).traceDual.equivFun.symm fun i => (k i : ℚ)
lemma traceDualLattice_injective : Function.Injective (dl (K := K)) := fun k l e => funext fun i => by
  exact_mod_cast congrFun ((LinearEquiv.injective _) e) i
lemma trace_integralBasis_mul_traceDualLattice (k i) : Algebra.trace ℚ K (integralBasis K i * dl k) = k i := by
  rw [mul_comm, ← Algebra.traceForm_apply, ← Module.Basis.traceDual_repr_apply, ← Module.Basis.equivFun_apply, dl,
    LinearEquiv.apply_symm_apply]
lemma mem_range_traceDualLattice_iff (y : K) : y ∈ range dl ↔ ∀ a : 𝓞 K, eT (a * y) = 1 := by
  simp only [eT_eq_one]
  constructor
  · rintro ⟨k, rfl⟩ a
    refine ⟨∑ i, (RingOfIntegers.basis K).repr a i * k i, ?_⟩
    conv_lhs => rw [← (integralBasis K).sum_repr (a : K)]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, trace_integralBasis_mul_traceDualLattice]
    simp [integralBasis_repr_apply, RingOfIntegers.coe_eq_algebraMap]
  · intro h
    choose k hk using fun i => h (RingOfIntegers.basis K i)
    refine ⟨k, (LinearEquiv.symm_apply_eq _).2 (funext fun i => ?_)⟩
    rw [Module.Basis.equivFun_apply, Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm,
      integralBasis_apply, ← hk]
lemma exists_denominator_traceDualLattice : ∃ D : ℕ, 0 < D ∧ ∀ k, ∃ a : 𝓞 K, (a : K) = D * dl k := by
  obtain ⟨⟨_, d, d0, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) (S := K) (integralBasis K).traceDual
  choose c hc using h
  refine ⟨d.natAbs, Int.natAbs_pos.2 (nonZeroDivisors.ne_zero d0), fun k => ⟨d.sign * ∑ i, k i * c i, ?_⟩⟩
  have : ((d.natAbs : ℕ) : K) = d.sign * d := by rw [← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
  rw [this, dl, mul_assoc]
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast, hc, Module.Basis.equivFun_symm_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Algebra.smul_def]; ring_nf; simp
def trL : mixedSpace K →ₗ[ℝ] ℝ where
  toFun := tr
  map_add' x y := by simp [tr, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c x := by simp [tr, mul_add, Finset.mul_sum, mul_left_comm]
lemma torusCharacter_latticeBasis_eq_exp_trace (k) (x : mixedSpace K) : ch k ((latticeBasis K).equivFun x) =
    cexp (2 * π * I * tr (x * mixedEmbedding K (dl k))) := by
  unfold ch; congr 3
  conv_rhs => rw [← (latticeBasis K).sum_repr x]
  change _ = trL _
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, latticeBasis_apply, ← map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = _ * tr _
  rw [tr_emb, trace_integralBasis_mul_traceDualLattice, mul_comm]; simp
def oz (k : IntegralBasisIndex K → ℤ) : 𝓞 K := (RingOfIntegers.basis K).equivFun.symm k
lemma latticeBasis_symm_intCast_eq_mixedEmbedding (k) : (latticeBasis K).equivFun.symm (fun i => (k i : ℝ)) = mixedEmbedding K (oz k) := by
  simp [oz, integralBasis_apply, RingOfIntegers.coe_eq_algebraMap, Int.cast_smul_eq_zsmul]
lemma emb_nat (N : ℕ) (x : K) : mixedEmbedding K (N * x) = (N : ℝ) • mixedEmbedding K x := by
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul]
lemma four_shift (p : Finset (RealInfinitePlace K)) (u) {N : ℕ} (N0 : 0 < N) (z y : K) :
    ∫ x, GG p u (mixedEmbedding K z + (N : ℝ) • x) * cexp (2 * π * I * tr (x * mixedEmbedding K (N * y))) =
      ((N : ℝ) ^ Module.finrank ℚ K)⁻¹ * (eT (z * y) : ℂ) *
      (I ^ p.card * (2⁻¹ ^ nrComplexPlaces K) * Real.exp (-nu u) * GG p (-u) (mixedEmbedding K y)) := by
  let F : mixedSpace K → ℂ := fun x => GG p u x * cexp (2 * π * I * tr (x * mixedEmbedding K y))
  have e (x) : GG p u (mixedEmbedding K z + (N : ℝ) • x) * cexp (2 * π * I * tr (x * mixedEmbedding K (N * y))) =
      (eT (z * y) : ℂ) * F (mixedEmbedding K z + (N : ℝ) • x) := by
    have : tr ((mixedEmbedding K z + (N : ℝ) • x) * mixedEmbedding K y) =
        (Algebra.trace ℚ K (z * y) : ℚ) + tr (x * mixedEmbedding K (N * y)) := by
      rw [add_mul, ← map_mul, ← tr_emb, emb_nat, smul_mul_assoc, mul_smul_comm]; exact trL.map_add _ _
    simp only [F, this, eT, AddChar.coe_mk, Circle.coe_exp]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => F (mixedEmbedding K z + x)),
    integral_add_left_eq_self, G_four, mixedEmbedding.finrank, abs_of_pos (by positivity), real_smul]
  push_cast; ring
theorem coset (p : Finset (RealInfinitePlace K)) (u) {N : ℕ} (N0 : 0 < N) (z : K) :
    (Summable fun k => (eT (z * (dl k / N)) : ℂ) * GG p (-u) (mixedEmbedding K (dl k / N))) ∧
    ∑' a : 𝓞 K, GG p u (mixedEmbedding K (z + N * a)) = I ^ p.card * Real.exp (-nu u) *
      ((√|(discr K : ℝ)| * (N : ℝ) ^ Module.finrank ℚ K)⁻¹ : ℝ) *
      ∑' k, (eT (z * (dl k / N)) : ℂ) * GG p (-u) (mixedEmbedding K (dl k / N)) := by
  have N1 : (N : K) ≠ 0 := by exact_mod_cast N0.ne'
  obtain ⟨D, D0, hD⟩ := exists_denominator_traceDualLattice (K := K)
  have S : Summable fun k => (eT (z * (dl k / N)) : ℂ) * GG p (-u) (mixedEmbedding K (dl k / N)) := by
    refine .of_norm_bounded (sum_inj (φ := fun k => dl k / (N : K)) (fun k l e => traceDualLattice_injective ((div_left_inj' N1).1 e))
      (mul_pos D0 N0) (fun k => ?_) (Real.exp_pos (-‖-u‖))) fun k => ?_
    · obtain ⟨a, ha⟩ := hD k; exact ⟨a, by rw [ha]; push_cast; field_simp⟩
    · rw [norm_mul, Circle.norm_coe, one_mul]; exact G_le p (Real.exp_pos _).le (exp_norm _) _
  refine ⟨S, ?_⟩
  have hc (k) : ∫ x, GG p u (mixedEmbedding K z + (N : ℝ) • x) * ch k ((latticeBasis K).equivFun x) =
      (((N : ℝ) ^ Module.finrank ℚ K)⁻¹ * (I ^ p.card * (2⁻¹ ^ nrComplexPlaces K) * Real.exp (-nu u))) *
      ((eT (z * (dl k / N)) : ℂ) * GG p (-u) (mixedEmbedding K (dl k / N))) := by
    have := four_shift p u N0 z (dl k / N)
    rw [mul_div_cancel₀ _ N1] at this
    simp only [torusCharacter_latticeBasis_eq_exp_trace, this]; ring
  have P := poisson (latticeBasis K) volume (f := fun x => GG p u (mixedEmbedding K z + (N : ℝ) • x))
    ((G_cont p).comp₂ continuous_const (by fun_prop))
    (((G_int p u).comp_add_left _).comp_smul (by exact_mod_cast N0.ne')) (fun C hC => ?_)
    (by simp only [hc]; exact S.mul_left _)
  · simp only [hc, latticeBasis_symm_intCast_eq_mixedEmbedding, ← emb_nat, ← map_add] at P
    rw [tsum_mul_left, Measure.real, volume_fundamentalDomain_latticeBasis] at P
    rw [← (RingOfIntegers.basis K).equivFun.symm.toEquiv.tsum_eq]
    have d0 : (√|(discr K : ℝ)| : ℂ) ≠ 0 := by
      have : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
      exact_mod_cast (show 0 < √|(discr K : ℝ)| by positivity).ne'
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (nrComplexPlaces K) (inv_ne_zero two_ne_zero)) d0)
    convert P using 1
    · simp [oz, Int.norm_eq_abs]
    · push_cast; field_simp
  · obtain ⟨R, hR⟩ := (hC.image (f := fun x => mixedEmbedding K z + (N : ℝ) • x) (by fun_prop)).isBounded.exists_norm_le
    set a := Real.exp (-‖u‖)
    have a0 : 0 < a := Real.exp_pos _
    refine ⟨_, (sum_inj (φ := fun k => (N : K) * (oz (K := K) k : K)) (fun k l e => ?_) one_pos (fun k => ⟨(N : 𝓞 K) * oz k, by simp⟩)
      (half_pos a0)).mul_left (Real.exp ((a * R) ^ 2)), fun x hx k => ?_⟩
    · exact (RingOfIntegers.basis K).equivFun.symm.injective (RingOfIntegers.ext (mul_left_cancel₀ N1 e))
    · refine (G_le p a0.le (exp_norm u) _).trans ?_
      rw [latticeBasis_symm_intCast_eq_mixedEmbedding, smul_add, ← emb_nat, ← add_assoc, ← Real.exp_add, Real.exp_le_exp]
      have h1 := hR _ ⟨x, hx, rfl⟩
      simp only at h1
      generalize mixedEmbedding K z + (N : ℝ) • x = v at *
      generalize mixedEmbedding K (N * oz k) = l
      have h2 : ‖l‖ ≤ ‖v + l‖ + R := (norm_le_add_norm_add' v l).trans (by linarith)
      have h3 : a * ‖l‖ ≤ a * ‖v + l‖ + a * R := by nlinarith
      have h4 : (a * ‖l‖) ^ 2 ≤ (a * ‖v + l‖ + a * R) ^ 2 := by gcongr
      nlinarith [sq_nonneg (a * ‖v + l‖ - a * R), sq_nonneg (a * ‖v + l‖), sq_nonneg (a * R)]
end Th
end IdelicClassFields
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilGroupLocal.F
open scoped Real Classical
noncomputable section
namespace IdelicClassFields
namespace Th
attribute [-instance] AdelicPlaces.fintype_realPlace AdelicPlaces.fintype_complexPlace
variable {K : Type} [Field K] [NumberField K]
abbrev IntegersModSquare (K : Type) [Field K] (N : ℕ) := 𝓞 K ⧸ Ideal.span {(N : 𝓞 K) ^ 2}
lemma finite_integersModSquare {N : ℕ} (N0 : 0 < N) : Finite (IntegersModSquare K N) := Ideal.finiteQuotientOfFreeOfNeBot _ (by
  rw [Ne, Ideal.span_singleton_eq_bot]; exact pow_ne_zero _ (by exact_mod_cast N0.ne'))
lemma red {N : ℕ} (N0 : 0 < N) (a : 𝓞 K) : ∃ c : 𝓞 K,
    ((Quotient.out (Ideal.Quotient.mk _ a : IntegersModSquare K N) : 𝓞 K) : K) / N = a / N + N * c := by
  have N1 : (N : K) ≠ 0 := by exact_mod_cast N0.ne'
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk _ a : IntegersModSquare K N)))
  refine ⟨c, ?_⟩
  rw [eq_add_of_sub_eq hc.symm]; push_cast; field_simp; ring
lemma ThetaLevel₂.good {N : ℕ} {Φ : K → ℂ} (h : Lev N Φ) : Good Φ := by
  refine ⟨⟨N, h.1, h.2.1⟩, ?_⟩
  have := finite_integersModSquare (K := K) h.1
  have N1 : (N : K) ≠ 0 := by exact_mod_cast h.1.ne'
  obtain ⟨M, hM⟩ := (finite_range fun j : IntegersModSquare K N => ‖Φ (((Quotient.out j : 𝓞 K) : K) / N)‖).bddAbove
  refine ⟨max M 0, fun x => ?_⟩
  by_cases hx : Φ x = 0
  · simp [hx]
  obtain ⟨a, ha⟩ := h.2.1 x hx
  obtain ⟨c, hc⟩ := red h.1 a
  have := hM ⟨Ideal.Quotient.mk _ a, rfl⟩
  simp only [hc, h.2.2, ha, mul_div_cancel_left₀ _ N1] at this
  exact le_max_of_le_left this
lemma traceCharacter_eq_one_iff_mem_dualLattice_div {N : ℕ} (N0 : 0 < N) (y : K) : (∀ a : 𝓞 K, eT (N * a * y) = 1) ↔ y ∈ range fun k => dl k / (N : K) := by
  have N1 : (N : K) ≠ 0 := by exact_mod_cast N0.ne'
  simp only [mul_comm (N : K), mul_assoc, ← mem_range_traceDualLattice_iff]
  exact ⟨fun ⟨k, h⟩ => ⟨k, by simp only [h]; field_simp⟩, fun ⟨k, h⟩ => ⟨k, by rw [← h]; field_simp⟩⟩
lemma ThetaLevel₂.good_fourierTransform {N : ℕ} {Φ : K → ℂ} (h : Lev N Φ) : Good (FT N Φ) := by
  have := finite_integersModSquare (K := K) h.1
  have := Fintype.ofFinite (IntegersModSquare K N)
  have N1 : (N : K) ≠ 0 := by exact_mod_cast h.1.ne'
  obtain ⟨D, D0, hD⟩ := exists_denominator_traceDualLattice (K := K)
  refine ⟨⟨D * N, mul_pos D0 h.1, fun y hy => ?_⟩, ‖(((√|(discr K : ℝ)| * (N : ℝ) ^ Module.finrank ℚ K)⁻¹ : ℝ) : ℂ)‖ *
    ∑ j : IntegersModSquare K N, ‖Φ (((Quotient.out j : 𝓞 K) : K) / N)‖, fun y => ?_⟩
  · obtain ⟨k, rfl⟩ := (traceCharacter_eq_one_iff_mem_dualLattice_div h.1 y).1 (by by_contra h'; exact hy (if_neg h'))
    obtain ⟨a, ha⟩ := hD k; exact ⟨a, by rw [ha]; push_cast; field_simp⟩
  · unfold FT; split_ifs
    · rw [norm_mul, finsum_eq_sum_of_fintype]; gcongr
      exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul, Circle.norm_coe, mul_one])
    · rw [norm_zero]; positivity
lemma sgn_sq (p : Finset (RealInfinitePlace K)) {e : K} (he : e ≠ 0) : sgn p e * sgn p e = 1 := by
  rw [sgn, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ => ?_
  rcases lt_or_gt_of_ne ((map_ne_zero (embedding_of_isReal w.2)).2 he) with h | h <;> simp [h]
lemma finiteFourier_unit_mul_sign_invariant {N : ℕ} {Φ : K → ℂ} (h : Lev N Φ) (p) (ε : (𝓞 K)ˣ) (hε : ∀ x, Φ (ε * x) * sgn p (ε : K) = Φ x) (y : K) :
    FT N Φ (ε * y) * sgn p (ε : K) = FT N Φ y := by
  have := finite_integersModSquare (K := K) h.1
  have := Fintype.ofFinite (IntegersModSquare K N)
  have s := sgn_sq p (Units.coe_ne_zero ε)
  have c : (∀ a : 𝓞 K, eT (N * a * (ε * y)) = 1) ↔ ∀ a : 𝓞 K, eT (N * a * y) = 1 := by
    refine ⟨fun H a => ?_, fun H a => ?_⟩
    · have := H (a * (ε⁻¹ : (𝓞 K)ˣ))
      have e : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ε = 1 := by
        rw [RingOfIntegers.coe_eq_algebraMap, ← map_mul]; simp
      rw [← this]; congr 1; push_cast
      linear_combination -(N * a * y) * e
    · rw [← H (a * ε)]; congr 1; push_cast; ring
  unfold FT
  rw [c]
  split_ifs with H
  · rw [mul_assoc]; congr 1
    simp only [finsum_eq_sum_of_fintype]
    rw [← Equiv.sum_comp (Units.map (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K) ^ 2})).toMonoidHom ε).mulLeft
      fun j : IntegersModSquare K N => Φ (((Quotient.out j : 𝓞 K) : K) / N) * (eT (((Quotient.out j : 𝓞 K) : K) / N * y) : ℂ),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨c, hc⟩ := red h.1 ((ε : 𝓞 K) * Quotient.out j)
    rw [map_mul, Ideal.Quotient.mk_out] at hc
    erw [hc]
    rw [h.2.2, add_mul, AddChar.map_add_eq_mul, H, mul_one, ← hε]
    have e1 : (((ε : 𝓞 K) * Quotient.out j : 𝓞 K) : K) / N = ε * (((Quotient.out j : 𝓞 K) : K) / N) := by
      push_cast; ring
    rw [e1, show ((Quotient.out j : 𝓞 K) : K) / N * (ε * y) = ε * (((Quotient.out j : 𝓞 K) : K) / N) * y by ring]
    rw [mul_right_comm, mul_assoc (Φ _), s, mul_one]
  · simp
def th (p : Finset (RealInfinitePlace K)) (Φ : K → ℂ) (u : InfinitePlace K → ℝ) : ℂ := ∑' x : K, Φ x * GG p u (mixedEmbedding K x)
theorem theta_functional_equation_fourier {N : ℕ} {Φ : K → ℂ} (h : Lev N Φ) (p u) :
    th p Φ u = I ^ p.card * Real.exp (-nu u) * th p (FT N Φ) (-u) := by
  have := finite_integersModSquare (K := K) h.1
  have := Fintype.ofFinite (IntegersModSquare K N)
  have N1 : (N : K) ≠ 0 := by exact_mod_cast h.1.ne'
  let r : IntegersModSquare K N → K := fun j => ((Quotient.out j : 𝓞 K) : K) / N
  let ψ : IntegersModSquare K N × 𝓞 K → K := fun z => r z.1 + N * z.2
  have inj : Function.Injective ψ := by
    rintro ⟨j, a⟩ ⟨j', a'⟩ e
    have e' : Quotient.out j + (N : 𝓞 K) ^ 2 * a = Quotient.out j' + (N : 𝓞 K) ^ 2 * a' := RingOfIntegers.ext (by
      simp only [ψ, r] at e; push_cast; field_simp at e; exact e)
    have z : Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K) ^ 2}) ((N : 𝓞 K) ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have := congrArg (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K) ^ 2})) e'
    simp only [map_add, map_mul, z, Ideal.Quotient.mk_out, zero_mul, add_zero] at this
    subst this
    exact Prod.ext rfl (RingOfIntegers.ext (mul_left_cancel₀ N1 (add_left_cancel e)))
  have inj2 : Function.Injective fun k => dl k / (N : K) := fun k l e => traceDualLattice_injective ((div_left_inj' N1).1 e)
  rw [th, th, ← inj.tsum_eq, ← inj2.tsum_eq, Summable.tsum_prod (by exact ((ThetaLevel₂.good h).summable_mul_gaussian_mixedEmbedding p u).comp_injective inj), tsum_fintype]
  · simp only [ψ, h.2.2, tsum_mul_left, (coset p u h.1 _).2]
    have this (k) : FT N Φ (dl k / N) * GG p (-u) (mixedEmbedding K (dl k / N)) =
        ((√|(discr K : ℝ)| * (N : ℝ) ^ Module.finrank ℚ K)⁻¹ : ℝ) * ∑ j, Φ (r j) *
          ((eT (r j * (dl k / N)) : ℂ) * GG p (-u) (mixedEmbedding K (dl k / N))) := by
      rw [FT, if_pos ((traceCharacter_eq_one_iff_mem_dualLattice_div h.1 _).2 ⟨k, rfl⟩), finsum_eq_sum_of_fintype, mul_assoc, Finset.sum_mul]
      simp only [mul_assoc, r]
    simp only [this]
    rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => (coset p u h.1 _).1.mul_left _]
    simp only [tsum_mul_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro y hy
    exact (traceCharacter_eq_one_iff_mem_dualLattice_div h.1 y).1 (by by_contra h'; exact hy (by simp only [FT, if_neg h', zero_mul]))
  · intro x hx
    obtain ⟨a, ha⟩ := h.2.1 x (left_ne_zero_of_mul hx)
    obtain ⟨c, hc⟩ := red h.1 a
    exact ⟨(Ideal.Quotient.mk _ a, -c), by simp only [ψ, r, hc, ha]; push_cast; field_simp; ring⟩
end Th
end IdelicClassFields
end
end
end ComplementsTheory
