import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Frobenius
import Gln.ForMathlib.Compatibility.Lemmas
open scoped NumberField Pointwise
open IsDedekindDomain
noncomputable section
namespace ArtinSoluble.FrobeniusInertiaGalois₂

lemma kummer_eq {P : Ideal AlgebraicIntegers₃} [hP : P.IsPrime] {r : ℕ} (hr : (r : AlgebraicIntegers₃) ∉ P) {y y' : AlgebraicIntegers₃}
    (hy : y ∉ P) (h : y' ^ r = y ^ r) (hd : y' - y ∈ P) : y' = y := by
  by_contra hne
  have h1 := geom_sum₂_mul y' y r
  rw [h, sub_self, mul_eq_zero, or_iff_left (sub_ne_zero.2 hne)] at h1
  have h2 := congrArg (Ideal.Quotient.mk P) h1
  rw [RingHom.map_geom_sum₂, Ideal.Quotient.eq.2 hd, geom_sum₂_self, map_zero, ← map_natCast
    (Ideal.Quotient.mk P), ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h2
  rcases hP.mem_or_mem h2 with h | h
  · exact hr h
  · exact hy (hP.mem_of_pow_mem _ h)

lemma inertia_smul_rootOfUnity₂ {P : Ideal AlgebraicIntegers₃} [hP : P.IsPrime] {r : ℕ} (hr : (r : AlgebraicIntegers₃) ∉ P) {z : AlgebraicIntegers₃}
    (hz : z ^ r = 1) {g : G} (hg : g ∈ Ine P) : g • z = z := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  refine kummer_eq hr (fun h => hP.ne_top ?_) (by rw [← smul_pow', hz, smul_one]) (hg z)
  rw [Ideal.eq_top_iff_one, ← hz]; exact P.pow_mem_of_mem h _ (Nat.pos_of_ne_zero hr0)

lemma dvd_ord {k N : Fld} [NumberField k] [FiniteDimensional ℚ N] (hN : GalOver k N)
    {P : Ideal AlgebraicIntegers₃} [P.IsMaximal] (hI : Ine P ⊓ Gal k ≤ Gal N) {r : ℕ} (u : kˣ) {y : Qb}
    (hyN : y ∈ N) (hy : y ^ r = ((u : k) : Qb)) : (r : ℤ) ∣ ord (placeUnder₆ k P) u := by
  let N' : IntermediateField k Qb := IntermediateField.extendScalars hN.1
  have : IsGalois k Qb := IsGalois.tower_top_of_isGalois ℚ k Qb
  have hres : ∀ s : Qb ≃ₐ[k] Qb, s.restrictScalars ℚ ∈ Gal k := fun s =>
    mem_Gal.2 fun x hx => s.commutes ⟨x, hx⟩
  have : IsGalois k N' := by
    rw [← InfiniteGalois.normal_iff_isGalois]
    refine ⟨fun n hn s => ?_⟩
    rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
    exact mem_Gal.1 (hN.2 _ (hres s) (n.restrictScalars ℚ) (mem_Gal.2 hn))
  have : FiniteDimensional ℚ N' := ‹FiniteDimensional ℚ N›
  have : NumberField N' := NumberField.mk
  let Q : Ideal (𝓞 N') := P.under (𝓞 N')
  have : Q.IsMaximal := Ideal.IsMaximal.under _ P
  have : Q.LiesOver (P.under (𝓞 k)) := ⟨by
    simp only [Q, Ideal.under_under]⟩
  have hQ : Q.inertia (N' ≃ₐ[k] N') = ⊥ := by
    rw [eq_bot_iff]
    intro s hs
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := N') Qb s
    have hc : ∀ x : N', ((AlgEquiv.restrictNormalHom N' g x : N') : Qb) = g x := fun x =>
      AlgEquiv.restrictNormal_commutes g N' x
    obtain ⟨h, hh, hi⟩ := exists_mul_mem_inertia₃ N P (g.restrictScalars ℚ) (fun a => by
      have := hs a
      have e : (g.restrictScalars ℚ) • algebraMap (𝓞 N) AlgebraicIntegers₃ a - algebraMap (𝓞 N) AlgebraicIntegers₃ a =
          algebraMap (𝓞 N') AlgebraicIntegers₃ (AlgEquiv.restrictNormalHom N' g • (show 𝓞 N' from a) - (show 𝓞 N' from a)) := by
        rw [map_sub]; congr 1
        exact NumberField.RingOfIntegers.ext (hc _).symm
      rw [e]; exact this)
    have h1 := hI ⟨hi, (Gal k).mul_mem (hres g) (Gal_anti hN.1 hh)⟩
    have h2 : g.restrictScalars ℚ ∈ Gal N := by simpa using mul_mem h1 (inv_mem hh)
    rw [Subgroup.mem_bot]
    ext x
    rw [hc]; exact mem_Gal.1 h2 x x.2
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  have he := Ideal.card_inertia_eq_ramificationIdxIn (G := N' ≃ₐ[k] N') (P.under (𝓞 k)) Q
  rw [hQ, Subgroup.card_bot, Ideal.ramificationIdxIn_eq_ramificationIdx _ Q (N' ≃ₐ[k] N'),
    ← Ideal.ramificationIdx'_eq_ramificationIdx (P.under (𝓞 k)) Q (under_ne_bot k P)] at he
  let w : HeightOneSpectrum (𝓞 N') := ⟨Q, inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (NumberField.RingOfIntegers.not_isField _)⟩
  have : w.asIdeal.LiesOver (placeUnder₆ k P).asIdeal := ‹Q.LiesOver (P.under (𝓞 k))›
  have hv := HeightOneSpectrum.valuation_liesOver N' (placeUnder₆ k P) w (u : k)
  have e : algebraMap k N' u = (⟨y, hyN⟩ : N') ^ r := Subtype.ext hy.symm
  change _ ^ (P.under (𝓞 k)).ramificationIdx' Q = _ at hv
  rw [← he, pow_one, e, map_pow] at hv
  rw [ord, hv, WithZero.log_pow, dvd_neg, nsmul_eq_mul]
  exact dvd_mul_right _ _


lemma exists_conj (φ : Qb →+* ℂ) : ∃ c : G, ∀ x, φ (c x) = (starRingEnd ℂ) (φ x) := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => by simp
  let ψ : Qb →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp φ).toRatAlgHom
  exact ⟨ψ.restrictNormal' Qb, fun x => ψ.restrictNormal_commutes Qb x⟩

lemma exists_ext (k : Fld) (ψ : k →+* ℂ) : ∃ φ : Qb →+* ℂ, ∀ x : k, φ x = ψ x := by
  let _ : Algebra k ℂ := ψ.toAlgebra
  have : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let φ : Qb →ₐ[k] ℂ := IsAlgClosed.lift
  exact ⟨φ.toRingHom, fun x => φ.commutes x⟩

lemma exists_normal (N : Fld) [FiniteDimensional ℚ N] :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ N ≤ N' ∧ ∀ g : G, ∀ h ∈ Gal N', g * h * g⁻¹ ∈ Gal N' := by
  refine ⟨IntermediateField.normalClosure ℚ N Qb, inferInstance,
    IntermediateField.le_normalClosure N, fun g h hh => ?_⟩
  have : IsGalois ℚ (IntermediateField.normalClosure ℚ N Qb) :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := normalClosure.normal ℚ N Qb }
  exact ((InfiniteGalois.normal_iff_isGalois _).2 this).conj_mem h hh g

lemma Gal_sup (k k' : Fld) : Gal (k ⊔ k') = Gal k ⊓ Gal k' := IntermediateField.fixingSubgroup_sup

lemma fd_adjoin (y : Qb) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)

lemma mem_Gal_adjoin {y : Qb} {g : G} : g ∈ Gal (IntermediateField.adjoin ℚ {y}) ↔ g y = y := by
  refine ⟨fun h => mem_Gal.1 h y (IntermediateField.mem_adjoin_simple_self ℚ y), fun h => ?_⟩
  have : IntermediateField.adjoin ℚ {y} ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le_of_mem (H := MulAction.stabilizer G y) h) hf
  exact (IntermediateField.le_iff_le _ _).1 this (Subgroup.mem_zpowers g)

lemma exists_places (k : Fld) [NumberField k] (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 k)), ∀ v, v ∈ S ↔ ∃ p ∈ B, (p : 𝓞 k) ∈ v.asIdeal := by
  have : {v : HeightOneSpectrum (𝓞 k) | ∃ p ∈ B, (p : 𝓞 k) ∈ v.asIdeal}.Finite := by
    refine (B.finite_toSet.biUnion fun p hp => Ideal.finite_factors
      (I := Ideal.span {(p : 𝓞 k)}) (by simpa using (hB p hp).ne_zero)).subset ?_
    rintro v ⟨p, hp, h⟩
    simp only [Set.mem_iUnion]
    exact ⟨p, hp, Ideal.dvd_span_singleton.2 h⟩
  exact ⟨this.toFinset, fun v => by simp⟩

lemma prime_unique {R : Type} [CommRing R] {P : Ideal R} (hP : P ≠ ⊤) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (h1 : (p : R) ∈ P) (h2 : (q : R) ∈ P) : p = q := by
  by_contra h
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := R) ((Nat.coprime_primes hp hq).2 h)
  exact hP ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h2)))

lemma exists_prime_mem {P : Ideal AlgebraicIntegers₃} [hP : P.IsPrime] {n : ℕ} (hn : n ≠ 0) (h : (n : AlgebraicIntegers₃) ∈ P) :
    ∃ p ∈ n.primeFactors, (p : AlgebraicIntegers₃) ∈ P := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => exact (hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h))).elim
  | prime p hp => exact ⟨p, by simp [hp, hp.ne_zero], h⟩
  | mul a b ha hb =>
    have := mul_ne_zero_iff.1 hn
    rw [Nat.cast_mul] at h
    rw [Nat.primeFactors_mul this.1 this.2]
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨p, h1, h2⟩ := ha this.1 h; exact ⟨p, Finset.mem_union_left _ h1, h2⟩
    · obtain ⟨p, h1, h2⟩ := hb this.2 h; exact ⟨p, Finset.mem_union_right _ h1, h2⟩

lemma exists_prime_under (P : Ideal AlgebraicIntegers₃) [hP : P.IsMaximal] : ∃ p : ℕ, p.Prime ∧ (p : AlgebraicIntegers₃) ∈ P := by
  have := nf ⊥
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (under_ne_bot ⊥ P)
  obtain ⟨n, hn, hd⟩ := exists_nat_dvd (algebraMap _ AlgebraicIntegers₃ x) (fun h => hx0 (by
    apply NumberField.RingOfIntegers.ext
    have := congrArg (fun y : AlgebraicIntegers₃ => (y : Qb)) h
    exact Subtype.ext this))
  obtain ⟨p, h1, h2⟩ := exists_prime_mem hn (P.mem_of_dvd hd hx)
  exact ⟨p, Nat.prime_of_mem_primeFactors h1, h2⟩

variable {k k' N : Fld} {P P' : Ideal AlgebraicIntegers₃}
noncomputable def cyclotomicSubfield₂ (n : ℕ) : Fld := IntermediateField.adjoin ℚ {z : Qb | z ^ n = 1}
def Off (B : Finset ℕ) (P : Ideal AlgebraicIntegers₃) : Prop := ∀ p ∈ B, p.Prime → (p : AlgebraicIntegers₃) ∉ P
lemma mem_Gal_sup {g : G} : g ∈ Gal (k ⊔ k') ↔ g ∈ Gal k ∧ g ∈ Gal k' := by rw [Gal_sup]; rfl
lemma mem_Dec_smul {g x : G} : x ∈ Dec (g • P) ↔ g⁻¹ * x * g ∈ Dec P := by
  simp only [mem_Dec, mul_smul, inv_smul_eq_iff]
lemma mem_Ine_smul {g x : G} : x ∈ Ine (g • P) ↔ g⁻¹ * x * g ∈ Ine P := by
  simp only [mem_Ine, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul]
  exact ⟨fun h y => by simpa using h (g • y), fun h y => by simpa using h (g⁻¹ • y)⟩
theorem notMem_of_coprime {S : Type*} [CommRing S] {P : Ideal S} (hP : P ≠ ⊤) {p n : ℕ}
    (hp : (p : S) ∈ P) (h : Nat.Coprime p n) : (n : S) ∉ P := fun hn => by
  obtain ⟨a, b, hab⟩ := Nat.Coprime.cast (R := S) h
  exact hP ((Ideal.eq_top_iff_one _).mpr
    (hab ▸ P.add_mem (P.mul_mem_left _ hp) (P.mul_mem_left _ hn)))
lemma Gal_bot (g : G) : g ∈ Gal ⊥ := by simp [Gal]
lemma bot_int (a : 𝓞 (⊥ : Fld)) : ∃ n : ℤ, a = n := by
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 (a : (⊥ : Fld)).2
  have hi : IsIntegral ℤ x := by
    rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ Qb).injective, hx]
    exact (algebraMap (𝓞 (⊥ : Fld)) AlgebraicIntegers₃ a).2
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨n, NumberField.RingOfIntegers.ext (Subtype.ext (by simpa using hx.symm))⟩
lemma int_mem {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (h : (p : AlgebraicIntegers₃) ∈ P) (n : ℤ) :
    (n : AlgebraicIntegers₃) ∈ P ↔ (p : ℤ) ∣ n := by
  refine ⟨fun hn => by_contra fun hd => hP.ne_top ?_, fun ⟨c, e⟩ => by
    rw [e]; push_cast; exact P.mul_mem_right _ h⟩
  obtain ⟨a, b, e⟩ := ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hd).map
    (Int.castRingHom AlgebraicIntegers₃)
  rw [Ideal.eq_top_iff_one, ← e]
  exact P.add_mem (P.mul_mem_left _ (by simpa using h)) (P.mul_mem_left _ hn)
lemma under_bot {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (h : (p : AlgebraicIntegers₃) ∈ P) (n : ℤ) :
    (n : 𝓞 (⊥ : Fld)) ∈ P.under (𝓞 (⊥ : Fld)) ↔ (p : ℤ) ∣ n := by
  rw [← int_mem hp hP h]; simp [Ideal.under, Ideal.mem_comap]
lemma same_bot {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (hP' : P'.IsMaximal) (h : (p : AlgebraicIntegers₃) ∈ P)
    (h' : (p : AlgebraicIntegers₃) ∈ P') : ∃ g : G, P' = g • P := by
  obtain ⟨g, -, e⟩ := trans_primes ⊥ P P' (Ideal.ext fun a => by
    obtain ⟨n, rfl⟩ := bot_int a; rw [under_bot hp hP h, under_bot hp hP' h'])
  exact ⟨g, e⟩
lemma card_bot {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (h : (p : AlgebraicIntegers₃) ∈ P) :
    Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) = p := by
  let f : ℤ →+* 𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld)) := Int.castRingHom _
  have hs : Function.Surjective f := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, rfl⟩ := bot_int a; exact ⟨n, by simp [f]⟩
  have hk : Ideal.span {(p : ℤ)} = RingHom.ker f := Ideal.ext fun n => by
    rw [Ideal.mem_span_singleton, ← under_bot hp hP h, RingHom.mem_ker,
      ← Ideal.Quotient.eq_zero_iff_mem]; simp [f]
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, ← hk,
    Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
lemma mem_Gal_cyc {n : ℕ} {g : G} : g ∈ Gal (cyclotomicSubfield₂ n) ↔ ∀ z : Qb, z ^ n = 1 → g z = z := by
  refine ⟨fun h z hz => mem_Gal.1 h z (IntermediateField.subset_adjoin _ _ hz), fun h => ?_⟩
  have : cyclotomicSubfield₂ n ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [cyclotomicSubfield₂, IntermediateField.adjoin_le_iff]
    intro z hz
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le (H := MulAction.stabilizer G z)).2 (h z hz) hf
  exact mem_Gal.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (this hx) g
    (Subgroup.mem_zpowers g)
lemma fd_cyc {n : ℕ} (hn : 0 < n) : FiniteDimensional ℚ (cyclotomicSubfield₂ n) := by
  classical
  have : Finite {z : Qb | z ^ n = 1} := by
    refine Set.Finite.subset (Polynomial.nthRoots n (1 : Qb)).toFinset.finite_toSet fun z hz => ?_
    simpa [Polynomial.mem_nthRoots hn] using hz
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

end ArtinSoluble.FrobeniusInertiaGalois₂
