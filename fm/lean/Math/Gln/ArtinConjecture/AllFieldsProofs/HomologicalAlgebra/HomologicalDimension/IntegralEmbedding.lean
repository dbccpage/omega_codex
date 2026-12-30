import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ArtinAllFieldsLemmas.IntegralEmbeddingDimension

open Matrix NumberField IsDedekindDomain

theorem embed_of_bounded {R F G ι : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field F] [Algebra R F] [Group G] [Fintype ι] [DecidableEq ι]
    (hRF : Function.Injective (algebraMap R F))
    (ρ : G →* GL ι F) (hρ : Function.Injective ρ) (k : R) (hk : k ≠ 0)
    (hb : ∀ γ i j, ∃ r : R, algebraMap R F r = algebraMap R F k * (ρ γ).val i j) :
    ∃ f : G →* GL (Fin (Fintype.card ι)) R, Function.Injective f := by
  classical
  let φ : (ι → R) →ₗ[R] (ι → F) := (Algebra.linearMap R F).compLeft ι
  have hφ : Function.Injective φ := by
    intro x y h
    funext i
    exact hRF (congrFun h i)
  let L : Submodule R (ι → R) :=
    { carrier := {x | ∀ γ, ∃ y, φ y = (ρ γ).val *ᵥ φ x}
      zero_mem' := fun γ => ⟨0, by simp⟩
      add_mem' := by
        intro a b ha hb γ
        obtain ⟨y, hy⟩ := ha γ
        obtain ⟨z, hz⟩ := hb γ
        exact ⟨y + z, by rw [map_add, map_add, mulVec_add, hy, hz]⟩
      smul_mem' := by
        intro r a ha γ
        obtain ⟨y, hy⟩ := ha γ
        exact ⟨r • y, by rw [map_smul, map_smul, mulVec_smul, hy]⟩ }
  have hkL : ∀ x : ι → R, k • x ∈ L := by
    intro x γ
    choose r hr using fun i j => hb γ i j
    refine ⟨Matrix.of r *ᵥ x, ?_⟩
    funext i
    simp only [φ, LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply,
      mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, hr]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hstab : ∀ (γ : G) (x : L), ∃ y : L, φ y = (ρ γ).val *ᵥ φ x := by
    intro γ x
    obtain ⟨y, hy⟩ := x.2 γ
    refine ⟨⟨y, fun δ => ?_⟩, hy⟩
    obtain ⟨z, hz⟩ := x.2 (δ * γ)
    exact ⟨z, by rw [hz, hy, mulVec_mulVec, ← Units.val_mul, ← map_mul]⟩
  choose T hT using hstab
  have hφL : Function.Injective fun x : L => φ x := fun a b h => Subtype.ext (hφ h)
  let Tl : G → Module.End R L := fun γ =>
    { toFun := T γ
      map_add' := fun a b => hφL (by
        simp only [Submodule.coe_add, map_add, hT, mulVec_add])
      map_smul' := fun r a => hφL (by
        simp only [Submodule.coe_smul, map_smul, hT, mulVec_smul, RingHom.id_apply]) }
  let Th : G →* Module.End R L :=
    { toFun := Tl
      map_one' := LinearMap.ext fun a => hφL (by
        change φ (T 1 a) = φ a
        rw [hT, map_one, Units.val_one, one_mulVec])
      map_mul' := fun γ δ => LinearMap.ext fun a => hφL (by
        change φ (T (γ * δ) a) = φ (T γ (T δ a))
        rw [hT, hT, hT, map_mul, Units.val_mul, mulVec_mulVec]) }
  have hTh : Function.Injective Th := by
    intro γ δ h
    apply hρ
    apply Units.ext
    ext i j
    have h1 : T γ ⟨_, hkL (Pi.single j 1)⟩ = T δ ⟨_, hkL (Pi.single j 1)⟩ :=
      LinearMap.congr_fun h _
    have h2 := congrArg (fun x : L => φ x i) h1
    simp only [hT] at h2
    have e : φ (k • Pi.single j 1) = Pi.single j (algebraMap R F k) := by
      funext l
      simp only [φ, LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp
    simp only [e, mulVec, dotProduct_single] at h2
    exact mul_right_cancel₀ ((map_ne_zero_iff _ hRF).2 hk) h2
  have hrank : Module.finrank R L = Fintype.card ι := by
    apply le_antisymm
    · simpa using L.finrank_le
    · have hinj : Function.Injective
          ((LinearMap.lsmul R (ι → R) k).codRestrict L hkL) := by
        intro a b h
        have h3 : k • a = k • b := congrArg Subtype.val h
        exact smul_right_injective (ι → R) hk h3
      simpa using LinearMap.finrank_le_finrank_of_injective hinj
  let b : Module.Basis (Fin (Fintype.card ι)) R L :=
    (Module.finBasis R L).reindex (finCongr hrank)
  let e := algEquivMatrix b
  refine ⟨((e.toMulEquiv.toMonoidHom).comp Th).toHomUnits, ?_⟩
  intro γ δ h
  have h' : e (Th γ) = e (Th δ) := congrArg Units.val h
  exact hTh (e.injective h')

theorem isPrincipal_away (a : ℤ) : IsPrincipalIdealRing (Localization.Away a) := by
  refine ⟨fun I => ?_⟩
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (I.comap (algebraMap ℤ (Localization.Away a)))
  refine ⟨⟨algebraMap ℤ (Localization.Away a) g, ?_⟩⟩
  conv_lhs => rw [← IsLocalization.map_under (Submonoid.powers a) (Localization.Away a) I]
  rw [Ideal.under_def, hg]
  simp [Ideal.submodule_span_eq, Ideal.map_span]

theorem charPrime {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  have := v.isPrime
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 K ⧸ v.asIdeal)
  refine ⟨p, CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) p, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]

theorem exists_level {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ n : ℕ, n ≠ 0 ∧ n.primeFactors.card ≤ S.card ∧ ∀ v ∈ S, (n : 𝓞 K) ∈ v.asIdeal := by
  classical
  choose p hp hpv using fun v : HeightOneSpectrum (𝓞 K) => charPrime v
  have h0 : ∏ q ∈ S.image p, q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hq
    exact (hp v).ne_zero
  refine ⟨∏ q ∈ S.image p, q, h0, ?_, fun v hv => ?_⟩
  · rw [Nat.primeFactors_prod]
    · exact Finset.card_image_le
    · intro q hq
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hq
      exact hp v
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_image_of_mem p hv), Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ (hpv v)

theorem clear_away {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (hnS : ∀ v ∈ S, (n : 𝓞 K) ∈ v.asIdeal)
    (x : K) (hx : ∀ v ∉ S, v.valuation K x ≤ 1) :
    ∃ m : ℕ, IsIntegral ℤ ((n : K) ^ m * x) := by
  classical
  have hs : ∀ v ∈ S, ∃ m : ℕ, ∀ l ≥ m, v.valuation K ((n : K) ^ l * x) ≤ 1 := by
    intro v hv
    have hlt : v.valuation K (n : K) < 1 := by
      simpa using (v.valuation_lt_one_iff_mem (K := K) (n : 𝓞 K)).2 (hnS v hv)
    by_cases hx0 : x = 0
    · exact ⟨0, fun l _ => by simp [hx0]⟩
    have hx1 : v.valuation K x ≠ 0 := by simp [hx0]
    obtain ⟨m, hm⟩ := exists_pow_lt₀ hlt (Units.mk0 _ (inv_ne_zero hx1))
    refine ⟨m, fun l hl => ?_⟩
    rw [map_mul, map_pow]
    have h2 : v.valuation K (n : K) ^ l ≤ (v.valuation K x)⁻¹ :=
      (pow_le_pow_right_of_le_one' hlt.le hl).trans hm.le
    calc _ ≤ (v.valuation K x)⁻¹ * v.valuation K x := mul_le_mul_left h2 _
      _ = 1 := inv_mul_cancel₀ hx1
  choose m hm using hs
  let M := S.attach.sup fun v => m v.1 v.2
  refine ⟨M, ?_⟩
  suffices h : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K ((n : K) ^ M * x) ≤ 1 by
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((n : K) ^ M * x) h
    rw [← hy]
    exact RingOfIntegers.isIntegral_coe y
  intro v
  by_cases hv : v ∈ S
  · exact hm v hv M (Finset.le_sup (f := fun v : S => m v.1 v.2) (Finset.mem_attach S ⟨v, hv⟩))
  · have hn1 : v.valuation K (n : K) ≤ 1 := by
      simpa using v.valuation_le_one (K := K) (n : 𝓞 K)
    rw [map_mul, map_pow]
    exact mul_le_one' (pow_le_one' hn1 M) (hx v hv)

theorem repr_integral {K : Type} [Field K] [NumberField K] (x : K) (hx : IsIntegral ℤ x)
    (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    ∃ z : ℤ, (integralBasis K).repr x i = (z : ℚ) := by
  refine ⟨(RingOfIntegers.basis K).repr ⟨x, hx⟩ i, ?_⟩
  exact integralBasis_repr_apply K ⟨x, hx⟩ i

end ArtinAllFieldsLemmas.IntegralEmbeddingDimension

namespace ArtinAllFieldsProofs.Dim

open Matrix NumberField IsDedekindDomain ArtinAllFieldsLemmas.IntegralEmbeddingDimension

theorem arithEmbed_holds : ArtinAllFieldsProofs.Dim.ArithEmbed := by
  classical
  intro N K _ _ S Γ hΓ
  obtain ⟨c, hc⟩ := hΓ
  obtain ⟨n, hn0, hncard, hnS⟩ := exists_level S
  refine ⟨n, hn0, hncard, ?_⟩
  let R := Localization.Away (n : ℤ)
  have hnZ : (n : ℤ) ≠ 0 := by exact_mod_cast hn0
  have : IsDomain R := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hnZ)
  have : IsPrincipalIdealRing R := isPrincipal_away _
  have hu : IsUnit (algebraMap ℤ ℚ (n : ℤ)) := by
    rw [isUnit_iff_ne_zero]
    simpa using hn0
  let algR : Algebra R ℚ := (IsLocalization.Away.lift (n : ℤ) hu).toAlgebra
  have hcomp : ∀ z : ℤ, algebraMap R ℚ (algebraMap ℤ R z) = (z : ℚ) := fun z => by
    rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift_eq]
    rfl
  have hinj : Function.Injective (algebraMap R ℚ) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (n : ℤ)) r
    have h2 := congrArg (algebraMap R ℚ) (IsLocalization.mk'_spec R a s)
    rw [map_mul, hr, zero_mul, hcomp] at h2
    have ha : a = 0 := by exact_mod_cast h2.symm
    rw [ha, IsLocalization.mk'_zero]
  let b := integralBasis K
  let J := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let Φ : Matrix (Fin N) (Fin N) K →+* Matrix (Fin N × J) (Fin N × J) ℚ :=
    (Matrix.compRingEquiv (Fin N) J ℚ).toRingHom.comp
      ((Algebra.leftMulMatrix b).toRingHom.mapMatrix)
  have hΦ : Function.Injective Φ := (Matrix.compRingEquiv (Fin N) J ℚ).injective.comp
    (Matrix.map_injective (Algebra.leftMulMatrix_injective b))
  let ρ : Γ →* GL (Fin N × J) ℚ := (Units.map (Φ : _ →* _)).comp Γ.subtype
  have hρ : Function.Injective ρ := (Units.map_injective hΦ).comp Subtype.coe_injective
  have halg : IsAlgebraic ℤ ((c : K)⁻¹) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨q, hq, hqi⟩ := halg.exists_integral_multiple
  have hk : algebraMap ℤ R q ≠ 0 := by
    intro h
    have h2 := congrArg (algebraMap R ℚ) h
    rw [hcomp, map_zero] at h2
    exact hq (by exact_mod_cast h2)
  have hb : ∀ γ i j, ∃ r : R,
      algebraMap R ℚ r = algebraMap R ℚ (algebraMap ℤ R q) * (ρ γ).val i j := by
    rintro γ ⟨i, a⟩ ⟨j, a'⟩
    obtain ⟨m, hm⟩ := clear_away S n hnS ((c : K) * γ.1.val i j)
      (fun v hv => hc γ.1 γ.2 v hv i j)
    have hbi : IsIntegral ℤ (b a') := by
      rw [integralBasis_apply]
      exact RingOfIntegers.isIntegral_coe _
    obtain ⟨z, hz⟩ := repr_integral _ ((hqi.mul hm).mul hbi) a
    have he : (q • (c : K)⁻¹) * ((n : K) ^ m * ((c : K) * γ.1.val i j)) * b a' =
        ((q : ℚ) * (n : ℚ) ^ m) • (γ.1.val i j * b a') := by
      rw [zsmul_eq_mul, Algebra.smul_def, map_mul, map_pow, map_intCast, map_natCast]
      have hc0 : (c : K) ≠ 0 := c.ne_zero
      field_simp
    rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul] at hz
    have hval : (ρ γ).val (i, a) (j, a') = b.repr (γ.1.val i j * b a') a :=
      Algebra.leftMulMatrix_eq_repr_mul b _ a a'
    refine ⟨algebraMap ℤ R z * IsLocalization.Away.invSelf (n : ℤ) ^ m, ?_⟩
    have hi : (n : ℚ) * algebraMap R ℚ (IsLocalization.Away.invSelf (n : ℤ)) = 1 := by
      have h := congrArg (algebraMap R ℚ) (IsLocalization.Away.mul_invSelf (S := R) (n : ℤ))
      rwa [map_mul, hcomp, map_one, Int.cast_natCast] at h
    rw [map_mul, map_pow, hcomp, hcomp, hval, ← hz]
    calc _ = (q : ℚ) * b.repr (γ.1.val i j * b a') a *
          ((n : ℚ) * algebraMap R ℚ (IsLocalization.Away.invSelf (n : ℤ))) ^ m := by ring
      _ = _ := by rw [hi, one_pow, mul_one]
  have hcard : Fintype.card (Fin N × J) = N * Module.finrank ℚ K := by
    rw [Fintype.card_prod, Fintype.card_fin, Module.finrank_eq_card_basis b]
  rw [← hcard]
  exact embed_of_bounded hinj ρ hρ _ hk hb

end ArtinAllFieldsProofs.Dim
