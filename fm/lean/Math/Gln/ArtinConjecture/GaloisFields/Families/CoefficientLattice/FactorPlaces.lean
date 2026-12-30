import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NormalizedDiagonalPreservesLattice
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

lemma norm_int {p : ℕ} [Fact p.Prime] {x : Ql p} (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  let A := (Valued.v : Valuation (Ql p) NNReal).valuationSubring
  have h : IsIntegral A x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  have h2 : x ∈ A := hy ▸ y.2
  have h3 : Valued.v x ≤ 1 := h2
  rw [PadicAlgCl.valuation_def] at h3
  exact_mod_cast h3

lemma norm_p_lt {p : ℕ} [hp : Fact p.Prime] : ‖(p : Ql p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (Ql p)) p, norm_algebraMap', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

variable {B : Base} {D : Datum B}

lemma norm_map_lt {w : RamanujanSelberg.Pl D.K} (σ : w.adicCompletion D.K →+* Ql B.p) (hσ : Continuous σ)
    {x : w.adicCompletion D.K} (hx : Valued.v x < 1) : ‖σ x‖ < 1 := by
  have h := Valued.tendsto_zero_pow_of_v_lt_one hx
  have h2 := ((hσ.tendsto 0).comp h)
  rw [map_zero] at h2
  have h3 : Filter.Tendsto (fun k : ℕ => σ x ^ k) Filter.atTop (nhds 0) := by simpa [Function.comp_def] using h2
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 h3

lemma ind (i : Fac D) : Ind i.res i.1.1 := by
  intro x
  have hmem : ∀ z : 𝓞 D.K, z ∈ i.1.1.asIdeal → ‖i.res z‖ < 1 := by
    intro z hz
    apply norm_map_lt i.2.1 i.2.2
    change Valued.v (algebraMap D.K (i.1.1.adicCompletion D.K) (algebraMap (𝓞 D.K) D.K z)) < 1
    rw [HeightOneSpectrum.algebraMap_adicCompletion]
    simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem _ z).2 hz
  refine ⟨hmem x, fun hx => ?_⟩
  by_contra h
  obtain ⟨y, z, hz, hyz⟩ := i.1.1.isMaximal.exists_inv h
  have h1 := hmem z hz
  have hy : ‖i.res y‖ ≤ 1 := norm_int (y.isIntegral_coe.map i.res.toIntAlgHom)
  have h2 : (1 : Ql B.p) = i.res y * i.res x + i.res z := by
    rw [← map_mul, ← map_add, ← map_one i.res]
    congr 1
    exact_mod_cast hyz.symm
  have h3 : ‖i.res y * i.res x + i.res z‖ < 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h1)
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hy (norm_nonneg _) hx
  rw [← h2, norm_one] at h3
  exact lt_irrefl _ h3

def incl {A C : Fld} (h : A ≤ C) : 𝓞 A →+* 𝓞 C :=
  RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom

lemma mem_asIdeal_iff_incl_mem_of_liesOver {A C : Fld} (h : A ≤ C) {w : RamanujanSelberg.Pl C} {v : RamanujanSelberg.Pl A} (hov : PlaceLiesAbove w v) (x : 𝓞 A) :
    x ∈ v.asIdeal ↔ incl h x ∈ w.asIdeal := by
  obtain ⟨P, _, h1, h2⟩ := hov
  rw [← h1, ← h2, Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap]
  have : algebraMap (𝓞 A) Zb x = algebraMap (𝓞 C) Zb (incl h x) := RingOfIntegers.ext rfl
  rw [this]

lemma emb_unique (j j' : B.E →+* Ql B.p) (h : ∀ x : 𝓞 B.E, ‖j x‖ < 1 ↔ ‖j' x‖ < 1) : j = j' := by
  haveI : Algebra.IsQuadraticExtension ℚ B.E := ⟨B.dE⟩
  let K := Ql B.p
  obtain ⟨c, hc⟩ : ∃ c : B.E ≃ₐ[ℚ] B.E, ∀ x, j' x = j (c x) := by
    let J : B.E →ₐ[ℚ] K := j.toRatAlgHom
    let J' : B.E →ₐ[ℚ] K := j'.toRatAlgHom
    letI : Algebra B.E K := j.toAlgebra
    haveI : IsScalarTower ℚ B.E K := IsScalarTower.of_algebraMap_eq fun q => (J.commutes q).symm
    refine ⟨AlgEquiv.ofBijective _ (Algebra.IsAlgebraic.algHom_bijective (J'.restrictNormal' B.E : B.E →ₐ[ℚ] B.E)),
      fun x => ?_⟩
    exact (AlgHom.restrictNormal_commutes J' B.E x).symm
  by_cases hc1 : ∀ x, c x = x
  · exact RingHom.ext fun x => by rw [hc x, hc1 x]
  exfalso
  have hfix : ∀ y : B.E, c y = y → y ∈ Set.range (algebraMap ℚ B.E) := by
    intro y hy
    apply (IsGalois.mem_range_algebraMap_iff_fixed y).2
    intro g
    have h2 : Nat.card (B.E ≃ₐ[ℚ] B.E) = 2 := by rw [IsGalois.card_aut_eq_finrank, B.dE]
    obtain ⟨a, b, hab, hu⟩ := Nat.card_eq_two_iff.1 h2
    have : ∀ g : B.E ≃ₐ[ℚ] B.E, g = 1 ∨ g = c := by
      intro g
      have hc' : c ≠ 1 := fun e => hc1 fun x => by rw [e]; rfl
      have m : ∀ g, g = a ∨ g = b := fun g => by
        have hg : g ∈ ({a, b} : Set (B.E ≃ₐ[ℚ] B.E)) := by rw [hu]; exact Set.mem_univ g
        simpa using hg
      rcases m g with r | r <;> rcases m 1 with s | s <;> rcases m c with t | t <;> subst_vars <;> simp_all
    rcases this g with rfl | rfl
    · rfl
    · exact hy
  have hcc : ∀ y, c (c y) = y := by
    intro y
    have h2 : Nat.card (B.E ≃ₐ[ℚ] B.E) = 2 := by rw [IsGalois.card_aut_eq_finrank, B.dE]
    have : c ^ 2 = 1 := h2 ▸ pow_card_eq_one'
    exact congrArg (fun f : B.E ≃ₐ[ℚ] B.E => f y) (show c * c = 1 by rw [← pow_two]; exact this)
  let e : RamanujanSelberg.Pl B.E → Prop := fun v => ∀ x ∈ v.asIdeal, ‖j x‖ < 1
  have hall : ∀ v : RamanujanSelberg.Pl B.E, (B.p : 𝓞 B.E) ∈ v.asIdeal → e v := by
    intro v hv x hx
    let y : 𝓞 B.E := RingOfIntegers.mapRingHom c.toRingEquiv.toRingHom x
    obtain ⟨q, hq⟩ := hfix ((x : B.E) * (y : B.E)) (by
      change c ((x : B.E) * c (x : B.E)) = (x : B.E) * c (x : B.E)
      rw [map_mul, hcc, mul_comm])
    have hqi : IsIntegral ℤ q := by
      refine IsIntegral.tower_bot (A := ℚ) (B := B.E) (algebraMap ℚ B.E).injective ?_
      rw [hq]
      exact (RingOfIntegers.isIntegral_coe x).mul (RingOfIntegers.isIntegral_coe y)
    obtain ⟨k, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hqi
    have hk : (k : 𝓞 B.E) = x * y := RingOfIntegers.ext (by simpa using hq)
    have hdvd : (B.p : ℤ) ∣ k := by
      by_contra hn
      obtain ⟨u, u', hu⟩ := ((Nat.prime_iff_prime_int.1 B.fp.out).coprime_iff_not_dvd).2 hn
      have h1 : (1 : 𝓞 B.E) ∈ v.asIdeal := by
        rw [← Int.cast_one, ← hu, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, hk]
        exact add_mem (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hx))
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨r, rfl⟩ := hdvd
    have hlt : ‖j x * j y‖ < 1 := by
      have he : j x * j y = (B.p : Ql B.p) * j ((r : 𝓞 B.E) : B.E) := by
        have := congrArg (fun z : 𝓞 B.E => j (z : B.E)) hk
        simpa using this.symm
      rw [he, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_p_lt
        (norm_int ((RingOfIntegers.isIntegral_coe _).map j.toIntAlgHom))
    have hy : j y = j' x := (hc x).symm
    by_contra hn
    have hn' : ¬ ‖j' (x : B.E)‖ < 1 := fun e => hn ((h x).2 e)
    rw [norm_mul, hy] at hlt
    exact absurd hlt (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 hn) (not_lt.1 hn')))
  obtain ⟨v, v', hne, hv, hv'⟩ := B.spl
  apply hne
  apply HeightOneSpectrum.ext
  have hsup : v.asIdeal ⊔ v'.asIdeal ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx, x', hx', he⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : 𝓞 B.E) ∈ v.asIdeal ⊔ v'.asIdeal)
    have h3 : ‖j (x : B.E) + j (x' : B.E)‖ < 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hall v hv x hx) (hall v' hv' x' hx'))
    have : (x : B.E) + x' = 1 := congrArg (fun z : 𝓞 B.E => (z : B.E)) he
    rw [← map_add, this, map_one, norm_one] at h3
    exact lt_irrefl _ h3
  exact (v.isMaximal.eq_of_le hsup le_sup_left).trans (v'.isMaximal.eq_of_le hsup le_sup_right).symm

lemma up_iff (i : Fac D) : i.Up ↔ Str D i.1.1 := by
  rw [Str, if_pos i.1.2]
  constructor
  · rintro ⟨-, h⟩
    have hp : (B.p : 𝓞 B.E) ∈ (i.1.1.asIdeal.comap (incl D.hEK)) := by
      rw [Ideal.mem_comap, map_natCast]; exact i.1.2
    haveI : (i.1.1.asIdeal.comap (incl D.hEK)).IsPrime := Ideal.comap_isPrime _ _
    let e : RamanujanSelberg.Pl B.E := ⟨i.1.1.asIdeal.comap (incl D.hEK), inferInstance, fun hb => by
      rw [hb, Ideal.mem_bot] at hp
      exact B.fp.out.ne_zero (by exact_mod_cast hp)⟩
    obtain ⟨P, hP, hP2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (R := 𝓞 D.K) i.1.1.asIdeal (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 D.K) Zb)]; exact bot_le)
    refine ⟨e, ⟨P, hP, hP2, ?_⟩, ?_⟩
    · ext x
      rw [Ideal.under_def, Ideal.mem_comap]
      change _ ↔ incl D.hEK x ∈ i.1.1.asIdeal
      rw [← hP2, Ideal.mem_comap]
      have : algebraMap (𝓞 B.E) Zb x = algebraMap (𝓞 D.K) Zb (incl D.hEK x) := RingOfIntegers.ext rfl
      rw [this]
    · intro x
      rw [← h]
      exact ind i (incl D.hEK x)
  · rintro ⟨e, hov, he⟩
    refine ⟨rfl, emb_unique _ _ fun x => ?_⟩
    rw [← he x, mem_asIdeal_iff_incl_mem_of_liesOver D.hEK hov x]
    exact (ind i (incl D.hEK x)).symm

lemma res_injective : Function.Injective (Fac.res (D := D)) := by
  rintro ⟨w, σ⟩ ⟨w', σ'⟩ h
  have hw : w = w' := by
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    ext x
    rw [ind ⟨w, σ⟩ x, ind ⟨w', σ'⟩ x, h]
  subst hw
  congr 1
  apply Subtype.ext
  apply RingHom.ext
  exact congrFun ((HeightOneSpectrum.denseRange_algebraMap (K := D.K) w.1).equalizer σ.2 σ'.2
    (congrArg DFunLike.coe h))

instance finFac : Finite (Fac D) := Finite.of_injective _ res_injective

end ArtinGaloisProofs.NormalizedDiagonalPreservesLattice
