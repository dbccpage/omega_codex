import Gln.ArtinConjecture.GaloisFields.Adeles.RingAutomorphisms.Idempotents
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.AdelicPlacePermutation
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} {D : Datum B}

theorem finiteComponent_algebraMap (u : RamanujanSelberg.Pl D.K) (k : D.K) :
    cf D u (algebraMap D.K (AdeleRing (𝓞 D.K) D.K) k) = (k : u.adicCompletion D.K) := rfl

theorem a_emb_coe {gK : D.K →+* D.K} (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K)
    (halg : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gK x)) (w : RamanujanSelberg.Pl D.K) (k : D.K) :
    a (emb D w (k : w.adicCompletion D.K)) = a (emb D w 1) * algebraMap D.K _ (gK k) := by
  rw [← halg, ← map_mul, emb_mul_adele, one_mul, finiteComponent_algebraMap]

theorem pow_tendsto {w : RamanujanSelberg.Pl D.K} {x : 𝓞 D.K} (hx : x ∈ w.asIdeal) :
    Tendsto (fun n : ℕ => (((x : D.K)) : w.adicCompletion D.K) ^ n) atTop (𝓝 0) := by
  refine Valued.tendsto_zero_pow_of_v_lt_one ?_
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact (w.valuation_lt_one_iff_mem x).2 hx

theorem a_idem {g : DworkFamily.St.AbsGaloisRat} {gK : D.K →+* D.K} (hg : GalK D g)
    (hgK : ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb))
    (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K) (hc : Continuous a)
    (halg : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gK x)) {w w' : RamanujanSelberg.Pl D.K} (h : MapsPlaceTo₅ D g w w') :
    a (emb D w 1) = emb D w' 1 := by
  have ht : ∀ x ∈ w.asIdeal, Tendsto (fun n : ℕ => a (emb D w 1) * algebraMap D.K (AdeleRing (𝓞 D.K) D.K)
      (gK ((x : 𝓞 D.K) : D.K) ^ n)) atTop (𝓝 0) := by
    intro x hx
    have h1 := ((hc.comp (emb_cont D w)).tendsto 0).comp (pow_tendsto hx)
    simp only [Function.comp_def, emb_zero, map_zero] at h1
    refine h1.congr fun n => ?_
    rw [← map_pow gK, ← a_emb_coe a halg]
    congr 2
    exact (map_pow (algebraMap D.K (w.adicCompletion D.K)) _ n).symm
  rcases image_idem D a w with ⟨u, hu⟩ | ⟨v, hv⟩
  · suffices u = w' by rw [hu, this]
    have hsub : w'.asIdeal ≤ u.asIdeal := by
      intro y hy
      have hx := (ArtinGaloisProofs.f7_71.mv_iff hg h y).1 hy
      have h1 := ((continuous_finiteComponent₃ D u).tendsto 0).comp (ht _ hx)
      rw [← coe_galois_ringOfIntegers hg hgK, RingEquiv.apply_symm_apply, map_zero] at h1
      simp only [Function.comp_def, map_mul, hu, cf_emb_self, one_mul, map_pow, finiteComponent_algebraMap] at h1
      have h0 : {z : u.adicCompletion D.K | Valued.v z < 1} ∈ 𝓝 (0 : u.adicCompletion D.K) :=
        Valued.mem_nhds_zero.2 ⟨1, fun z hz => by simpa using hz⟩
      obtain ⟨n, hn⟩ := (h1.eventually h0).exists
      simp only [Set.mem_setOf_eq, map_pow, HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hn
      refine (u.valuation_lt_one_iff_mem (K := D.K) y).1 ?_
      by_contra hy1
      rw [le_antisymm (u.valuation_le_one y) (not_lt.1 hy1), one_pow] at hn
      exact lt_irrefl _ hn
    exact HeightOneSpectrum.ext (((w'.isMaximal).eq_of_le u.isPrime.ne_top hsub).symm)
  · exfalso
    have hN : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 D.K) ∈ w.asIdeal := Ideal.absNorm_mem w.asIdeal
    have h1 := ((InfinitePlace.Completion.isometry_extensionEmbedding v).continuous.comp (ci_cont D v)).tendsto 0 |>.comp
      (ht _ hN)
    simp only [Function.comp_def, map_mul, hv, infiniteComponent_infinitePlaceIdempotent, Pi.single_eq_same, map_one, one_mul, map_pow, map_natCast,
      map_zero] at h1
    rw [tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, Complex.norm_natCast] at h1
    have h2 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have h3 : Ideal.absNorm w.asIdeal < 1 := by exact_mod_cast h1
    omega

theorem adPerm_aux {g : DworkFamily.St.AbsGaloisRat} {gK : D.K →+* D.K} {Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D}
    {a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K} (hg : GalK D g) (ha : IsGamA D g gK Ah a)
    {w w' : RamanujanSelberg.Pl D.K} (h : MapsPlaceTo₅ D g w w') : Fac D a w w' := by
  obtain ⟨hgK, hc, halg, -⟩ := ha
  have hE := a_idem hg hgK a hc halg h
  let e : w.adicCompletion D.K →+* w'.adicCompletion D.K :=
    { toFun := fun x => cf D w' (a (emb D w x))
      map_one' := by rw [hE, cf_emb_self]
      map_mul' := fun x y => by rw [emb_mul, map_mul, map_mul]
      map_zero' := by rw [emb_zero, map_zero, map_zero]
      map_add' := fun x y => by rw [emb_add, map_add, map_add] }
  have he : ∀ x, a (emb D w x) = emb D w' (e x) := by
    intro x
    calc a (emb D w x) = a (emb D w 1 * emb D w x) := by rw [← emb_mul, one_mul]
      _ = emb D w' 1 * a (emb D w x) := by rw [map_mul, hE]
      _ = _ := by rw [emb_mul_adele, one_mul]; rfl
  have hs : Function.Surjective e := by
    intro y
    refine ⟨cf D w (a.symm (emb D w' y)), ?_⟩
    show cf D w' (a (emb D w _)) = y
    rw [← one_mul (cf D w (a.symm (emb D w' y))), ← emb_mul_adele, map_mul, hE, RingEquiv.apply_symm_apply, ← emb_mul,
      one_mul, cf_emb_self]
  have hec : Continuous e := (continuous_finiteComponent₃ D w').comp (hc.comp (emb_cont D w))
  have hek : ∀ k : D.K, e (k : w.adicCompletion D.K) = (gK k : w'.adicCompletion D.K) := by
    intro k
    show cf D w' (a (emb D w _)) = _
    rw [a_emb_coe a halg, hE, map_mul, cf_emb_self, one_mul, finiteComponent_algebraMap]
  refine ⟨RingEquiv.ofBijective e ⟨e.injective, hs⟩, fun x => ?_, fun x => he x⟩
  show Valued.v (e x) = Valued.v x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have n1 : {y : w.adicCompletion D.K | Valued.v y = Valued.v x} ∈ 𝓝 x :=
    Valued.locally_const (by simpa using hx)
  have n2 : {y : w.adicCompletion D.K | Valued.v (e y) = Valued.v (e x)} ∈ 𝓝 x :=
    hec.continuousAt.preimage_mem_nhds (Valued.locally_const (by simpa using hx))
  obtain ⟨_, ⟨hy1, hy2⟩, k, rfl⟩ := mem_closure_iff_nhds.1
    (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 D.K) D.K w x) _ (inter_mem n1 n2)
  change Valued.v ((k : w.adicCompletion D.K)) = _ at hy1
  change Valued.v (e (k : w.adicCompletion D.K)) = _ at hy2
  rw [← hy1, ← hy2, hek, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation', val_eq hg hgK h]

end ArtinGaloisProofs.AdelicPlacePermutation

theorem ArtinGalois.HarmonicFormComparison.adPerm_holds : ArtinGalois.HarmonicFormComparison.AdPerm := by
  unfold ArtinGalois.HarmonicFormComparison.AdPerm
  intro B D g gK Ah a hg ha w w' h
  exact ArtinGaloisProofs.AdelicPlacePermutation.adPerm_aux hg ha h
