import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.SatakeUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GaloisAction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.AdelicPlacePermutation
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B)

def emb (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) : AdeleRing (𝓞 D.K) D.K :=
  (0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl D.K => u.adicCompletionIntegers D.K) w x)

def cf (u : RamanujanSelberg.Pl D.K) : AdeleRing (𝓞 D.K) D.K →+* u.adicCompletion D.K where
  toFun z := z.2 u
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def ci (v : InfinitePlace D.K) : AdeleRing (𝓞 D.K) D.K →+* v.Completion where
  toFun z := z.1 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_finiteComponent₃ (u : RamanujanSelberg.Pl D.K) : Continuous (cf D u) :=
  (RestrictedProduct.continuous_eval u).comp continuous_snd

theorem ci_cont (v : InfinitePlace D.K) : Continuous (ci D v) :=
  (continuous_apply v).comp continuous_fst

theorem adele_ext {z z' : AdeleRing (𝓞 D.K) D.K} (h1 : ∀ v, ci D v z = ci D v z') (h2 : ∀ u, cf D u z = cf D u z') :
    z = z' :=
  Prod.ext (funext h1) (RestrictedProduct.ext _ _ h2)

theorem ci_emb (v : InfinitePlace D.K) (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) : ci D v (emb D w x) = 0 := rfl

theorem cf_emb_self (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) : cf D w (emb D w x) = x :=
  RestrictedProduct.single_eq_same (fun u : RamanujanSelberg.Pl D.K => u.adicCompletionIntegers D.K) w x

theorem cf_emb_eq_zero_of_ne {w u : RamanujanSelberg.Pl D.K} (h : u ≠ w) (x : w.adicCompletion D.K) : cf D u (emb D w x) = 0 :=
  RestrictedProduct.single_eq_of_ne (fun u : RamanujanSelberg.Pl D.K => u.adicCompletionIntegers D.K) x h

theorem emb_mul_adele (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) (z : AdeleRing (𝓞 D.K) D.K) :
    emb D w x * z = emb D w (x * cf D w z) := by
  refine adele_ext D (fun v => ?_) (fun u => ?_)
  · rw [map_mul, ci_emb, ci_emb, zero_mul]
  · rw [map_mul]
    by_cases h : u = w
    · subst h
      rw [cf_emb_self, cf_emb_self]
    · rw [cf_emb_eq_zero_of_ne D h, cf_emb_eq_zero_of_ne D h, zero_mul]

theorem emb_add (w : RamanujanSelberg.Pl D.K) (x y : w.adicCompletion D.K) : emb D w (x + y) = emb D w x + emb D w y := by
  refine adele_ext D (fun v => ?_) (fun u => ?_)
  · rw [map_add, ci_emb, ci_emb, ci_emb, add_zero]
  · rw [map_add]
    by_cases h : u = w
    · subst h
      rw [cf_emb_self, cf_emb_self, cf_emb_self]
    · rw [cf_emb_eq_zero_of_ne D h, cf_emb_eq_zero_of_ne D h, cf_emb_eq_zero_of_ne D h, add_zero]

theorem emb_mul (w : RamanujanSelberg.Pl D.K) (x y : w.adicCompletion D.K) : emb D w (x * y) = emb D w x * emb D w y := by
  rw [emb_mul_adele, cf_emb_self]

theorem emb_zero (w : RamanujanSelberg.Pl D.K) : emb D w 0 = 0 := by
  refine adele_ext D (fun v => ?_) (fun u => ?_)
  · rw [ci_emb, map_zero]
  · rw [map_zero]
    by_cases h : u = w
    · subst h
      rw [cf_emb_self]
    · rw [cf_emb_eq_zero_of_ne D h]

theorem emb_cont (w : RamanujanSelberg.Pl D.K) : Continuous (emb D w) := by
  refine continuous_const.prodMk ?_
  have hle : (cofinite : Filter (RamanujanSelberg.Pl D.K)) ≤ 𝓟 ({w}ᶜ) := by
    rw [le_principal_iff]
    simp
  let f : w.adicCompletion D.K → RestrictedProduct (fun u : RamanujanSelberg.Pl D.K => u.adicCompletion D.K)
      (fun u => (u.adicCompletionIntegers D.K : Set (u.adicCompletion D.K))) (𝓟 ({w}ᶜ)) := fun x =>
    ⟨Pi.single w x, by
      rw [eventually_principal]
      intro u hu
      rw [Pi.single_eq_of_ne hu]
      exact zero_mem _⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.2 (continuous_single w)
  exact (RestrictedProduct.continuous_inclusion hle).comp hf

def infinitePlaceIdempotent₂ (v : InfinitePlace D.K) : AdeleRing (𝓞 D.K) D.K := (Pi.single v 1, 0)

theorem infiniteComponent_infinitePlaceIdempotent (v v' : InfinitePlace D.K) :
    ci D v' (infinitePlaceIdempotent₂ D v) = (Pi.single v 1 : InfiniteAdeleRing D.K) v' := rfl

theorem infinitePlaceIdempotent_mul_self (v : InfinitePlace D.K) : infinitePlaceIdempotent₂ D v * infinitePlaceIdempotent₂ D v = infinitePlaceIdempotent₂ D v := by
  refine adele_ext D (fun v' => ?_) (fun u => ?_)
  · rw [map_mul, infiniteComponent_infinitePlaceIdempotent]
    by_cases h : v' = v
    · subst h
      rw [Pi.single_eq_same, one_mul]
    · rw [Pi.single_eq_of_ne h, mul_zero]
  · rw [map_mul]
    exact mul_zero _

theorem idem01 {R : Type} [Field R] {x : R} (h : x * x = x) : x = 0 ∨ x = 1 := by
  rcases eq_or_ne x 0 with hx | hx
  · exact Or.inl hx
  · exact Or.inr (mul_left_cancel₀ hx (by rw [h, mul_one]))

theorem finiteComponent_eq_one_of_idempotent {P : AdeleRing (𝓞 D.K) D.K} {u : RamanujanSelberg.Pl D.K} (h : P * P = P) (h0 : cf D u P ≠ 0) : cf D u P = 1 :=
  (idem01 (by rw [← map_mul, h])).resolve_left h0

theorem ci_pos {P : AdeleRing (𝓞 D.K) D.K} {v : InfinitePlace D.K} (h : P * P = P) (h0 : ci D v P ≠ 0) : ci D v P = 1 :=
  (idem01 (by rw [← map_mul, h])).resolve_left h0

theorem below {f : AdeleRing (𝓞 D.K) D.K} (w : RamanujanSelberg.Pl D.K) (hf : f * f = f) (h : emb D w 1 * f = f) :
    f = 0 ∨ f = emb D w 1 := by
  rw [emb_mul_adele, one_mul] at h
  rcases idem01 (show cf D w f * cf D w f = cf D w f by rw [← map_mul, hf]) with e | e <;> rw [e] at h
  · exact Or.inl (by rw [← h, emb_zero])
  · exact Or.inr h.symm

theorem image_idem (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K) (w : RamanujanSelberg.Pl D.K) :
    (∃ u, a (emb D w 1) = emb D u 1) ∨ ∃ v, a (emb D w 1) = infinitePlaceIdempotent₂ D v := by
  set E := a (emb D w 1) with hE
  have hEE : E * E = E := by rw [hE, ← map_mul, ← emb_mul, mul_one]
  have key : ∀ P, P * P = P → P ≠ 0 → E * P = P → E = P := by
    intro P hP hP0 hEP
    have h1 : a.symm P * a.symm P = a.symm P := by rw [← map_mul, hP]
    have h2 : emb D w 1 * a.symm P = a.symm P := by
      apply a.injective
      rw [map_mul, RingEquiv.apply_symm_apply]
      exact hEP
    rcases below D w h1 h2 with e | e
    · exact absurd (by rw [← a.apply_symm_apply P, e, map_zero]) hP0
    · rw [hE, ← e, RingEquiv.apply_symm_apply]
  by_cases hu : ∃ u, cf D u E ≠ 0
  · obtain ⟨u, hu⟩ := hu
    refine Or.inl ⟨u, key _ (by rw [← emb_mul, mul_one]) (fun e => ?_) ?_⟩
    · have := congrArg (cf D u) e
      rw [cf_emb_self, map_zero] at this
      exact one_ne_zero this
    · rw [mul_comm, emb_mul_adele, finiteComponent_eq_one_of_idempotent D hEE hu, mul_one]
  · push Not at hu
    have hv : ∃ v, ci D v E ≠ 0 := by
      by_contra hv
      push Not at hv
      have hE0 : E = 0 := adele_ext D (fun v => by rw [hv v, map_zero]) (fun u => by rw [hu u, map_zero])
      have := congrArg (cf D w) (a.injective (hE0.trans (map_zero a).symm))
      rw [cf_emb_self, map_zero] at this
      exact one_ne_zero this
    obtain ⟨v, hv⟩ := hv
    refine Or.inr ⟨v, key _ (infinitePlaceIdempotent_mul_self D v) (fun e => ?_) ?_⟩
    · have := congrArg (ci D v) e
      rw [infiniteComponent_infinitePlaceIdempotent, Pi.single_eq_same, map_zero] at this
      exact one_ne_zero this
    · refine adele_ext D (fun v' => ?_) (fun u => ?_)
      · rw [map_mul, infiniteComponent_infinitePlaceIdempotent]
        by_cases h : v' = v
        · subst h
          rw [ci_pos D hEE hv, one_mul]
        · rw [Pi.single_eq_of_ne h, mul_zero]
      · rw [map_mul, hu u, zero_mul]
        rfl

theorem intValuation_ringEquiv_le (e : 𝓞 D.K ≃+* 𝓞 D.K) {w w' : RamanujanSelberg.Pl D.K} (he : w'.asIdeal = w.asIdeal.map (e : 𝓞 D.K →+* 𝓞 D.K))
    (x : 𝓞 D.K) : w'.intValuation (e x) ≤ w.intValuation x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w.intValuation x = WithZero.exp (-(n : ℤ)) :=
    ⟨_, w.intValuation_if_neg hx⟩
  rw [hn, HeightOneSpectrum.intValuation_le_pow_iff_mem, he, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem (e : 𝓞 D.K →+* 𝓞 D.K) ((w.intValuation_le_pow_iff_mem x n).1 hn.le)

variable {D} in
theorem map_eq {g : DworkFamily.St.AbsGaloisRat} (hg : GalK D g) {w w' : RamanujanSelberg.Pl D.K} (h : MapsPlaceTo₅ D g w w') :
    w'.asIdeal = w.asIdeal.map (ArtinGaloisProofs.f7_71.gO hg : 𝓞 D.K →+* 𝓞 D.K) ∧
    w.asIdeal = w'.asIdeal.map ((ArtinGaloisProofs.f7_71.gO hg).symm : 𝓞 D.K →+* 𝓞 D.K) := by
  constructor <;> ext x
  · rw [ArtinGaloisProofs.f7_71.mv_iff hg h]
    exact ⟨fun hx => by simpa using Ideal.mem_map_of_mem (ArtinGaloisProofs.f7_71.gO hg : 𝓞 D.K →+* 𝓞 D.K) hx, fun hx => by
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (ArtinGaloisProofs.f7_71.gO hg).surjective).1 hx
      simpa using hy⟩
  · constructor
    · intro hx
      have h' : ArtinGaloisProofs.f7_71.gO hg x ∈ w'.asIdeal := by rw [ArtinGaloisProofs.f7_71.mv_iff hg h]; simpa using hx
      simpa using Ideal.mem_map_of_mem ((ArtinGaloisProofs.f7_71.gO hg).symm : 𝓞 D.K →+* 𝓞 D.K) h'
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (ArtinGaloisProofs.f7_71.gO hg).symm.surjective).1 hx
      simpa using (ArtinGaloisProofs.f7_71.mv_iff hg h y).1 hy

variable {D} in
theorem intValuation_galois_eq {g : DworkFamily.St.AbsGaloisRat} (hg : GalK D g) {w w' : RamanujanSelberg.Pl D.K} (h : MapsPlaceTo₅ D g w w') (x : 𝓞 D.K) :
    w'.intValuation (ArtinGaloisProofs.f7_71.gO hg x) = w.intValuation x :=
  le_antisymm (intValuation_ringEquiv_le D _ (map_eq hg h).1 x)
    (by simpa using intValuation_ringEquiv_le D _ (map_eq hg h).2 (ArtinGaloisProofs.f7_71.gO hg x))

variable {D} in
theorem coe_galois_ringOfIntegers {g : DworkFamily.St.AbsGaloisRat} (hg : GalK D g) {gK : D.K →+* D.K}
    (hgK : ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb)) (x : 𝓞 D.K) :
    ((ArtinGaloisProofs.f7_71.gO hg x : 𝓞 D.K) : D.K) = gK (x : D.K) :=
  Subtype.ext (hgK _).symm

variable {D} in
theorem val_eq {g : DworkFamily.St.AbsGaloisRat} (hg : GalK D g) {gK : D.K →+* D.K}
    (hgK : ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb)) {w w' : RamanujanSelberg.Pl D.K} (h : MapsPlaceTo₅ D g w w') (k : D.K) :
    w'.valuation D.K (gK k) = w.valuation D.K k := by
  obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 D.K) k
  rw [map_div₀ gK, map_div₀, map_div₀, ← coe_galois_ringOfIntegers hg hgK r, ← coe_galois_ringOfIntegers hg hgK s]
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    intValuation_galois_eq hg h, intValuation_galois_eq hg h]

end ArtinGaloisProofs.AdelicPlacePermutation
