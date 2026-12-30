import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FactorPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LatticePermutationAction
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

section val
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

lemma ball_iff {R : Type*} [Ring R] [Valued R Γ] {x a b : R} (hb : 0 < Valued.v b) :
    (Valued.v : Valuation R Γ).restrict x < (Valued.v : Valuation R Γ).restrict a / (Valued.v : Valuation R Γ).restrict b ↔
      Valued.v (x * b) < Valued.v a := by
  rw [lt_div_iff₀ ((Valuation.restrict_pos_iff _ _).2 hb), ← map_mul, Valuation.restrict_lt_iff]

lemma cont_of_val {A B : Type*} [Field A] [Field B] {va : Valuation A Γ} {vb : Valuation B Γ}
    (φ : WithVal va →+* WithVal vb) (hs : Function.Surjective φ) (h : ∀ x, Valued.v (φ x) = Valued.v x) :
    Continuous φ := by
  refine continuous_of_continuousAt_zero φ ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  obtain ⟨r, s, hr, hs0, hγ⟩ := Valuation.exists_div_eq_of_unit _ γ
  obtain ⟨r', rfl⟩ := hs r
  obtain ⟨s', rfl⟩ := hs s
  rw [h] at hr hs0
  refine ⟨Units.mk0 ((Valued.v : Valuation (WithVal va) Γ).restrict r' / (Valued.v : Valuation (WithVal va) Γ).restrict s') ?_, trivial, ?_⟩
  · exact div_ne_zero ((Valuation.restrict_pos_iff _ _).2 hr).ne' ((Valuation.restrict_pos_iff _ _).2 hs0).ne'
  intro x hx
  simp only [Set.mem_ofPred_eq, Units.val_mk0] at hx ⊢
  rw [← hγ, ball_iff (by rwa [h]), ← map_mul, h, h]
  exact (ball_iff hs0).1 hx
end val

def idealEquiv {R : Type*} [CommRing R] (e : R ≃+* R) : Ideal R ≃* Ideal R where
  toFun I := I.map (e : R →+* R)
  invFun I := I.map (e.symm : R →+* R)
  left_inv I := Ideal.map_of_equiv e
  right_inv I := by simpa using Ideal.map_of_equiv (I := I) e.symm
  map_mul' I J := Ideal.map_mul _ I J

section nf
variable {K : Type*} [Field K] [NumberField K]

abbrev pullbackPlace (g : K ≃+* K) (w : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K) :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g : 𝓞 K →+* 𝓞 K) (RingOfIntegers.mapRingEquiv g).surjective w

lemma intVal_map (g : K ≃+* K) (w : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    w.intValuation (RingOfIntegers.mapRingEquiv g x) = (pullbackPlace g w).intValuation x := by
  set e := RingOfIntegers.mapRingEquiv g
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : e x ≠ 0 := by simpa using hx
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hx',
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hx]
  congr 3
  rw [← multiplicity_map_eq (idealEquiv e) (a := (pullbackPlace g w).asIdeal)]
  congr 1
  · show w.asIdeal = (w.asIdeal.comap (e : 𝓞 K →+* 𝓞 K)).map (e : 𝓞 K →+* 𝓞 K)
    exact (Ideal.map_comap_of_surjective _ e.surjective _).symm
  · show Ideal.span {e x} = (Ideal.span {x}).map (e : 𝓞 K →+* 𝓞 K)
    rw [Ideal.map_span, Set.image_singleton]
    rfl

lemma val_map (g : K ≃+* K) (w : HeightOneSpectrum (𝓞 K)) (x : K) :
    w.valuation K (g x) = (pullbackPlace g w).valuation K x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hg : ∀ a : 𝓞 K, g (algebraMap (𝓞 K) K a) = algebraMap (𝓞 K) K (RingOfIntegers.mapRingEquiv g a) :=
    fun a => rfl
  rw [map_div₀, map_div₀, map_div₀, hg, hg, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intVal_map, intVal_map]


def gW (g : K ≃+* K) (w : HeightOneSpectrum (𝓞 K)) :
    WithVal ((pullbackPlace g w).valuation K) →+* WithVal (w.valuation K) :=
  WithVal.map _ _ (g : K →+* K)

lemma continuous_completionMap_ringEquiv (g : K ≃+* K) (w : HeightOneSpectrum (𝓞 K)) : Continuous (gW g w) := by
  refine cont_of_val _ (fun y => ⟨WithVal.toVal _ (g.symm y.ofVal), ?_⟩) (fun x => ?_)
  · simp [gW]
  · simp [gW, val_map, WithVal.apply_ofVal]

def gHat (g : K ≃+* K) (w : HeightOneSpectrum (𝓞 K)) : (pullbackPlace g w).adicCompletion K →+* w.adicCompletion K :=
  (HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom (gW g w) (continuous_completionMap_ringEquiv g w)).comp
      (HeightOneSpectrum.adicCompletion.equiv K (pullbackPlace g w)).toRingHom)

lemma gHat_cont (g : K ≃+* K) (w : HeightOneSpectrum (𝓞 K)) : Continuous (gHat g w) :=
  (HeightOneSpectrum.adicCompletion.uniformEquiv K w).symm.continuous.comp
    (UniformSpace.Completion.continuous_map.comp (HeightOneSpectrum.adicCompletion.uniformEquiv K (pullbackPlace g w)).continuous)

lemma gHat_alg (g : K ≃+* K) (w : HeightOneSpectrum (𝓞 K)) (x : K) :
    gHat g w (algebraMap K _ x) = algebraMap K _ (g x) := by
  apply HeightOneSpectrum.adicCompletion.ext
  exact UniformSpace.Completion.mapRingHom_coe (continuous_completionMap_ringEquiv g w) _

end nf

variable {B : Base} {D : Datum B}

theorem exists_fac (g : D.K ≃+* D.K) (i : Fac D) : ∃ j : Fac D, j.res = i.res.comp (g : D.K →+* D.K) := by
  obtain ⟨⟨w, hw⟩, σ, hσ⟩ := i
  have hw' : (B.p : 𝓞 D.K) ∈ (pullbackPlace g w).asIdeal := by
    show RingOfIntegers.mapRingEquiv g (B.p : 𝓞 D.K) ∈ w.asIdeal
    rwa [map_natCast]
  refine ⟨⟨⟨pullbackPlace g w, hw'⟩, σ.comp (gHat g w), hσ.comp (gHat_cont g w)⟩, ?_⟩
  ext x
  simp only [Fac.res, RingHom.comp_apply, RingHom.coe_coe]
  rw [gHat_alg]
end ArtinGaloisProofs.LatticePermutationAction
