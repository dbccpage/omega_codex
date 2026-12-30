import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.SinglePlaceAdele
set_option autoImplicit false
open IsDedekindDomain NumberField Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisAdelicLocalComponents
variable {K : Type} [Field K] [NumberField K]

theorem idem01 {L : Type} [Field L] {t : L} (h : t * t = t) : t = 0 ∨ t = 1 := by
  have : t * (t - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  rcases mul_eq_zero.1 this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

theorem v_eq (u : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    Valued.v (algebraMap K (u.adicCompletion K) (x : K)) = u.valuation K (algebraMap (𝓞 K) K x) :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' u (x : K)

theorem mem_of_v_lt (u : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K)
    (h : Valued.v (algebraMap K (u.adicCompletion K) (x : K)) < 1) : x ∈ u.asIdeal := by
  rw [v_eq] at h
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem u x).1 h

theorem v_lt_of_mem (u : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (hx : x ∈ u.asIdeal) :
    Valued.v (algebraMap K (u.adicCompletion K) (x : K)) < 1 := by
  rw [v_eq]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem u x).2 hx

theorem adLoc_gen (σ : K →+* K) (a : FiniteAdeleRing (𝓞 K) K ≃+* FiniteAdeleRing (𝓞 K) K)
    (ha : ∀ x : K, a (algebraMap K _ x) = algebraMap K _ (σ x)) (hc : Continuous a)
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (w' : HeightOneSpectrum (𝓞 K)) (e : w.adicCompletion K ≃+* w'.adicCompletion K), Continuous e ∧
      (∀ x : K, e (algebraMap K _ x) = algebraMap K _ (σ x)) ∧
      ∀ z : FiniteAdeleRing (𝓞 K) K, (a z) w' = e (z w) := by
  have hb : Function.Bijective σ := AlgHom.bijective σ.toRatAlgHom
  set σO : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (RingEquiv.ofBijective σ hb) with hσO
  have hσO' : ∀ x : 𝓞 K, ((σO x : 𝓞 K) : K) = σ (x : K) := fun x => rfl
  set w' := HeightOneSpectrum.equivOfRingEquiv σO w with hw'
  set f := a (sg w 1) with hf
  have hsgm : ∀ s t : w.adicCompletion K, sg w (s * t) = sg w s * sg w t := fun s t => by
    rw [mul_singlePlaceAdele, singlePlaceAdele_apply_self]
  have hev : ∀ (u : HeightOneSpectrum (𝓞 K)) (y z : FiniteAdeleRing (𝓞 K) K), (y * z) u = y u * z u :=
    fun u y z => rfl
  have hff : f * f = f := by rw [hf, ← map_mul, ← hsgm, one_mul]
  have hfu : ∀ u, f u = 0 ∨ f u = 1 := fun u => by
    apply idem01
    rw [← hev, hff]
  have hkey : ∀ u, f u = 1 → u = w' := by
    intro u hu
    have hmem : ∀ x : 𝓞 K, x ∈ w.asIdeal → σO x ∈ u.asIdeal := by
      intro x hx
      apply mem_of_v_lt
      apply lt_of_tendsto_pow
      have T1 : Tendsto (fun n : ℕ => sg w ((algebraMap K (w.adicCompletion K) (x:K)) ^ n)) atTop (𝓝 0) := by
        have := ((continuous_singlePlaceAdele w).tendsto 0).comp (tendsto_pow_of_lt (v_lt_of_mem w x hx))
        rwa [singlePlaceAdele_zero] at this
      have T2 := (((RestrictedProduct.continuous_eval u).comp hc).tendsto 0).comp T1
      have hcomp : ∀ n : ℕ, a (sg w ((algebraMap K (w.adicCompletion K) (x:K)) ^ n)) u =
          (algebraMap K (u.adicCompletion K) (σO x : K)) ^ n := by
        intro n
        have e1 : sg w ((algebraMap K (w.adicCompletion K) (x:K)) ^ n) =
            algebraMap K (FiniteAdeleRing (𝓞 K) K) ((x:K)^n) * sg w 1 := by
          rw [mul_singlePlaceAdele, mul_one, ← map_pow]; rfl
        rw [e1, map_mul, ha, ← hf, hev, hu, mul_one, hσO', map_pow σ, map_pow (algebraMap K (FiniteAdeleRing (𝓞 K) K))]
        rfl
      have T3 := T2.congr (fun n => hcomp n)
      have h0 : ((fun y : FiniteAdeleRing (𝓞 K) K => y u) ∘ a) 0 = 0 := by
        simp only [Function.comp_apply, map_zero]; rfl
      convert T3 using 2
      exact h0.symm
    have hle : w'.asIdeal ≤ u.asIdeal := by
      intro y hy
      have h1 : σO.symm y ∈ w.asIdeal := hy
      have h2 := hmem _ h1
      rwa [RingEquiv.apply_symm_apply] at h2
    have heq : w'.asIdeal = u.asIdeal := (w'.isMaximal).eq_of_le u.isPrime.ne_top hle
    exact (HeightOneSpectrum.ext heq).symm
  have hfw' : f w' = 1 := by
    by_contra hne
    have h0 : ∀ u, f u = 0 := by
      intro u
      rcases hfu u with h | h
      · exact h
      · exact absurd (hkey u h ▸ h) hne
    have hz : f = 0 := by apply FiniteAdeleRing.ext; exact h0
    rw [hf, ← map_zero a] at hz
    have h1 := congrArg (fun z : FiniteAdeleRing (𝓞 K) K => z w) (a.injective hz)
    simp only [singlePlaceAdele_apply_self] at h1
    exact one_ne_zero (h1.trans (by rfl))
  let φ : w.adicCompletion K →+* w'.adicCompletion K :=
    { toFun := fun t => a (sg w t) w'
      map_one' := hfw'
      map_mul' := fun s t => by
        rw [hsgm, map_mul, hev]
      map_zero' := by
        rw [singlePlaceAdele_zero, map_zero]; rfl
      map_add' := fun s t => by
        rw [singlePlaceAdele_add, map_add]; rfl }
  have hφ : ∀ t, φ t = a (sg w t) w' := fun t => rfl
  have hform : ∀ z : FiniteAdeleRing (𝓞 K) K, (a z) w' = φ (z w) := by
    intro z
    rw [hφ, ← mul_one (z w), ← mul_singlePlaceAdele, map_mul, hev, ← hf, hfw', mul_one]
  have hsurj : Function.Surjective φ := by
    intro t
    refine ⟨(a.symm (sg w' t)) w, ?_⟩
    rw [← hform, RingEquiv.apply_symm_apply, singlePlaceAdele_apply_self]
  refine ⟨w', RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩, ?_, ?_, ?_⟩
  · show Continuous fun t => a (sg w t) w'
    exact (RestrictedProduct.continuous_eval w').comp (hc.comp (continuous_singlePlaceAdele w))
  · intro x
    show a (sg w (algebraMap K (w.adicCompletion K) x)) w' = _
    have e1 : sg w (algebraMap K (w.adicCompletion K) x) = algebraMap K (FiniteAdeleRing (𝓞 K) K) x * sg w 1 := by
      rw [mul_singlePlaceAdele, mul_one]; rfl
    rw [e1, map_mul, ha, ← hf, hev, hfw', mul_one]
    rfl
  · intro z
    exact hform z

end ArtinGaloisProofs.GaloisAdelicLocalComponents
