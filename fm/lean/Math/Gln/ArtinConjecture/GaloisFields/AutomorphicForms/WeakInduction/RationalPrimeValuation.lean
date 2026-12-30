import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.IntegralUnits
import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.RealCyclotomicField
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity

theorem comap_span {p : ℕ} (hp : p.Prime) (v : RamanujanSelberg.Pl ℚ) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    v.asIdeal.comap (algebraMap ℤ (𝓞 ℚ)) = Ideal.span {(p : ℤ)} := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp) |>.isMaximal
      (by simpa using hp.ne_zero)
  have hle : Ideal.span {(p : ℤ)} ≤ v.asIdeal.comap (algebraMap ℤ (𝓞 ℚ)) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show algebraMap ℤ (𝓞 ℚ) (p : ℤ) ∈ v.asIdeal
    simpa using hv
  exact (hmax.eq_of_le (Ideal.comap_ne_top _ v.isPrime.ne_top) hle).symm

theorem span_eq {p : ℕ} (hp : p.Prime) (v : RamanujanSelberg.Pl ℚ) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  rw [← Ideal.map_comap_of_surjective _ ArtinGaloisProofs.SplitPrimesGaloisFields.surj_q v.asIdeal, comap_span hp v hv, Ideal.map_span,
    Set.image_singleton]
  simp

theorem place_eq {p : ℕ} (hp : p.Prime) {v w : RamanujanSelberg.Pl ℚ} (hv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    (hw : (p : 𝓞 ℚ) ∈ w.asIdeal) : v = w :=
  HeightOneSpectrum.ext ((span_eq hp v hv).trans (span_eq hp w hw).symm)

theorem val_p_ne {p : ℕ} (hp : p.Prime) {v w : RamanujanSelberg.Pl ℚ} (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) (hw : w ≠ v) :
    Valued.v (algebraMap ℚ (w.adicCompletion ℚ) p) = 1 := by
  have e : Valued.v (algebraMap ℚ (w.adicCompletion ℚ) (p : ℚ)) = w.valuation ℚ (p : ℚ) := by
    have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) w (p : 𝓞 ℚ)
    convert this using 2 <;> simp
  rw [e]
  have : ((p : ℚ)) = algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ) := by simp
  rw [this, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact fun h => hw (place_eq hp h hv)

theorem val_p_eq {p : ℕ} (hp : p.Prime) {v : RamanujanSelberg.Pl ℚ} (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) p) = WithZero.exp (-1 : ℤ) := by
  have e : Valued.v (algebraMap ℚ (v.adicCompletion ℚ) (p : ℚ)) = v.valuation ℚ (p : ℚ) := by
    have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (p : 𝓞 ℚ)
    convert this using 2 <;> simp
  rw [e]
  have : ((p : ℚ)) = algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ) := by simp
  rw [this, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton _ (by exact_mod_cast hp.ne_zero) (span_eq hp v hv)]

end ArtinGaloisProofs.WeakInductionTransitivity
