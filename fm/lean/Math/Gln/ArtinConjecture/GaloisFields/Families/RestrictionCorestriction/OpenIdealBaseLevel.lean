import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.CoefficientComparison
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.DivisibilityByNorm
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.ZpModules
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam

lemma one_add_pow_eq {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime) {y : R} {k n : ℕ} (hy : y ^ k = 0)
    (hpn : (p : R) ^ n = 0) : (1 + y) ^ (p ^ (k + n)) = 1 := by
  have hkN : k ≤ p ^ k := (Nat.lt_pow_self hp.one_lt).le
  set N := p ^ k with hN
  have hyN : y ^ N = 0 := by
    rw [show N = k + (N - k) by omega, pow_add, hy, zero_mul]
  have hdiv : (p : R) ∣ (1 + y) ^ N - 1 := by
    rw [add_comm, add_pow, Finset.sum_range_succ', pow_zero, one_mul, one_pow, Nat.choose_zero_right, Nat.cast_one,
      mul_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun i hi => ?_
    have hi' : i < N := Finset.mem_range.1 hi
    by_cases hiN : i + 1 = N
    · rw [hiN, hyN, zero_mul, zero_mul]; exact dvd_zero _
    · have : p ∣ N.choose (i + 1) := Nat.Prime.dvd_choose_pow hp (Nat.succ_ne_zero i) hiN
      obtain ⟨q, hq⟩ := this
      exact ⟨y ^ (i + 1) * 1 ^ (N - (i + 1)) * q, by rw [hq, Nat.cast_mul]; ring⟩
  have h2 := dvd_sub_pow_of_dvd_sub hdiv n
  rw [one_pow, pow_succ, hpn, zero_mul, zero_dvd_iff, sub_eq_zero, ← pow_mul] at h2
  rw [pow_add, ← hN]
  exact h2

variable {B : Base} {D : Datum B} {c : Coef B}

set_option maxHeartbeats 800000 in
lemma residueMap_iwasawa_of (h : WeightGroup D) :
    levelAlgebraAugmentation D c 0 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) (ArtinSoluble.Iwasawa.of c.O h)) = 1 := by
  have e1 : levelZeroToWeightAlgebra D c (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) (ArtinSoluble.Iwasawa.of c.O h)) = ArtinSoluble.Iwasawa.of c.O h :=
    lift_single D c (n := 0) 1 _
  have e2 : ∀ x, levelAlgebraAugmentation D c 0 x = ((MonoidAlgebra.liftNCRingHom (RingHom.id c.O)
      (1 : (WeightGroup D ⧸ (⊤ : OpenSubgroup (WeightGroup D)).toSubgroup) →* c.O) (fun _ _ => Commute.one_right _)).comp
      (ArtinSoluble.Iwasawa.proj ⊤).toRingHom) (levelZeroToWeightAlgebra D c x) := fun x => rfl
  rw [e2, e1, RingHom.comp_apply]
  simp [ArtinSoluble.Iwasawa.proj_of, MonoidAlgebra.liftNCRingHom_single]

lemma exists_U (M : ℕ) : ∃ U : OpenSubgroup (WeightGroup D), ∀ g ∈ U, ∃ h : WeightGroup D, g = h ^ (B.p ^ M) :=
  ⟨⟨(powMonoidHom (B.p ^ M) : WeightGroup D →* WeightGroup D).range, ArtinSoluble.IsFiniteZpModule.isOpen_range_pow (WeightGroup D) M⟩,
    fun g hg => by obtain ⟨h, rfl⟩ := hg; exact ⟨h, rfl⟩⟩

set_option maxHeartbeats 800000 in
lemma openId0 {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞)
    (hk : ∃ k, (RingHom.ker (levelAlgebraAugmentation D c 0)) ^ k ≤ 𝔞) : OpenId 𝔞 := by
  obtain ⟨k, hk⟩ := hk
  have hprime : B.p.Prime := ArtinSoluble.IsFiniteZpModule.prime (WeightGroup D)
  obtain ⟨U, hU⟩ := exists_U (D := D) (k + n)
  refine ⟨n, U, hp, fun x hx => ?_⟩
  have hJ : ArtinSoluble.Iwasawa.augIdeal c.O (U : Set (WeightGroup D)) ≤ Ideal.comap (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)) 𝔞 := by
    rw [ArtinSoluble.Iwasawa.augIdeal_le]
    intro g hg
    obtain ⟨h, rfl⟩ := hU g hg
    rw [Ideal.mem_comap]
    have hmem : algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) (ArtinSoluble.Iwasawa.of c.O h - 1) ∈ RingHom.ker (levelAlgebraAugmentation D c 0) := by
      rw [RingHom.mem_ker, map_sub, map_one, map_sub, residueMap_iwasawa_of, map_one, sub_self]
    have h3 := hk (Ideal.pow_mem_pow hmem k)
    have h2 : Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) (ArtinSoluble.Iwasawa.of c.O h - 1)) ^ k = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact h3
    rw [map_sub, map_sub, map_one, map_one] at h2
    have hpn : ((B.p : LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞)) ^ n = 0 := by
      have := Ideal.Quotient.eq_zero_iff_mem.2 hp
      rwa [map_pow, map_natCast] at this
    have h1 := one_add_pow_eq hprime h2 hpn
    rw [add_sub_cancel] at h1
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_sub, map_one, map_pow (ArtinSoluble.Iwasawa.of c.O), map_pow,
      map_pow, h1, sub_self]
  have hx' : x ∈ ArtinSoluble.Iwasawa.augIdeal c.O (U : Set (WeightGroup D)) := by
    rw [← ArtinSoluble.Iwasawa.ker_proj]; exact RingHom.mem_ker.2 hx
  exact hJ hx'

end ArtinGaloisProofs.ResCorCochainOperators
