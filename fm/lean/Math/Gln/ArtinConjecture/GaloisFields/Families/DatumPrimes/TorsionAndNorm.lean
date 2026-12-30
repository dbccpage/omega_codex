import Gln.ArtinConjecture.GaloisFields.Families.DatumPrimes.Statement
import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.TorsionFreeLevels
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open DworkFamily.St (Fld Qb Zb qN)
noncomputable section
namespace ArtinGaloisProofs.F0L_tor
open ArtinGalois.Fam

variable {B : Base} {D : Datum B}

def incl (D : Datum B) : 𝓞 D.F →+* 𝓞 D.K :=
  RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom

theorem valued_v_toKw (w : RamanujanSelberg.Pl D.K) (x : 𝓞 D.F) :
    Valued.v (baseToCompletion (D := D) w (x : D.F)) = w.intValuation (incl D x) := by
  rw [← w.valuation_of_algebraMap (K := D.K), ← valuedAdicCompletion_eq_valuation']
  rfl

theorem map_le {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) : v.asIdeal.map (incl D) ≤ w.asIdeal := by
  obtain ⟨P, -, hK, hF⟩ := h
  rw [Ideal.map_le_iff_le_comap]
  intro y hy
  rw [← hF] at hy
  have e : algebraMap (𝓞 D.K) Zb (incl D y) = algebraMap (𝓞 D.F) Zb y := RingOfIntegers.ext rfl
  rw [Ideal.mem_comap, ← hK, Ideal.under, Ideal.mem_comap, e]
  exact hy

theorem small {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) {N : ℕ} {x : 𝓞 D.F} (hx : x ∈ v.asIdeal ^ N) :
    Valued.v (baseToCompletion (D := D) w (x : D.F)) ≤ WithZero.exp (-(N : ℤ)) := by
  rw [valued_v_toKw, intValuation_le_pow_iff_mem]
  refine Ideal.pow_right_mono (map_le h) N ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hx

theorem tors (w : RamanujanSelberg.Pl D.K) (v : RamanujanSelberg.Pl D.F) (N : ℕ) (hov : PlaceLiesAbove w v) (hp : (B.p : 𝓞 D.F) ∈ v.asIdeal)
    (hN : WithZero.exp (-(N : ℤ)) ≤ Valued.v (B.p : w.adicCompletion D.K) ^ 2) (hnn : D.nn = v.asIdeal ^ N) :
    ∀ k ∈ Ucg (D := D) w, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1 := by
  have hnat : ∀ l : ℕ, Valued.v (l : w.adicCompletion D.K) = w.intValuation (l : 𝓞 D.K) := fun l => by
    rw [← map_natCast (algebraMap D.K (w.adicCompletion D.K)), ← map_natCast (algebraMap (𝓞 D.K) D.K)]
    exact (valuedAdicCompletion_eq_valuation' w _).trans (w.valuation_of_algebraMap _)
  have hpw : (B.p : 𝓞 D.K) ∈ w.asIdeal := by
    have := map_le hov (Ideal.mem_map_of_mem (incl D) hp)
    rwa [map_natCast] at this
  have hlt : Valued.v (B.p : w.adicCompletion D.K) < 1 := by
    rw [hnat]; exact (intValuation_lt_one_iff_mem _ _).2 hpw
  have hp0 : (0 : WithZero (Multiplicative ℤ)) < Valued.v (B.p : w.adicCompletion D.K) := by
    rw [hnat, zero_lt_iff]
    exact w.intValuation_ne_zero _ (Nat.cast_ne_zero.2 B.fp.out.ne_zero)
  have hsq : Valued.v (B.p : w.adicCompletion D.K) ^ 2 < Valued.v (B.p : w.adicCompletion D.K) := by
    rw [pow_two]; exact mul_lt_of_lt_one_right hp0 hlt
  have hl : ∀ l : ℕ, l.Prime → Valued.v (B.p : w.adicCompletion D.K) ^ 2 < Valued.v (l : w.adicCompletion D.K) := by
    intro l hl
    by_cases e : l = B.p
    · rwa [e]
    refine (hsq.trans hlt).trans_le (le_of_not_gt fun hc => ?_)
    rw [hnat] at hc
    have hlw : (l : 𝓞 D.K) ∈ w.asIdeal := (intValuation_lt_one_iff_mem _ _).1 hc
    obtain ⟨a, b, hab⟩ := Nat.Coprime.isCoprime ((Nat.coprime_primes hl B.fp.out).2 e)
    refine w.isPrime.ne_top (w.asIdeal.eq_top_iff_one.2 ?_)
    have h1 : (a : 𝓞 D.K) * (l : 𝓞 D.K) + (b : 𝓞 D.K) * (B.p : 𝓞 D.K) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 D.K) hab
    rw [← h1]
    exact add_mem (Ideal.mul_mem_left _ _ hlw) (Ideal.mul_mem_left _ _ hpw)
  intro k hk
  refine ArtinGaloisProofs.EigenvalueIntegrality.cong_torsionFree D w (hsq.trans hlt) hl k ⟨(ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂ w k).2 ⟨hk.1, hk.2.1⟩, fun i j => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hk.2.2 i j
  rw [hnn] at hx
  rw [Matrix.sub_apply, Matrix.one_apply]
  exact hxy.trans ((small hov hx).trans hN)

theorem norm_one {F F' : Fld} [NumberField F'] (h : F ≤ F') (Q : Ideal Zb) (hQ : Q.IsMaximal) (n : ℕ)
    (hq : (qN F Q : ZMod n) = 1) : (Ideal.absNorm (Q.under (𝓞 F')) : ZMod n) = 1 := by
  let ι : 𝓞 F →+* 𝓞 F' := RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom
  have e : ∀ y, algebraMap (𝓞 F') Zb (ι y) = algebraMap (𝓞 F) Zb y := fun y => RingOfIntegers.ext rfl
  have hc : Q.under (𝓞 F) = (Q.under (𝓞 F')).comap ι := Ideal.ext fun y => by
    simp only [Ideal.under, Ideal.mem_comap, e]
  have : (Q.under (𝓞 F')).IsMaximal := Ideal.IsMaximal.under (𝓞 F') Q
  have hne : Q.under (𝓞 F') ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField this (RingOfIntegers.not_isField F')
  have : Finite (𝓞 F' ⧸ Q.under (𝓞 F')) := Ideal.finiteQuotientOfFreeOfNeBot _ hne
  have : (Q.under (𝓞 F)).IsPrime := hc ▸ Ideal.comap_isPrime ι _
  let f : 𝓞 F ⧸ Q.under (𝓞 F) →+* 𝓞 F' ⧸ Q.under (𝓞 F') := Ideal.quotientMap _ ι hc.le
  have hf : Function.Injective f := Ideal.quotientMap_injective' hc.ge
  have : Finite (𝓞 F ⧸ Q.under (𝓞 F)) := Finite.of_injective f hf
  let fld : Field (𝓞 F ⧸ Q.under (𝓞 F)) := (Finite.isField_of_domain (𝓞 F ⧸ Q.under (𝓞 F))).toField
  let alg := f.toAlgebra
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    show Nat.card (𝓞 F' ⧸ Q.under (𝓞 F')) = qN F Q ^ Module.finrank (𝓞 F ⧸ Q.under (𝓞 F)) (𝓞 F' ⧸ Q.under (𝓞 F'))
      from Module.natCard_eq_pow_finrank]
  rw [Nat.cast_pow, hq, one_pow]

end ArtinGaloisProofs.F0L_tor

theorem ArtinGalois.Fam.F0K_dat.pTors_holds : ArtinGalois.Fam.F0K_dat.CongruenceSubgroupTorsionFree₂ := by
  unfold ArtinGalois.Fam.F0K_dat.CongruenceSubgroupTorsionFree₂
  exact fun B D w v N => ArtinGaloisProofs.F0L_tor.tors w v N

theorem ArtinGalois.Fam.F0K_dat.pNorm_holds : ArtinGalois.Fam.F0K_dat.PlaceNormIsPower := by
  unfold ArtinGalois.Fam.F0K_dat.PlaceNormIsPower
  intro F F' _ h Q hQ n hq
  exact ArtinGaloisProofs.F0L_tor.norm_one h Q hQ n hq
