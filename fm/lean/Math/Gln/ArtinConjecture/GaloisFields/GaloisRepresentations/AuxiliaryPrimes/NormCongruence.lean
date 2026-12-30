import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.FrobeniusCharpoly
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPrimesFrobenius

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

theorem cl2 (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) (n : ℕ) :
    (qN d9.F (d11.q g n) : ZMod (p ^ n)) = 1 := by
  obtain ⟨hmax, hp, -⟩ := d11.frob g hg n
  obtain ⟨φ, hφ⟩ := exists_frob d11 hg n
  set N := qN d9.F (d11.q g n) with hNdef
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h0 := hφ.2 0
      rw [← hNdef, h, pow_zero, smul_zero, zero_sub] at h0
      exact hmax.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using neg_mem h0))
    · exact h
  have hpn : (p ^ n : ℕ) ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero
  have : NeZero ((p ^ n : ℕ) : Qb) := ⟨by exact_mod_cast hpn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ n)
  have hζ1 : ζ ^ (p ^ n) = 1 := hζ.pow_eq_one
  have hcyc : ζ ∈ cyc (p ^ n) := IntermediateField.subset_adjoin ℚ _ hζ1
  have hFn : ζ ∈ d11.Fn n := (le_sup_right.trans (d11.big n)) hcyc
  have hgζ : g ζ = ζ := g_K d11 hg (ArtinGalois.AutomorphyLiftingGlobalData.muIn_holds p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 n hcyc)
  have hφζ : φ ζ = ζ := frob_fix d11 hg n hφ hFn hgζ
  have hint : IsIntegral ℤ ζ := hζ.isIntegral (Nat.pos_of_ne_zero hpn)
  let z : Zb := ⟨ζ, hint⟩
  have hz1 : z ^ (p ^ n) = 1 :=
    NumberField.RingOfIntegers.coe_injective (by rw [map_pow, map_one]; exact hζ1)
  have hφz : φ • z = z := Subtype.ext hφζ
  have h1 : z - z ^ N ∈ d11.q g n := by simpa [hφz] using hφ.2 z
  have hzq : z ∉ d11.q g n := fun h => hmax.ne_top ((Ideal.eq_top_iff_one _).2 (by
    have := Ideal.pow_mem_of_mem _ h (p ^ n) (Nat.pos_of_ne_zero hpn)
    rwa [hz1] at this))
  have e : z - z ^ N = z * (1 - z ^ (N - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
    ring
  rw [e] at h1
  have h2 : 1 - z ^ (N - 1) ∈ d11.q g n := (hmax.isPrime.mem_or_mem h1).resolve_left hzq
  have hη : z ^ (N - 1) = 1 := by
    by_contra hne
    have hpow : (z ^ (N - 1)) ^ (p ^ n) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz1, one_pow]
    obtain ⟨c, hc⟩ := sub_one_dvd_natCast_of_pow_eq_one hpow hne
    have h3 : z ^ (N - 1) - 1 ∈ d11.q g n := by
      have := neg_mem h2; rwa [neg_sub] at this
    have h4 : ((p ^ n : ℕ) : Zb) ∈ d11.q g n := by rw [hc]; exact Ideal.mul_mem_right _ _ h3
    push_cast at h4
    exact hp (hmax.isPrime.mem_of_pow_mem n h4)
  have hζη : ζ ^ (N - 1) = 1 := by
    have := congrArg (algebraMap Zb Qb) hη
    rw [map_pow, map_one] at this
    exact this
  have hd : p ^ n ∣ N - 1 := hζ.pow_eq_one_iff_dvd _ |>.1 hζη
  have h5 : ((N - 1 : ℕ) : ZMod (p ^ n)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have h6 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
  rw [h6]; push_cast [Nat.cast_add, Nat.cast_one] at h5 ⊢
  rw [h5, zero_add]

end ArtinGaloisProofs.AuxiliaryPrimesFrobenius
