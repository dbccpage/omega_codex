import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.KummerSplitting.LocalSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.KummerSplitting.PowerInBase
set_option autoImplicit false
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
open NumberField Polynomial IsDedekindDomain

theorem not_mem_of_absNorm_span_lt {F : Type} [Field F] [NumberField F] {x : 𝓞 F} (hx : x ≠ 0)
    (I : Ideal (𝓞 F)) (h : Ideal.absNorm (Ideal.span {x}) < Ideal.absNorm I) : x ∉ I := by
  intro hxI
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).mpr hxI)
  have h0 : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hx
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (not_le.mpr h)

theorem powersModDegreeOnePrimes_of_bauerDegreeBound (h0 : ThinSetClosureProperties) (hB : BauerDegreeBound) : PowersModDegreeOnePrimes := by
  intro F _ _ M ζ t u S hM hζ hu hS hR
  set N : ℕ := Ideal.absNorm (Ideal.span {((M : ℕ) : 𝓞 F)}) +
    ∑ ν, Ideal.absNorm (Ideal.span {u ν}) with hN
  have hS' : Thin (S ∪ Set.Iic N) := h0.2.1 _ _ hS (h0.1 _ (Set.finite_Iic N))
  have hM0 : ((M : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  obtain ⟨ν, hν⟩ := hB F t (fun ν => kummerSplittingField₂ F M (u ν : F)) (S ∪ Set.Iic N) hS' (by
    intro R hR1 hRS
    simp only [Set.mem_union, Set.mem_Iic, not_or, not_le] at hRS
    obtain ⟨ν, b, hb⟩ := hR R hR1 hRS.1
    refine ⟨ν, ncard_degree_one_primes_above_of_pow_mod hM hζ (hu ν) R ?_ ?_ hb⟩
    · exact not_mem_of_absNorm_span_lt hM0 _ (lt_of_le_of_lt (Nat.le_add_right _ _) hRS.2)
    · have hle : Ideal.absNorm (Ideal.span {u ν}) ≤ N := le_trans
        (Finset.single_le_sum (f := fun ν => Ideal.absNorm (Ideal.span {u ν}))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ν)) (Nat.le_add_left _ _)
      exact not_mem_of_absNorm_span_lt (hu ν) _ (lt_of_le_of_lt hle hRS.2))
  have hu' : (u ν : F) ≠ 0 := fun h => hu ν (RingOfIntegers.ext h)
  have := isGalois_kummerSplittingField M (u ν : F) hM hu'
  obtain ⟨α, hα⟩ := exists_root_kummerSplittingField M (u ν : F) hM
  obtain ⟨y, hy⟩ := root_pow_finrank_mem_range_algebraMap hM hζ hα
  have hg : 0 < Module.finrank F (kummerSplittingField₂ F M (u ν : F)) := Module.finrank_pos
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hg hν
  refine ⟨ν, y ^ k, ?_⟩
  apply (algebraMap F (kummerSplittingField₂ F M (u ν : F))).injective
  rw [map_pow, map_pow, map_pow, hy, ← hα, ← pow_mul, ← pow_mul, ← pow_mul, hk]
  ring_nf

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
