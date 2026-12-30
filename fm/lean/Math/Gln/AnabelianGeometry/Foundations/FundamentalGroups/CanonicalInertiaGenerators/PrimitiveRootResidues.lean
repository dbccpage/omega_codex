import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.RootsOfUnityStatements

noncomputable section

namespace PadicSections
namespace G

theorem residuesCompatibleRoots_prim {R k : Type} [CommRing R] [IsDomain R] [Field k] (f : R →+* k) {ζ : R}
    {n : ℕ} (h : IsPrimitiveRoot ζ n) (hn : (n : k) ≠ 0) : IsPrimitiveRoot (f ζ) n := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hm : orderOf (f ζ) ∣ n :=
    orderOf_dvd_of_pow_eq_one (by rw [← map_pow, h.pow_eq_one, map_one])
  obtain ⟨c, hc⟩ := hm
  have hmpos : 0 < orderOf (f ζ) :=
    Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hc; omega)
  have hcpos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hc; omega)
  by_cases hc1 : c = 1
  · have e : orderOf (f ζ) = n := by rw [hc, hc1, mul_one]
    rw [← e]; exact IsPrimitiveRoot.orderOf _
  · exfalso
    have hpow : (ζ ^ orderOf (f ζ)) ^ c = 1 := by rw [← pow_mul, ← hc, h.pow_eq_one]
    have hne : ζ ^ orderOf (f ζ) ≠ 1 := by
      intro h1
      have hle : n ≤ orderOf (f ζ) := Nat.le_of_dvd hmpos (h.dvd_of_pow_eq_one _ h1)
      have h2 : 2 ≤ c := by omega
      have : orderOf (f ζ) * 2 ≤ orderOf (f ζ) * c := Nat.mul_le_mul_left _ h2
      omega
    obtain ⟨d, hd⟩ := _root_.sub_one_dvd_natCast_of_pow_eq_one hpow hne
    have e := congrArg f hd
    simp only [map_natCast, map_mul, map_sub, map_pow, pow_orderOf_eq_one, map_one, sub_self,
      zero_mul] at e
    apply hn
    rw [hc, Nat.cast_mul, e, mul_zero]

theorem residuesCompatibleRoots_holds : ResiduesCompatibleRoots := by
  intro K _ _ l ze u hl hze hlu
  have hmem : ∀ b, ze b ∈ u := by
    intro b
    have h1 : ze b ^ (l ^ b) = 1 := (hze b).1.pow_eq_one
    by_contra hc
    have hinv : (ze b)⁻¹ ∈ u := (u.mem_or_inv_mem (ze b)).resolve_left hc
    apply hc
    have e : ze b = (ze b)⁻¹ ^ (l ^ b - 1) := by
      rw [inv_pow]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hl.pos), h1]
    rw [e]
    exact pow_mem hinv _
  have hres : ∀ b, GenusZeroSpecialisation.resOr u (ze b) = IsLocalRing.residue u ⟨ze b, hmem b⟩ := by
    intro b
    unfold GenusZeroSpecialisation.resOr
    rw [dif_pos (hmem b)]
    rfl
  unfold twRoots
  intro a
  simp only [hres]
  constructor
  · apply residuesCompatibleRoots_prim
    · exact (hze a).1.of_map_of_injective (f := u.subtype) Subtype.val_injective
    · rw [Nat.cast_pow]; exact pow_ne_zero _ hlu
  · rw [← map_pow]
    congr 1
    apply Subtype.ext
    simp [(hze a).2]

end G
end PadicSections
