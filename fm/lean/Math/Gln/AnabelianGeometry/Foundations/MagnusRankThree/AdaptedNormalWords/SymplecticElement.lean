import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.ChangeOfLetters

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

section
variable (p : ℕ) [Fact p.Prime] (g : ℕ)

omit [Fact p.Prime] in
theorem sum_smul_iota_mul_sum_smul_iota (r r' : SL g → ℤ) :
    (∑ a, r a • FreeAlgebra.ι ℤ a) * (∑ b, r' b • FreeAlgebra.ι ℤ b) =
      ∑ a, ∑ b, (r a * r' b) • (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) := by
  rw [Finset.sum_mul_sum]
  simp_rw [smul_mul_smul_comm]

noncomputable def IntAdaptedSymplecticCoeff (N : ℕ) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (a b : SL g) : ℤ :=
  ∑ i : Fin g, (padicIntRepresentative p N (κ (Pi.single (i, true) 1) a) * padicIntRepresentative p N (κ (Pi.single (i, false) 1) b) -
    padicIntRepresentative p N (κ (Pi.single (i, false) 1) a) * padicIntRepresentative p N (κ (Pi.single (i, true) 1) b))

theorem toAdaptedLetters_standardSymplecticElement (N : ℕ) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) :
    ToAdaptedLetters p g N κ (standardSymplecticElement ℤ g) =
      ∑ a, ∑ b, IntAdaptedSymplecticCoeff p g N κ a b • (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) := by
  simp only [standardSymplecticElement, map_sum, map_sub, map_mul, sig_iota, sum_smul_iota_mul_sum_smul_iota]
  simp only [← Finset.sum_sub_distrib, ← sub_smul]
  simp only [IntAdaptedSymplecticCoeff, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

omit [Fact p.Prime] in
theorem commutator_iota_eq_sum_hyperbolicCoeff (hg : 1 ≤ g) :
    FreeAlgebra.ι ℤ (⟨0, hg⟩, true) * FreeAlgebra.ι ℤ (⟨0, hg⟩, false) -
      FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true) =
      ∑ a : SL g, ∑ b : SL g, (HyperbolicCoeff g hg a b) • (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) := by
  have h : ∀ a b : SL g, (HyperbolicCoeff g hg a b) • (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) =
      (if b = (⟨0, hg⟩, false) then (if a = (⟨0, hg⟩, true) then
        FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b else 0) else 0) -
      (if b = (⟨0, hg⟩, true) then (if a = (⟨0, hg⟩, false) then
        FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b else 0) else 0) := by
    intro a b; unfold HyperbolicCoeff; split_ifs <;> simp_all
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]


theorem intAdaptedSymplecticCoeff_congr_mod_pow (hg : 2 ≤ g) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))
    (hκ : S2Adapted p g hg κ) (N : ℕ) (a b : SL g) :
    ∃ t : ℤ, HyperbolicCoeff g (by omega) a b + (if a.1 = ⟨0, by omega⟩ ∨ b.1 = ⟨0, by omega⟩ then 0
      else padicIntRepresentative p N (AdaptedSymplecticCoeff p g κ a b)) = IntAdaptedSymplecticCoeff p g N κ a b + (p : ℤ) ^ N * t := by
  apply exists_eq_add_pow_mul_of_zmod_eq p N
  have hC : ((IntAdaptedSymplecticCoeff p g N κ a b : ℤ) : ZMod (p ^ N)) =
      PadicInt.toZModPow N (AdaptedSymplecticCoeff p g κ a b) := by
    simp only [IntAdaptedSymplecticCoeff, AdaptedSymplecticCoeff, Int.cast_sum, Int.cast_sub, Int.cast_mul, cast_padicIntRepresentative,
      map_sum, map_sub, map_mul]
  rw [hC]
  by_cases hab : a.1 = ⟨0, by omega⟩ ∨ b.1 = ⟨0, by omega⟩
  · rw [if_pos hab, add_zero, adaptedSymplecticCoeff_eq_hyperbolicCoeff p g hg κ hκ a b hab, map_intCast]
  · have hH : HyperbolicCoeff g (by omega) a b = 0 := by
      rw [not_or] at hab
      unfold HyperbolicCoeff
      rw [if_neg, if_neg] <;> rintro ⟨rfl, -⟩ <;> exact hab.1 rfl
    rw [if_neg hab, hH, zero_add, cast_padicIntRepresentative]

theorem mk_adaptedSymplecticElement_eq_standard (hg : 2 ≤ g) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))
    (hκ : S2Adapted p g hg κ) (w n N : ℕ) (hnN : n ≤ N) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (adaptedSymplecticElement p N g (by omega) κ)) = SurfaceWordRing.mk p g w n (standardSymplecticElement ℤ g) := by
  choose t ht using intAdaptedSymplecticCoeff_congr_mod_pow p g hg κ hκ N
  simp only [AdaptedSymplecticCoeff] at ht
  have e : adaptedSymplecticElement p N g (by omega) κ = ToAdaptedLetters p g N κ (standardSymplecticElement ℤ g) +
      (p : ℤ) ^ N • ∑ a, ∑ b, t a b • (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) := by
    rw [toAdaptedLetters_standardSymplecticElement, adaptedSymplecticElement, commutator_iota_eq_sum_hyperbolicCoeff g (by omega)]
    simp only [← Finset.sum_add_distrib, ← add_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [ht a b]
  rw [e, map_add, map_add, back_sig p g w n N hnN, map_zsmul,
    surfaceRing_mk_prime_pow_smul_eq_zero p g w n N hnN, add_zero]
end

end MagnusRankThree
end PadicSections
