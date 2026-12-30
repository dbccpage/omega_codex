import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.ResidueFieldMap

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section

variable {F F' : Type} [Field F] [Field F'] [Algebra F F'] {A : ValuationSubring F}
  {B : ValuationSubring F'} {Fb : Type} [Field Fb] (res : A →+* Fb)

theorem gauss_norm_valuation_sum_eq_max (hB : B.comap (algebraMap F F') = A) (hsurj : Function.Surjective res)
    (hres0 : ∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1) {l : ℕ} {f : F} (hf : f ∈ A)
    (hirr : Irreducible (X ^ l - C (res ⟨f, hf⟩))) {y : F'} (hyB : y ∈ B)
    (hy : y ^ l = algebraMap F F' f) (a : Fin l → F) (i₀ : Fin l) (hi₀ : a i₀ ≠ 0) :
    ∃ j, (∀ i, B.valuation (algebraMap F F' (a i)) ≤ B.valuation (algebraMap F F' (a j))) ∧
      B.valuation (∑ i, algebraMap F F' (a i) * y ^ (i : ℕ)) =
        B.valuation (algebraMap F F' (a j)) := by
  classical
  haveI : Nonempty (Fin l) := ⟨i₀⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => B.valuation (algebraMap F F' (a i))
  refine ⟨j, hj, ?_⟩
  have haj : a j ≠ 0 := by
    intro h0
    have h1 := hj i₀
    rw [h0, map_zero, map_zero, le_zero_iff, Valuation.zero_iff, map_eq_zero] at h1
    exact hi₀ h1
  set b : Fin l → F := fun i => a i / a j with hb
  have hbA : ∀ i, b i ∈ A := by
    intro i
    rw [← algebraMap_mem_iff_of_comap_eq hB, ← B.valuation_le_one_iff, map_div₀, map_div₀]
    exact div_le_one_of_le₀ (hj i) zero_le'
  have hsum : ∑ i, algebraMap F F' (a i) * y ^ (i : ℕ) =
      algebraMap F F' (a j) * ∑ i, algebraMap F F' (b i) * y ^ (i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul, hb]
    congr 2
    field_simp
  rw [hsum, map_mul]
  suffices h1 : B.valuation (∑ i, algebraMap F F' (b i) * y ^ (i : ℕ)) = 1 by rw [h1, mul_one]
  let yB : B := ⟨y, hyB⟩
  let bB : Fin l → A := fun i => ⟨b i, hbA i⟩
  let zB : B := ∑ i, ValuationOverInclusion hB (bB i) * yB ^ (i : ℕ)
  have hz : (zB : F') = ∑ i, algebraMap F F' (b i) * y ^ (i : ℕ) := by
    simp [zB, yB, bB]
  rw [← hz]
  by_contra hne
  have hlt : B.valuation (zB : F') < 1 := lt_of_le_of_ne (B.valuation_le_one zB) hne
  have hres : IsLocalRing.residue B zB = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((B.valuation_lt_one_iff _).2 hlt)
  have hsum2 : ∑ i, ResidueFieldMapOver res hB hsurj hres0 (res (bB i)) *
      (IsLocalRing.residue B yB) ^ (i : ℕ) = 0 := by
    rw [← hres]
    simp only [zB, map_sum, map_mul, map_pow, residueFieldMapOver_res]
  have ht : (IsLocalRing.residue B yB) ^ l = ResidueFieldMapOver res hB hsurj hres0 (res ⟨f, hf⟩) := by
    rw [residueFieldMapOver_res, ← map_pow]
    congr 1
    apply Subtype.ext
    simp [yB, hy]
  have := coeff_eq_zero_of_sum_root_pow_eq_zero (ResidueFieldMapOver res hB hsurj hres0) hirr ht (fun i => res (bB i)) hsum2 j
  have hbj : bB j = 1 := Subtype.ext (by simp [bB, hb, haj])
  simp [hbj] at this

end

end G
end PadicSections
