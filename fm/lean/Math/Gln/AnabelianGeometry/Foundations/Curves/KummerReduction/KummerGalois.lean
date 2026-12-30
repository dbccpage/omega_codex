import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem isGalois_of_kummer_generator {E F F' : Type} [Field E] [Field F] [Field F'] [Algebra E F] [Algebra F F']
    (hE : IsAlgClosed E) (N : ℕ) (hNE : (N : E) ≠ 0) (hN : 0 < N) (y : F') (f : F) (hf : f ≠ 0)
    (hy : y ^ N = algebraMap F F' f) (hgen : IntermediateField.adjoin F ({y} : Set F') = ⊤)
    (hdeg : Module.finrank F F' = N) :
    ∃ _ : FiniteDimensional F F', IsGalois F F' := by
  have hFD : FiniteDimensional F F' := Module.finite_of_finrank_pos (hdeg ▸ hN)
  refine ⟨hFD, ?_⟩
  have : NeZero (N : E) := ⟨hNE⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E N
  have hζF : IsPrimitiveRoot (algebraMap E F ζ) N := hζ.map_of_injective (algebraMap E F).injective
  have hK : (primitiveRoots (Module.finrank F F') F).Nonempty :=
    ⟨_, (mem_primitiveRoots (hdeg ▸ hN)).2 (hdeg ▸ hζF)⟩
  have hy' : y ^ Module.finrank F F' = algebraMap F F' f := by rw [hdeg]; exact hy
  have := isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top hK hy' hgen
  have hNF : ((Module.finrank F F' : ℕ) : F) ≠ 0 := by
    rw [hdeg]
    have : ((N : ℕ) : F) = algebraMap E F (N : E) := by simp
    rw [this]
    exact (map_ne_zero (algebraMap E F)).2 hNE
  exact IsGalois.of_separable_splitting_field (separable_X_pow_sub_C f hNF hf)

theorem irreducible_X_pow_sub_C_of_finrank_eq {K L : Type} [Field K] [Field L] [Algebra K L] (N : ℕ) (hN : 0 < N)
    (c : K) (z : L) (hz : z ^ N = algebraMap K L c)
    (hadj : IntermediateField.adjoin K ({z} : Set L) = ⊤) (hfin : Module.finrank K L = N) :
    Irreducible (X ^ N - C c) := by
  have hFD : FiniteDimensional K L := Module.finite_of_finrank_pos (hfin ▸ hN)
  have hint : IsIntegral K z := .of_finite K z
  have hdeg : (minpoly K z).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank hint, hadj, IntermediateField.finrank_top', hfin]
  have hp : (X ^ N - C c : K[X]).Monic := monic_X_pow_sub_C c hN.ne'
  have hroot : aeval z (X ^ N - C c : K[X]) = 0 := by
    simp [hz]
  have hdvd : minpoly K z ∣ X ^ N - C c := minpoly.dvd K z hroot
  have heq : X ^ N - C c = minpoly K z :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hp hdvd
      (by rw [natDegree_X_pow_sub_C, hdeg])
  rw [heq]
  exact minpoly.irreducible hint

theorem algebra_adjoin_eq_top_of_finrank_eq {K L : Type} [Field K] [Field L] [Algebra K L] (N : ℕ) (hN : 0 < N)
    (z : L) (hadj : IntermediateField.adjoin K ({z} : Set L) = ⊤)
    (hfin : Module.finrank K L = N) : Algebra.adjoin K {z} = ⊤ := by
  have hFD : FiniteDimensional K L := Module.finite_of_finrank_pos (hfin ▸ hN)
  have hint : IsIntegral K z := .of_finite K z
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hadj]
  rfl

theorem natCast_ne_zero_of_ringChar_eq {E k : Type} [Field E] [Field k] (h : ringChar E = ringChar k) (N : ℕ)
    (hk : (N : k) ≠ 0) : (N : E) ≠ 0 := by
  intro hE
  apply hk
  rw [ringChar.spec] at hE ⊢
  rwa [← h]

end G
end PadicSections
