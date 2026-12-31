import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerAutomorphism.Constants
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerAutomorphism.Irreducible
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerAutomorphism.RootMultiplicityDivisibility

noncomputable section

namespace PadicSections
namespace G
namespace KummerExtensionFinrank

open Polynomial HE ConstantResidueUnique KummerConstantCompositum

variable (p : ℕ) [Fact p.Prime]

theorem quot_mem (P Q : Polynomial (kF p)) :
    P.eval₂ (kF p).subtype (cX p) / Q.eval₂ (kF p).subtype (cX p) ∈ RationalFunctionImage p :=
  ⟨algebraMap _ _ P / algebraMap _ _ Q, psi_div p P Q⟩

theorem irr (n : ℕ) (hn : 0 < n) (P Q : Polynomial (kF p)) (w₀ : kF p) (hQ : Q.eval w₀ ≠ 0)
    (hP : P ≠ 0) (hcop : n.Coprime (P.rootMultiplicity w₀)) :
    Irreducible (X ^ n - C (⟨_, quot_mem p P Q⟩ : RationalFunctionImage p)) := by
  apply IrreducibleXPowSubC.irr_of_val _ n hn
  intro d c hd _ hc
  obtain ⟨r, hr⟩ := c.2
  apply RootMultiplicityPowDvd.dvd_of_pow_eq P Q w₀ hQ hP n hn hcop d hd r
  apply (psi p).injective
  have h1 := congrArg Subtype.val hc
  simp only [IntermediateField.coe_pow] at h1
  rw [map_pow, map_pow, hr, psi_div]
  exact h1

theorem finrank_eq (n : ℕ) (hn : 0 < n) (P Q : Polynomial (kF p)) (w₀ : kF p)
    (hQ : Q.eval w₀ ≠ 0) (hP : P ≠ 0) (hcop : n.Coprime (P.rootMultiplicity w₀)) (y : RatFuncZModClosure p)
    (hy : y ^ n * Q.eval₂ (kF p).subtype (cX p) = P.eval₂ (kF p).subtype (cX p)) :
    Module.finrank (RationalFunctionImage p) (IntermediateField.adjoin (RationalFunctionImage p) {y}) = n := by
  have hQ0 : Q ≠ 0 := fun h => hQ (by simp [h])
  have hQe := ev_ne p hQ0
  have hroot : aeval y (X ^ n - C (⟨_, quot_mem p P Q⟩ : RationalFunctionImage p)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply]
    rw [sub_eq_zero, eq_div_iff hQe, hy]
  have hmon := monic_X_pow_sub_C (⟨_, quot_mem p P Q⟩ : RationalFunctionImage p) hn.ne'
  have hint : IsIntegral (RationalFunctionImage p) y := ⟨_, hmon, by rwa [← aeval_def]⟩
  rw [IntermediateField.adjoin.finrank hint,
    ← minpoly.eq_of_irreducible_of_monic (irr p n hn P Q w₀ hQ hP hcop) hroot hmon,
    natDegree_X_pow_sub_C]

end KummerExtensionFinrank
end G
end PadicSections
