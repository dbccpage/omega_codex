import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.CocyclePower
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.Uniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.RootStatement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {p : ℕ} {F : Type} [Field F] {c : F}

def threePointLinearFactor (c : F) : Fin 3 → RatFunc F
  | 0 => RatFunc.X
  | 1 => RatFunc.X - 1
  | 2 => RatFunc.X - RatFunc.C c

theorem fF_eq_algebraMap_threePointLinearFactor (w : Fin 3) :
    fF c w = algebraMap (RatFunc F) (Cl (RatFunc F)) (threePointLinearFactor c w) := by
  fin_cases w
  · rfl
  · simp [fF, threePointLinearFactor, ratFuncVariableInClosure]
  · simp only [fF, threePointLinearFactor, ratFuncVariableInClosure, map_sub]
    congr 1

theorem threePointLinearFactor_ne (w : Fin 3) : threePointLinearFactor c w ≠ 0 := by
  have hinj := IsFractionRing.injective (Polynomial F) (RatFunc F)
  fin_cases w
  · exact RatFunc.X_ne_zero
  · intro h
    have : algebraMap (Polynomial F) (RatFunc F) (Polynomial.X - Polynomial.C 1) = 0 := by
      simpa [RatFunc.algebraMap_X, threePointLinearFactor] using h
    exact Polynomial.X_sub_C_ne_zero 1 ((map_eq_zero_iff _ hinj).1 this)
  · intro h
    have : algebraMap (Polynomial F) (RatFunc F) (Polynomial.X - Polynomial.C c) = 0 := by
      simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C, threePointLinearFactor] using h
    exact Polynomial.X_sub_C_ne_zero c ((map_eq_zero_iff _ hinj).1 this)

theorem exists_root_threePointLinearFactor [Finite F] [CharP F p] (hM : TameCoverOfLine.RootsMemTameExtension) (hp : p.Prime) (hc0 : c ≠ 0)
    (hc1 : c ≠ 1) {N : ℕ} (hN : 1 ≤ N) (hpN : ¬ p ∣ N) (w : Fin 3) {y : Cl (RatFunc F)}
    (hy : y ^ N = fF c w) :
    ∃ ym : MaximalSolvablePrimeToPExtension₂ p c, (ym : Cl (RatFunc F)) = y ∧
      ym ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) (threePointLinearFactor c w) := by
  refine ⟨⟨y, hM p hp F c hc0 hc1 N hN hpN w y hy⟩, rfl, ?_⟩
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact hy.trans (fF_eq_algebraMap_threePointLinearFactor w)

end KummerReductionSourceData
end G
end PadicSections
