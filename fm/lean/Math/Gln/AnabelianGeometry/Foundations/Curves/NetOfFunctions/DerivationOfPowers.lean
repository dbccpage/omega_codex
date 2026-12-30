import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.ChoiceOfNet
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.DecompositionUniqueness

namespace PadicSections
namespace G
open PadicSections.B PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mul_derivation_pow_of_derivation_eq_one (δ : Derivation k F F) (s : F) (hs : δ s = 1) (j : ℕ) :
    s * δ (s ^ j) = (j : F) * s ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, hs, smul_eq_mul, smul_eq_mul]
    calc s * (s ^ n * 1 + s * δ (s ^ n)) = s ^ n * s + s * (s * δ (s ^ n)) := by ring
      _ = _ := by rw [ih]; push_cast; ring

theorem sq_mul_derivation_derivation_pow (δ : Derivation k F F) (s : F) (hs : δ s = 1) (j : ℕ) :
    s ^ 2 * δ (δ (s ^ j)) = (j : F) * ((j : F) - 1) * s ^ j := by
  have h1 := mul_derivation_pow_of_derivation_eq_one δ s hs j
  have h2 : δ (s * δ (s ^ j)) = δ ((j : F) * s ^ j) := by rw [h1]
  rw [Derivation.leibniz, hs, smul_eq_mul, smul_eq_mul, mul_one] at h2
  have h3 : δ ((j : F) * s ^ j) = (j : F) * δ (s ^ j) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have : δ (j : F) = 0 := by
      have := δ.map_algebraMap (j : k)
      simpa using this
    rw [this]; ring
  rw [h3] at h2
  have h4 : s * δ (δ (s ^ j)) = ((j : F) - 1) * δ (s ^ j) := by linear_combination h2
  calc s ^ 2 * δ (δ (s ^ j)) = s * (s * δ (δ (s ^ j))) := by ring
    _ = ((j : F) - 1) * (s * δ (s ^ j)) := by rw [h4]; ring
    _ = _ := by rw [h1]; ring

theorem derivation_pow_char_eq_zero₃ (δ : Derivation k F F) (p : ℕ) [CharP F p] (a : F) : δ (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]

theorem derivation_pow_char_mul (δ : Derivation k F F) (p : ℕ) [CharP F p] (a x : F) :
    δ (a ^ p * x) = a ^ p * δ x := by
  rw [Derivation.leibniz, derivation_pow_char_eq_zero₃ δ p, smul_zero, add_zero, smul_eq_mul]

end G
end PadicSections
