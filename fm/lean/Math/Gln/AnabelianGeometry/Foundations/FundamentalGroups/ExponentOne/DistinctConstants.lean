import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerCharacterReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.DegreeUniqueness

noncomputable section

namespace PadicSections
namespace G

theorem variableNotConstant_holds : VariableNotConstant₂ := by
  intro p _ c hc h
  obtain ⟨k, hk, hkc⟩ := hc
  have hzc : HE.ratFuncVariableInClosure (F := ZMod p) = c := sub_eq_zero.mp h
  rw [← hzc] at hkc
  have h1 : (RatFunc.X : RatFunc (ZMod p)) ^ (p ^ k) = RatFunc.X := by
    apply (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective
    rw [map_pow]; exact hkc
  have h2 : (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ k) = Polynomial.X := by
    apply IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    rw [map_pow, RatFunc.algebraMap_X]; exact h1
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h3
  have : 2 ≤ p ^ k := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hk
  omega

theorem existsDistinctConstants_holds : ExistsDistinctConstants := by
  intro p _ m
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set N := m + 1 with hN
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective p
  have := neZero_natCast_pow_sub_one p (HE.Cl (RatFunc (ZMod p))) N (by omega)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl (RatFunc (ZMod p))) (p ^ N - 1)
  have norms_le_uniformBound : m < p ^ N - 1 := by
    rw [hN]
    have : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    have : 2 ^ (m + 1) ≤ p ^ (m + 1) := Nat.pow_le_pow_left hp2 _
    omega
  have hq : ζ ^ (p ^ N) = ζ := by
    have h1' : 1 ≤ p ^ N := Nat.one_le_pow _ _ (by omega)
    have : p ^ N = (p ^ N - 1) + 1 := by omega
    rw [this, pow_succ, hζ.pow_eq_one, one_mul]
  refine ⟨fun i => ζ ^ (i : ℕ), ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hζ.pow_inj (by omega) (by omega) hij)
  · intro i
    refine ⟨N, by omega, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, hq]

end G
end PadicSections
