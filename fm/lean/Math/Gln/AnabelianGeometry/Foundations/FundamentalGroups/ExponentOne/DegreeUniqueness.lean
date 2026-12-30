import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.GeometricReduction

noncomputable section

namespace PadicSections
namespace G

theorem neZero_natCast_pow_sub_one (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (n : ℕ)
    (hn : n ≠ 0) : NeZero (((p ^ n - 1 : ℕ) : E)) := by
  refine ⟨?_⟩
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [Nat.cast_sub h1, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hn, Nat.cast_one, zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

theorem pow_lt_pow_sub_one (p n v : ℕ) (hp : 2 ≤ p) (hn : 2 ≤ n) (hv : v < n) :
    p ^ v < p ^ n - 1 := by
  have h1 : p ^ v ≤ p ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : p ^ n = p * p ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : 2 ≤ p ^ (n - 1) := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 * p ^ (n - 1) ≤ p * p ^ (n - 1) := Nat.mul_le_mul_right _ hp
  omega

theorem automorphismDegreeUnique_holds : AutomorphismDegreeUnique := by
  intro p _ E _ _ g x y hx hy n
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  apply ZMod.val_injective
  have hxv : (x.1 n).val < (n : ℕ) := ZMod.val_lt _
  have hyv : (y.1 n).val < (n : ℕ) := ZMod.val_lt _
  by_cases h1 : (n : ℕ) = 1
  · omega
  have hn2 : 2 ≤ (n : ℕ) := by have := n.pos; omega
  have : CharP (HE.Cl E) p := charP_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective p
  have := neZero_natCast_pow_sub_one p (HE.Cl E) n (by omega)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl E) (p ^ (n : ℕ) - 1)
  have hq : ζ ^ (p ^ (n : ℕ)) = ζ := by
    have h1' : 1 ≤ p ^ (n : ℕ) := Nat.one_le_pow _ _ (by omega)
    have : p ^ (n : ℕ) = (p ^ (n : ℕ) - 1) + 1 := by omega
    rw [this, pow_succ, hζ.pow_eq_one, one_mul]
  have hk : ζ ∈ HE.kSet (K := E) p := ⟨n, n.pos, hq⟩
  have e1 := hx n ζ hk hq
  have e2 := hy n ζ hk hq
  have := hζ.pow_inj (pow_lt_pow_sub_one p n _ hp2 hn2 hxv) (pow_lt_pow_sub_one p n _ hp2 hn2 hyv)
    (e1.symm.trans e2)
  exact Nat.pow_right_injective hp2 this

end G
end PadicSections
