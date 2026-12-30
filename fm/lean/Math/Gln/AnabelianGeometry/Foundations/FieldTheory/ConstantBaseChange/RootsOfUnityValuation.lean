import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.Statement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem finite_setOf_pow_eq_self₃ {E : Type} [Field E] (m : ℕ) (hm : 2 ≤ m) :
    {x : E | x ^ m = x}.Finite := by
  classical
  have h0 : (X ^ m - X : E[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero E (by omega)
  refine (((X ^ m - X : E[X]).roots.toFinset).finite_toSet).subset ?_
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots h0]
  simp [hx]

theorem two_le_prime_pow₂ {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) : 2 ≤ p ^ n :=
  le_trans hp.two_le (Nat.le_self_pow (by omega) p)

theorem finiteDimensional_constantExtension {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (p n : ℕ)
    (hp : p.Prime) (hn : 1 ≤ n) [FiniteDimensional K' K2] :
    FiniteDimensional K' (constantExtensionInClosure K2 p n) := by
  have hfin : {x : Cl K' | x ^ (p ^ n) = x}.Finite :=
    finite_setOf_pow_eq_self₃ (p ^ n) (two_le_prime_pow₂ hp hn)
  have : Finite {x : Cl K' | x ^ (p ^ n) = x} := hfin.to_subtype
  have hint : ∀ x ∈ {x : Cl K' | x ^ (p ^ n) = x}, IsIntegral K' x := by
    intro x hx
    apply IsAlgebraic.isIntegral
    refine ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_sub_X_ne_zero K' (by
      have := two_le_prime_pow₂ hp hn; omega), ?_⟩
    simp only [map_sub, map_pow, aeval_X]
    exact sub_eq_zero.2 hx
  have : FiniteDimensional K' (IntermediateField.adjoin K' {x : Cl K' | x ^ (p ^ n) = x}) :=
    IntermediateField.finiteDimensional_adjoin hint
  exact IntermediateField.finiteDimensional_sup _ _

theorem mem_constantExtension_of_pow_eq_self {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (p n : ℕ)
    (x : Cl K') (hx : x ^ (p ^ n) = x) : x ∈ constantExtensionInClosure K2 p n :=
  (le_sup_right : IntermediateField.adjoin K' _ ≤ constantExtensionInClosure K2 p n)
    (IntermediateField.subset_adjoin K' _ hx)

theorem pow_pow_mul_eq_self_of_fixed₃ {E : Type} [Field E] (p m t : ℕ) (a : E) (ha : a ^ (p ^ m) = a) :
    a ^ (p ^ (m * t)) = a := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, ha]

theorem valuation_eq_one_of_pow_eq_self₅ {M : Type} [Field M] (w : ValuationSubring M) (a : M) (N : ℕ)
    (hN : 2 ≤ N) (ha : a ^ N = a) (h0 : a ≠ 0) : w.valuation a = 1 := by
  have h1 := mem_of_pow_eq_self_of_two_le w a N hN ha
  have h2 : a⁻¹ ∈ w := mem_of_pow_eq_self_of_two_le w a⁻¹ N hN (by rw [inv_pow, ha])
  apply le_antisymm ((w.valuation_le_one_iff _).2 h1)
  have h3 := (w.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at h3
  have h4 : w.valuation a ≠ 0 := by simpa using h0
  exact (inv_le_one₀ (pos_iff_ne_zero.2 h4)).1 h3

end KummerReductionSourceData
end G
end PadicSections
