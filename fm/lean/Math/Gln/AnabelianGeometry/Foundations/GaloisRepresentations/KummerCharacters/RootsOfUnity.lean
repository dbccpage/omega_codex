import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FrobeniusRootsOfUnity

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open IntermediateField

theorem exists_not_dvd_pow_eq_one_of_isAlgebraic {ka k : Type} [Field ka] [Finite ka] [Field k] [Algebra ka k] [Algebra.IsAlgebraic ka k]
    (p : ℕ) [Fact p.Prime] [CharP ka p] (c : k) (hc : c ≠ 0) : ∃ M, 0 < M ∧ ¬ p ∣ M ∧ c ^ M = 1 := by
  have hint : IsIntegral ka c := (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  have : FiniteDimensional ka ka⟮c⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : Finite ka⟮c⟯ := Module.finite_of_finite ka
  have := Fintype.ofFinite ka⟮c⟯
  have : CharP ka⟮c⟯ p := charP_of_injective_algebraMap (algebraMap ka ka⟮c⟯).injective p
  obtain ⟨n, hpn, hcard⟩ := FiniteField.card ka⟮c⟯ p
  have hc' : (⟨c, IntermediateField.mem_adjoin_simple_self ka c⟩ : ka⟮c⟯) ≠ 0 := by
    intro h; exact hc (congrArg Subtype.val h)
  have h1 := FiniteField.pow_card_sub_one_eq_one _ hc'
  have hp := (Fact.out : p.Prime)
  have hpn1 : 1 ≤ p ^ (n : ℕ) := Nat.one_le_pow _ _ hp.pos
  have hge : 2 ≤ p ^ (n : ℕ) := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (n : ℕ) := Nat.pow_le_pow_right hp.pos n.2
  refine ⟨Fintype.card ka⟮c⟯ - 1, by rw [hcard]; omega, ?_, ?_⟩
  · rw [hcard]
    intro hd
    have h2 : p ∣ p ^ (n : ℕ) := dvd_pow_self p n.ne_zero
    have : p ∣ p ^ (n : ℕ) - (p ^ (n : ℕ) - 1) := Nat.dvd_sub h2 hd
    rw [Nat.sub_sub_self hpn1] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · exact congrArg Subtype.val h1

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
