import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.MinpolyDegree

namespace PadicSections
namespace G
namespace ConstantFieldFinite

open Polynomial IntermediateField

variable {ka E E₁ : Type} [Field ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁]
  [Algebra ka E₁] [IsScalarTower ka E E₁]

theorem deg_le (hcl : ∀ a : E, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka E))
    [FiniteDimensional E E₁] {x : E₁} (hx : IsAlgebraic ka x) :
    (minpoly ka x).natDegree ≤ Module.finrank E E₁ := by
  let Ω := AlgebraicClosure E₁
  have : IsScalarTower ka E Ω := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply ka E₁ Ω, IsScalarTower.algebraMap_apply ka E E₁,
      ← IsScalarTower.algebraMap_apply E E₁ Ω]
  have hθ : IsIntegral ka (algebraMap E₁ Ω x) :=
    hx.isIntegral.map (IsScalarTower.toAlgHom ka E₁ Ω)
  have h := ConstantMinpolyDegree.deg_eq (K := E) hcl hθ
  rw [minpoly.algebraMap_eq (algebraMap E₁ Ω).injective,
    minpoly.algebraMap_eq (algebraMap E₁ Ω).injective] at h
  rw [← h]
  exact minpoly.natDegree_le x

theorem pow_fact [Finite ka] (hcl : ∀ a : E, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka E))
    [FiniteDimensional E E₁] {x : E₁} (hx : IsAlgebraic ka x) :
    x ^ (Nat.card ka ^ (Module.finrank E E₁).factorial) = x := by
  have := Fintype.ofFinite ka
  have hxi : IsIntegral ka x := hx.isIntegral
  have hfd : FiniteDimensional ka ka⟮x⟯ := adjoin.finiteDimensional hxi
  have hfin : Finite ka⟮x⟯ := Module.finite_of_finite ka
  have := Fintype.ofFinite ka⟮x⟯
  have hd := adjoin.finrank hxi
  have hle := deg_le hcl hx
  have hpos : 0 < Module.finrank ka ka⟮x⟯ := Module.finrank_pos
  have hdvd : Module.finrank ka ka⟮x⟯ ∣ (Module.finrank E E₁).factorial :=
    Nat.dvd_factorial hpos (hd ▸ hle)
  obtain ⟨m, hm⟩ := hdvd
  have hcard : Fintype.card ka⟮x⟯ = Fintype.card ka ^ Module.finrank ka ka⟮x⟯ :=
    Module.card_eq_pow_finrank
  have h1 : (AdjoinSimple.gen ka x) ^ (Fintype.card ka⟮x⟯ ^ m) = AdjoinSimple.gen ka x :=
    FiniteField.pow_card_pow m _
  have h2 := congrArg (fun y : ka⟮x⟯ => (y : E₁)) h1
  simp only [SubmonoidClass.coe_pow, AdjoinSimple.coe_gen] at h2
  rw [hm, pow_mul, Nat.card_eq_fintype_card, ← hcard]
  exact h2

theorem const_finite [Finite ka] (hcl : ∀ a : E, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka E))
    [FiniteDimensional E E₁] : Finite (algebraicClosure ka E₁) := by
  classical
  set N := Nat.card ka ^ (Module.finrank E E₁).factorial
  have hN : 1 < N := by
    have : 1 < Nat.card ka := Finite.one_lt_card
    exact Nat.one_lt_pow (Nat.factorial_pos _).ne' this
  have hp : (X ^ N - X : E₁[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero E₁ hN
  refine Finite.of_injective (β := ((X ^ N - X : E₁[X]).roots.toFinset : Set E₁))
    (fun y => ⟨(y : E₁), ?_⟩) (fun y z h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have hy : IsAlgebraic ka (y : E₁) := mem_algebraicClosure_iff.1 y.2
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def, eval_sub,
    eval_pow, eval_X]
  rw [pow_fact hcl hy, sub_self]

end ConstantFieldFinite
end G
end PadicSections
