import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummer.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Subfields
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.AlgebraicResidues
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.PlacesAndDivisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_comap_eq_one_iff₃ {E E' : Type} [Field E] [Field E'] (f : E →+* E')
    (R : ValuationSubring E') (a : E) :
    (R.comap f).valuation a = 1 ↔ R.valuation (f a) = 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  have hfa : f a ≠ 0 := (_root_.map_ne_zero f).2 ha
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_of_val_one _ h
    refine valuation_eq_one_of_mem_of_inv_mem₂₁ R hfa h1 ?_
    rw [← map_inv₀]
    exact h2
  · intro h
    obtain ⟨h1, h2⟩ := mem_of_val_one _ h
    refine valuation_eq_one_of_mem_of_inv_mem₂₁ _ ha h1 ?_
    show f a⁻¹ ∈ R
    rw [map_inv₀]
    exact h2

theorem keep_val {F E : Type} [Field F] [Field E] [Algebra F E]
    (W : ValuationSubring E) (σ : E ≃ₐ[F] E) (hσ : ∀ a, σ a ∈ W ↔ a ∈ W) (n : ℕ) (hn : 0 < n)
    (hpow : ∀ a, (σ ^ n) a = a) (x : E) : W.valuation (σ x) = W.valuation x := by
  have hcomap : W.comap (σ : E →+* E) = W := by
    ext a
    rw [ValuationSubring.mem_comap]
    exact hσ a
  have hle : ∀ a b, W.valuation (σ a) ≤ W.valuation (σ b) ↔ W.valuation a ≤ W.valuation b := by
    intro a b
    have := valuation_comap_le_iff₅ (σ : E →+* E) W a b
    rw [hcomap] at this
    exact this.symm
  have hlt : ∀ a b, W.valuation (σ a) < W.valuation (σ b) ↔ W.valuation a < W.valuation b := by
    intro a b
    rw [← not_le, ← not_le, hle]
  have hit : ∀ (a : E) (m : ℕ), (σ ^ (m + 1)) a = σ ((σ ^ m) a) := by
    intro a m
    rw [pow_succ', AlgEquiv.mul_apply]
  have key : ∀ a : E, ¬ W.valuation (σ a) < W.valuation a := by
    intro a h
    have hall : ∀ m : ℕ, W.valuation ((σ ^ (m + 1)) a) < W.valuation a := by
      intro m
      induction m with
      | zero => simpa using h
      | succ m ih =>
        rw [hit]
        exact lt_trans ((hlt _ _).2 ih) h
    have := hall (n - 1)
    rw [Nat.sub_add_cancel hn, hpow] at this
    exact lt_irrefl _ this
  have key2 : ∀ a : E, ¬ W.valuation a < W.valuation (σ a) := by
    intro a h
    have hall : ∀ m : ℕ, W.valuation a < W.valuation ((σ ^ (m + 1)) a) := by
      intro m
      induction m with
      | zero => simpa using h
      | succ m ih =>
        rw [hit]
        exact lt_trans h ((hlt _ _).2 ih)
    have := hall (n - 1)
    rw [Nat.sub_add_cancel hn, hpow] at this
    exact lt_irrefl _ this
  exact le_antisymm (not_lt.1 (key2 x)) (not_lt.1 (key x))

end G
end PadicSections

end
