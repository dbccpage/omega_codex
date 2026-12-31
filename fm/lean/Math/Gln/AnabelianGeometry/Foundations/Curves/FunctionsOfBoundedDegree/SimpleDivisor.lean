import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.DescentStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Discreteness
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.PoleFunctions

noncomputable section

namespace PadicSections
namespace G
namespace SimplePoleMembership

open B Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem inv_not_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (h0 : γ ≠ 0) (h1 : γ < 1) :
    ¬ γ⁻¹ ≤ 1 := by
  intro h
  have e : γ * γ⁻¹ = 1 := mul_inv_cancel₀ h0
  have : (1 : Γ) ≤ γ := by
    calc (1 : Γ) = γ * γ⁻¹ := e.symm
      _ ≤ γ := mul_le_of_le_one_right' h
  exact absurd h1 (not_lt.2 this)

theorem mem_simple (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {A B : HPlace k F} (hAB : A ≠ B)
    {f : F} (hf : IsDivOf k F f (Finsupp.single A 1 - Finsupp.single B 1)) (V : HPlace k F) :
    (f ∈ V.1 ↔ V ≠ B) ∧ (f⁻¹ ∈ V.1 ↔ V ≠ A) := by
  obtain ⟨t, ht⟩ := hu V
  have h0 := Voc_unif_ne_zero V ht
  have h1 := ht.1
  have hv := hf V t ht
  rw [← V.1.valuation_le_one_iff, ← V.1.valuation_le_one_iff, map_inv₀, hv]
  by_cases hA : V = A
  · subst hA
    have e : ((Finsupp.single V (1:ℤ) - Finsupp.single B 1 : HDiv k F) V) = 1 := by
      simp [Finsupp.single_apply, hAB]
    rw [e, zpow_one]
    exact ⟨⟨fun _ => hAB, fun _ => h1.le⟩, ⟨fun h => absurd h (inv_not_le h0 h1), fun h => absurd rfl h⟩⟩
  · by_cases hB : V = B
    · subst hB
      have e : ((Finsupp.single A (1:ℤ) - Finsupp.single V 1 : HDiv k F) V) = -1 := by
        simp [Finsupp.single_apply, Ne.symm hA]
      rw [e, zpow_neg, zpow_one, inv_inv]
      exact ⟨⟨fun h => absurd h (inv_not_le h0 h1), fun h => absurd rfl h⟩, ⟨fun _ => hA, fun _ => h1.le⟩⟩
    · have e : ((Finsupp.single A (1:ℤ) - Finsupp.single B 1 : HDiv k F) V) = 0 := by
        simp [Finsupp.single_apply, Ne.symm hA, Ne.symm hB]
      rw [e, zpow_zero, inv_one]
      exact ⟨⟨fun _ => hB, fun _ => le_rfl⟩, ⟨fun _ => hA, fun _ => le_rfl⟩⟩

end SimplePoleMembership
end G
end PadicSections
