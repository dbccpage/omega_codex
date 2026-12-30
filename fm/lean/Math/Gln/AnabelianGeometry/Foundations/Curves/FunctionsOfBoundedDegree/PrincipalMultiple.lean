import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.GenusZero
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.ZeroCount
import Gln.AnabelianGeometry.Foundations.Curves.PoleNumbers.WeierstrassGapCount
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.ExactPoleProducts
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard

noncomputable section

namespace PadicSections
namespace G
namespace ZeroPoleDistinct

open B Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ne_of_zero_pole {P P₀ : HPlace k F} {f : F} (h : MultiplicityOne₂.HasOnlyZeroAndOnlyPole P P₀ f) : P ≠ P₀ := by
  rintro rfl
  have h1 := ((h.2 P).1).2 rfl
  have h2 := ((h.2 P).2).2 rfl
  rcases P.1.mem_or_inv_mem f with h3 | h3
  · exact h1 h3
  · exact h2 h3

theorem key1 (hk : IsAlgClosed k) (hF : IsFunField k F) {P P₀ : HPlace k F} {f : F}
    (hZ : MultiplicityOne₂.HasOnlyZeroAndOnlyPole P P₀ f) : ∃ a : ℤ, a ≠ 0 ∧ |a| ≤ (UltralimitFunctionField.functionDegree₂ k F f : ℤ) ∧
      a • (Finsupp.single P (1:ℤ) - Finsupp.single P₀ 1 : HDiv k F) ∈ Prin k F := by
  have := hk
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := V.CBaseT_base k F hF
  have hDP := V.principal_degree_zero_of_riemannRoch V.CBaseT_base PadicSections.K.riemannRoch_by_repartitions k F hF
  have hne := ne_of_zero_pole hZ
  have hf0 := hZ.1
  obtain ⟨E, hE⟩ := hdiv f hf0
  have hEP : E ∈ Prin k F := ⟨f, hf0, hE⟩
  have hEV : ∀ V, V ≠ P → V ≠ P₀ → E V = 0 := by
    intro V h1 h2
    obtain ⟨t, ht⟩ := hu V
    have hm : f ∈ V.1 := by
      by_contra hc; exact h2 (((hZ.2 V).1).1 hc)
    have hm' : f⁻¹ ∈ V.1 := by
      by_contra hc; exact h1 (((hZ.2 V).2).1 hc)
    have hv := K.HyperellipticPrincipalDivisors.val_eq_one V hm hm' hf0
    rw [hE V t ht, ← zpow_zero (V.1.valuation t)] at hv
    exact K.HyperellipticPrincipalDivisors.unif_zpow_inj V ht hv
  have hsplit : E = Finsupp.single P (E P) + Finsupp.single P₀ (E P₀) := by
    ext V
    by_cases h1 : V = P
    · subst h1; simp [Finsupp.single_apply, hne]
    · by_cases h2 : V = P₀
      · subst h2; simp [Finsupp.single_apply, Ne.symm hne]
      · simp [Finsupp.single_apply, Ne.symm h1, Ne.symm h2, hEV V h1 h2]
  have hdeg0 := hDP E hEP
  have hsum : E P + E P₀ = 0 := by
    rw [deg_eq_sum_of_isAlgClosed hF, hsplit, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hdeg0
    simpa [Finsupp.single_apply, hne, Ne.symm hne] using hdeg0
  have hEa : E = E P • (Finsupp.single P (1:ℤ) - Finsupp.single P₀ 1 : HDiv k F) := by
    ext V
    by_cases h1 : V = P
    · subst h1; simp [Finsupp.single_apply, hne]
    · by_cases h2 : V = P₀
      · subst h2; simp [Finsupp.single_apply, Ne.symm hne]; omega
      · simp [Finsupp.single_apply, Ne.symm h1, Ne.symm h2, hEV V h1 h2]
  have ha0 : E P ≠ 0 := by
    intro h0
    have hz : E P₀ = 0 := by omega
    obtain ⟨t, ht⟩ := hu P₀
    have hv := hE P₀ t ht
    rw [hz, zpow_zero] at hv
    exact ((hZ.2 P₀).1.2 rfl) ((P₀.1.valuation_le_one_iff f).1 hv.le)
  have hpole := PowerDifferenceZeroBound.pole_sum_le hF hf0 hE
  have hmemP : P ∈ E.support := Finsupp.mem_support_iff.2 ha0
  have hmemP₀ : P₀ ∈ E.support := Finsupp.mem_support_iff.2 (by omega)
  have hA := (Finset.single_le_sum (f := fun V => max 0 (-E V)) (fun _ _ => le_max_left _ _) hmemP).trans
    (le_of_eq rfl) |>.trans hpole
  have hB := (Finset.single_le_sum (f := fun V => max 0 (-E V)) (fun _ _ => le_max_left _ _) hmemP₀).trans
    (le_of_eq rfl) |>.trans hpole
  have hA' := (le_max_right 0 (-E P)).trans hA
  have hB' := (le_max_right 0 (-E P₀)).trans hB
  refine ⟨E P, ha0, abs_le.2 ⟨by omega, by omega⟩, ?_⟩
  rw [← hEa]
  exact hEP

end ZeroPoleDistinct
end G
end PadicSections
