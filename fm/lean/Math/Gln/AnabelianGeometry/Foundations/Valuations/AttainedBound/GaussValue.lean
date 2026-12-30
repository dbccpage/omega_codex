import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormRelation
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

namespace PadicSections
namespace G

open MvPolynomial

theorem GrdNineARootGauss_exists {k : Type} [Field k] [IsAlgClosed k] (O : ValuationSubring k) {s : ℕ}
    (b : MvPolynomial (Fin s) k) : ∃ κ : k,
      (∀ y : Fin s → k, (∀ j, y j ∈ O) → O.valuation (eval y b) ≤ O.valuation κ) ∧
      ∃ y : Fin s → k, (∀ j, y j ∈ O) ∧ O.valuation (eval y b) = O.valuation κ := by
  by_cases hb : b = 0
  · exact ⟨0, fun y _ => by simp [hb], 0, fun _ => O.zero_mem, by simp [hb]⟩
  obtain ⟨a, ha, P₀, hP₀, hne⟩ := GrdNineADropRel_prim O b hb
  have key : ∀ yO : Fin s → O, a * eval (fun j => (yO j : k)) b = (eval yO P₀ : k) := by
    intro yO
    have h1 := map_eval O.subtype yO P₀
    rw [hP₀, map_mul, eval_C] at h1
    exact h1.symm
  have hva : O.valuation a ≠ 0 := by simpa using ha
  refine ⟨a⁻¹, ?_, ?_⟩
  · intro y hy
    have h2 := key (fun j => ⟨y j, hy j⟩)
    have h3 : O.valuation (a * eval y b) ≤ 1 := by
      rw [O.valuation_le_one_iff]; rw [h2]; exact SetLike.coe_mem _
    rw [show eval y b = a⁻¹ * (a * eval y b) by field_simp, map_mul]
    calc O.valuation a⁻¹ * O.valuation (a * eval y b) ≤ O.valuation a⁻¹ * 1 := by gcongr
      _ = O.valuation a⁻¹ := mul_one _
  · have : IsAlgClosed (IsLocalRing.ResidueField O) := GrdNineADropBasic_res_algClosed O
    obtain ⟨x, hx⟩ : ∃ x, eval x (map (IsLocalRing.residue O) P₀) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hne (MvPolynomial.funext (fun x => by rw [hc x, map_zero]))
    choose yO hyO using fun j => IsLocalRing.residue_surjective (R := O) (x j)
    refine ⟨fun j => (yO j : k), fun j => (yO j).2, ?_⟩
    have hres : IsLocalRing.residue O (eval yO P₀) ≠ 0 := by
      rw [map_eval]
      have : (IsLocalRing.residue O) ∘ yO = x := funext hyO
      rw [this]; exact hx
    have hunit : IsUnit (eval yO P₀) := by
      by_contra hu
      exact hres ((IsLocalRing.residue_eq_zero_iff _).2 hu)
    have hv1 : O.valuation (eval yO P₀ : k) = 1 := (O.valuation_eq_one_iff _).1 hunit
    rw [← key] at hv1
    rw [show eval (fun j => (yO j : k)) b = a⁻¹ * (a * eval (fun j => (yO j : k)) b) by field_simp,
      map_mul, hv1, mul_one]

end G
end PadicSections
