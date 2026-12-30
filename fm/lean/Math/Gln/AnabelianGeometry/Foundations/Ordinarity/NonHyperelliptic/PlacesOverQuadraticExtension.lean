import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.SeparatingValuations
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.LinearIndependence
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.RationalValues

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem quadraticPlaceFibreLeTwo_holds : QuadraticPlaceFibreLeTwo.{u} := by
  intro k F _ _ _ _ _ x hx V₁ V₂ V₃ h12 h13
  classical
  set E := IntermediateField.adjoin k {x} with hE
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (by omega)
  have hint : ∀ b : F, IsIntegral E b := fun b => Algebra.IsIntegral.isIntegral b
  have nle : ∀ A B : HPlace k F, A ≠ B → (∀ y ∈ E, y ∈ A.1 ↔ y ∈ B.1) → ¬ A.1 ≤ B.1 := by
    intro A B hAB hag hle
    apply hAB
    apply Subtype.ext
    refine le_antisymm hle fun b hb => ?_
    obtain ⟨p, hpm, hp⟩ := hint b
    refine mem_valuationSubring_of_algebraic_relation (L := E.toSubfield) hle (fun e he => hag e he) p.natDegree
      (fun j => algebraMap E F (p.coeff j)) (fun j => (p.coeff j).2)
      ⟨p.natDegree, by simp, by simp [hpm.coeff_natDegree]⟩ ?_ hb
    rw [← Polynomial.eval₂_eq_sum_range]; exact hp
  by_contra hne
  push Not at hne
  obtain ⟨n12, n13, n23⟩ := hne
  have h23 : ∀ y ∈ E, y ∈ V₂.1 ↔ y ∈ V₃.1 := fun y hy => (h12 y hy).symm.trans (h13 y hy)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  have hc0 : c ≠ 0 := fun h => hc (by simp [h])
  have hc1 : (1 : k) - c ≠ 0 := fun h => hc (by rw [← sub_eq_zero.1 h]; simp)
  set a := algebraMap k F c with ha
  have hva : ∀ V : HPlace k F, V.1.valuation a = 1 := fun V => PadicSections.Y.place_valuation_algebraMap_eq_one₂₇ V hc0
  have hv1a : ∀ V : HPlace k F, V.1.valuation (1 - a) = 1 := by
    intro V
    have := PadicSections.Y.place_valuation_algebraMap_eq_one₂₇ V hc1
    rwa [map_sub, map_one] at this
  obtain ⟨r₁, r11, r12, r13⟩ := exists_valuation_eq_one_lt_one_lt_one (nle _ _ n12 h12) (nle _ _ n13 h13)
    (hva V₂) (hva V₃) (hv1a V₁)
  obtain ⟨r₂, r22, r21, r23⟩ := exists_valuation_eq_one_lt_one_lt_one (nle _ _ n12.symm fun y hy => (h12 y hy).symm)
    (nle _ _ n23 h23) (hva V₁) (hva V₃) (hv1a V₂)
  obtain ⟨r₃, r33, r31, r32⟩ := exists_valuation_eq_one_lt_one_lt_one (nle _ _ n13.symm fun y hy => (h13 y hy).symm)
    (nle _ _ n23.symm fun y hy => (h23 y hy).symm) (hva V₁) (hva V₂) (hv1a V₃)
  have hli := linearIndependent_of_valuation_diagonal E ![V₁.1, V₂.1, V₃.1] ![r₁, r₂, r₃] 0
    (by
      intro i e he
      fin_cases i
      · exact Iff.rfl
      · exact h12 e he
      · exact h13 e he)
    (by intro i; fin_cases i <;> assumption)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption)
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, hx] at this
  omega

end O
end PadicSections
