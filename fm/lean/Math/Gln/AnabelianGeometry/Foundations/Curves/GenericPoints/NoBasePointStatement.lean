import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.AddingPoint

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def independentPointAvoidsBaseLocus : Prop := ∀ (κ₀ L Ω F : Type) [Field κ₀] [IsAlgClosed κ₀] [Field L] [Algebra κ₀ L]
  [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra κ₀ Ω] [Algebra Ω F] [Algebra L F] (g : ℕ),
  IsConstantCompositum κ₀ L Ω F → B.IsGenus κ₀ L (g : ℤ) → ∀ (x0 : L) (i : ℕ), i < g → ∀ (w : Fin (i + 1) → B.HPlace Ω F),
  AlgebraicIndependent κ₀ (fun j => vl (w j) (algebraMap L F x0)) →
  (∀ j, algebraMap L F x0 ∈ (w j).1) →
  Module.finrank Ω (B.LSp (∑ j : Fin i, Finsupp.single (w (Fin.castSucc j)) (1 : ℤ))) = 1 →
  ∀ KK : B.HDiv Ω F, (∀ D : B.HDiv Ω F, (Module.finrank Ω (B.LSp D) : ℤ) - Module.finrank Ω (B.LSp (KK - D)) =
      B.HDiv.deg D + 1 - g) →
  ∃ ω : F, ω ≠ 0 ∧ ω ∈ B.LSp (KK - ∑ j : Fin i, Finsupp.single (w (Fin.castSucc j)) (1 : ℤ)) ∧
    (dvF Ω ω + (KK - ∑ j : Fin i, Finsupp.single (w (Fin.castSucc j)) (1 : ℤ))) (w (Fin.last i)) = 0

theorem of_avoid (hA : independentPointAvoidsBaseLocus) : independentPointKeepsH0One := by
  intro κ₀ L Ω F _ _ _ _ _ _ _ _ _ _ g hF hg x0 i hi w hind hmem h1
  have hgF := curveBaseChange_third_part_holds κ₀ L Ω F hF (g : ℤ) hg
  obtain ⟨KK, hRR⟩ := PadicSections.K.riemannRoch_algClosed Ω F hF.2.1 g hgF
  obtain ⟨ω, hω0, hω, hxv⟩ := hA κ₀ L Ω F g hF hg x0 i hi w hind hmem h1 KK hRR
  rw [Fin.sum_univ_castSucc, add_comm]
  exact finrank_sections_add_point_eq_one hF.2.1 hgF KK hRR i hi (fun j => w (Fin.castSucc j)) h1 (w (Fin.last i)) ω hω hω0 hxv

theorem picardDivisibilityImplication_of_avoidsBaseLocus (hA : independentPointAvoidsBaseLocus) : PicardDivisibilityImplication := picZeroDivisibleReduction_of_keepsH0One (of_avoid hA)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
