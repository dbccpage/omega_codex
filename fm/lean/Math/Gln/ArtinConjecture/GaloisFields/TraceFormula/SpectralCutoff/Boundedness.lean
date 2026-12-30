import Gln.ArtinConjecture.GaloisFields.Parts.Part07
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.Fz

theorem pGam : PGam := by
  intro k k' L K _ _ _ _ hS T Tw n gc D c
  refine ⟨⟨1, le_refl _, fun i π s m _ => trivial⟩, fun i π m o _ => differentiable_const _,
    ⟨1, fun i π s _ x _ => ⟨fun m => if m = 1 then 1 else 0, fun m o => ?_, ?_, ?_⟩⟩, fun i π s m o _ => ?_⟩
  · show ‖(if ((m : ℕ) = 1) then (1 : ℂ) else 0)‖ * ((m : ℕ) : ℝ) ^ (-x) ≤ if m = 1 then 1 else 0
    by_cases h : m = 1
    · subst h; simp
    · have h' : ¬ ((m : ℕ) = 1) := fun e => h (PNat.coe_eq_one_iff.1 e)
      simp [h, h']
  · exact (hasSum_ite_eq (1 : ℕ+) (1 : ℝ)).summable
  · rw [tsum_ite_eq]
  · show (if ((m : ℕ) = 1) then (1 : ℂ) else 0) = conj (if ((m : ℕ) = 1) then (1 : ℂ) else 0)
    split_ifs <;> simp

theorem pTU : PTU := by
  intro k _ _ Tw hT e₀
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := hT (∑ e ∈ Finset.range e₀, |Tw.T e| + 1)
  have : |Tw.T i.1| ≤ ∑ e ∈ Finset.range e₀, |Tw.T e| :=
    Finset.single_le_sum (f := fun e => |Tw.T e|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (h i))
  linarith [le_abs_self (Tw.T i.1)]

theorem pBdd : PBdd := by
  intro k k' L K _ _ _ _ hS T Tw n gc D c hT
  unfold PartsDef37 at hT
  push Not at hT
  obtain ⟨T₁, hT₁⟩ := hT
  refine ⟨1, T₁, one_pos, fun i hi => ?_⟩
  exact absurd hi (not_le.2 (hT₁ i))
end ArtinGaloisProofs.a12_fin5z
