import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.AdjacentPairs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem deg_add_single_two (hd : ∀ V : C.CurvePlace₂, V.deg = 1) (B₁ : C.Dv) (V : C.CurvePlace₂) :
    (B₁ + Finsupp.single V 2 : C.Dv).deg = B₁.deg + 2 := by
  have h := (B.degHom Ω C.F).map_add B₁ (Finsupp.single V 2)
  change B.HDiv.deg (B₁ + Finsupp.single V 2 : C.Dv) = B.HDiv.deg B₁ + B.HDiv.deg (Finsupp.single V 2 : C.Dv) at h
  rw [h]
  congr 1
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hd]
  norm_num

theorem le_add_single_two (B₁ : C.Dv) (V : C.CurvePlace₂) : B₁ ≤ B₁ + Finsupp.single V 2 := by
  intro W
  rw [add_single_two_apply]
  split_ifs <;> omega

theorem poleIndex_add_single_two_cases (B₁ : C.Dv) (V : C.CurvePlace₂) (x : C.I B₁ (B₁ + Finsupp.single V 2)) :
    x.1 = (V, B₁ V + 1) ∨ x.1 = (V, B₁ V + 2) := by
  have h := x.2
  rw [add_single_two_apply] at h
  by_cases hW : x.1.1 = V
  · rw [if_pos hW] at h
    rw [hW] at h
    rcases (by omega : x.1.2 = B₁ V + 1 ∨ x.1.2 = B₁ V + 2) with h' | h'
    · exact Or.inl (Prod.ext hW h')
    · exact Or.inr (Prod.ext hW h')
  · rw [if_neg hW] at h
    omega

end Cv

end PadicSections.G.ThetaVarieties
