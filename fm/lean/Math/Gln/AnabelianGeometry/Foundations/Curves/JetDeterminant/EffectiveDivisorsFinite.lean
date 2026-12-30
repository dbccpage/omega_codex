import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.DimensionDrop

namespace PadicSections
namespace G

open PadicSections.B

theorem effectiveDivisorsOnFinsetOfDegreeFinite_holds : EffectiveDivisorsOnFinsetOfDegreeFinite := by
  intro k K₁ _ _ _ _ hF S d
  classical
  have hdeg : ∀ V : HPlace k K₁, V.deg = 1 := fun V => PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V
  let f : HDiv k K₁ → (S → ℤ) := fun X P => X P.1
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : S => Set.Icc (0 : ℤ) d)
      (fun _ => Set.finite_Icc _ _)).subset ?_
    rintro _ ⟨X, ⟨hX0, hXS, hXd⟩, rfl⟩
    have hX0' : ∀ P, 0 ≤ X P := fun P => hX0 P
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro P
    refine ⟨hX0' P.1, ?_⟩
    rcases (hX0' P.1).lt_or_eq with h | h
    · have := PadicSections.K.RiemannRochDimensionChain.deg_pos_of hdeg X hX0' P.1 h
      rw [hXd] at this
      exact this
    · have hnn : 0 ≤ X.deg := by
        unfold HDiv.deg Finsupp.sum
        exact Finset.sum_nonneg fun V _ => by
          show 0 ≤ X V * (V.deg : ℤ)
          rw [hdeg V]; simpa using hX0' V
      change X P.1 ≤ d
      rw [← h, ← hXd]
      exact hnn
  · intro X hX Y hY hXY
    ext P
    by_cases hP : P ∈ S
    · exact congrFun hXY ⟨P, hP⟩
    · rw [hX.2.1 P hP, hY.2.1 P hP]

end G
end PadicSections
