import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.FiniteVanishing
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.FiniteNonunitPlaces
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Reduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem evalFormFiniteZeros_holds : EvalFormFiniteZeros := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI K₁ _ _ hK N₁ m y₀ Y z W₁ ph cr bad
    _ _ s hs
  obtain ⟨-, -, -, -, -, -, hF, -, -, -, -, -, -, -, -, -, -, hli, -⟩ := hI
  have : IsAlgClosed k := hF.1
  have hs0 : s ≠ 0 := N.Red_ne s hs
  have hne : E3a y g s ≠ 0 := by
    intro h0
    apply hs0
    have h := (Fintype.linearIndependent_iff.1 hli) s (by
      rw [Fin.sum_univ_three]
      simpa [E3a, Algebra.smul_def, mul_comm] using h0)
    funext i; exact h i
  have hC : Y (E3a y g s) ≠ 0 := by
    intro h0; apply hne
    exact (RingHom.injective (Y : F →+* K₁)) (by simpa using h0)
  refine (((finite_places_not_valuation_le_one hK (Y y)).union (finite_places_not_valuation_le_one hK (Y g))).union
    (finite_places_valuation_lt_one hK hC)).subset ?_
  intro P hP
  simp only [Set.mem_ofPred_eq] at hP
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn
  obtain ⟨a, ha⟩ := exists_vValAt_of_valuation_le_one hK P h1
  obtain ⟨b, hb⟩ := exists_vValAt_of_valuation_le_one hK P h2
  have hex : ∃ a b : k, VValAt P (Y y) a ∧ VValAt P (Y g) b := ⟨a, b, ha, hb⟩
  unfold EvaluationFormAtPlace at hP
  rw [dif_pos hex] at hP
  set a' := hex.choose with ha'
  set b' := hex.choose_spec.choose with hb'
  have hab := hex.choose_spec.choose_spec
  simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at hP
  have hY : Y (E3a y g s) = algebraMap k K₁ (s 1) * (Y y - algebraMap k K₁ a')
      + algebraMap k K₁ (s 2) * (Y g - algebraMap k K₁ b')
      + algebraMap k K₁ (s 0 + a' * s 1 + b' * s 2) := by
    simp only [E3a, map_add, map_mul, AlgHom.commutes]
    ring
  rw [hP, map_zero, add_zero] at hY
  have hc : ∀ c : k, P.1.valuation (algebraMap k K₁ c) ≤ 1 :=
    fun c => (P.1.valuation_le_one_iff _).2 (P.2.1 c)
  have hlt : P.1.valuation (Y (E3a y g s)) < 1 := by
    rw [hY]
    refine lt_of_le_of_lt (P.1.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc _)) hab.1
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc _)) hab.2
  exact absurd hlt (not_lt.2 h3)

end G
end PadicSections

end
