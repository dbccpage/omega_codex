import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.FiniteLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Defs

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]

theorem charZero_of_algebra_padicClosure (p : ℕ) [Fact p.Prime] {M : Type} [Field M] [Algebra (Qb p) M] : CharZero M :=
  charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective

theorem isGalois_algebraicClosure_of_padicClosure (p : ℕ) [Fact p.Prime] {M : Type} [Field M] [Algebra (Qb p) M] :
    IsGalois M (AlgebraicClosure M) := by
  have := charZero_of_algebra_padicClosure p (M := M)
  exact ⟨⟩

theorem exists_ne_zero_congruentToConstant (V : Place (Qb p) M) {O : ValuationSubring (AlgebraicClosure M)}
    (hO : O.comap (algebraMap M (AlgebraicClosure M)) = V.1) {z : AlgebraicClosure M}
    (hz : O.valuation z = 1) : ∃ c : Qb p, c ≠ 0 ∧ congruentToConstant O z c := by
  classical
  have := charZero_of_algebra_padicClosure p (M := M)
  have := isGalois_algebraicClosure_of_padicClosure p (M := M)
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  let K := IntermediateField.adjoin M ({z} : Set (AlgebraicClosure M))
  have hK : FiniteDimensional M K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  let E := IntermediateField.normalClosure M K (AlgebraicClosure M)
  have hE : IsGalois M E := ⟨⟩
  have hzE : z ∈ E := IntermediateField.le_normalClosure K (IntermediateField.mem_adjoin_simple_self M z)
  obtain ⟨s, e, -, -, -, -, -, -, hu, -⟩ := stabiliser_action_finite_level hO ht E
  exact hu z hzE hz

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
