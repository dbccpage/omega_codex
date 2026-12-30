import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.RatioResidues

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]

omit [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] in
theorem algebraMap_intermediate_constant (L : IntermediateField M (AlgebraicClosure M)) (c : Qb p) :
    algebraMap L (AlgebraicClosure M) (algebraMap (Qb p) L c) = algebraMap (Qb p) (AlgebraicClosure M) c := rfl

theorem constantsSurjectOnResidue_comap (V : Place (Qb p) M) {O : ValuationSubring (AlgebraicClosure M)}
    (hO : O.comap (algebraMap M (AlgebraicClosure M)) = V.1) (L : IntermediateField M (AlgebraicClosure M)) :
    constantsSurjectOnResidue p (O.comap (algebraMap L (AlgebraicClosure M))) := by
  refine ⟨fun c => ?_, fun z hz => ?_⟩
  · rw [ValuationSubring.mem_comap, algebraMap_intermediate_constant]
    exact algebraMap_const_mem_of_comap_eq₂ V hO c
  · have hz0 : z ≠ 0 := by
      rintro rfl
      rw [map_zero] at hz
      exact zero_ne_one hz
    obtain ⟨c, hc, hcz⟩ := exists_ne_zero_congruentToConstant V hO (valuation_map_eq_one_of_comap _ O hz0 hz)
    refine ⟨c, hc, ?_⟩
    unfold congruentToConstant at *
    rw [comap_valuation_lt_one_iff₆, map_sub, algebraMap_intermediate_constant]
    exact hcz

theorem congruentToConstant_comap_iff {L : IntermediateField M (AlgebraicClosure M)} {O : ValuationSubring (AlgebraicClosure M)}
    {z : L} {c : Qb p} : congruentToConstant (O.comap (algebraMap L (AlgebraicClosure M))) z c ↔
      congruentToConstant O (algebraMap L (AlgebraicClosure M) z) c := by
  unfold congruentToConstant
  rw [comap_valuation_lt_one_iff₆, map_sub, algebraMap_intermediate_constant]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
