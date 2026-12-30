import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Descent.SinglePoleFunction

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.De
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
open scoped IntermediateField
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem place_eq_of_one_lt_valuation (P : Place k M) {u : M} (hpole : ∀ V : Place k M, V ≠ P → 0 ≤ ord V u) (V : Place k M)
    (h : 1 < V.1.valuation u) : V = P := by
  by_contra hne
  have hmem : u ∈ V.1 := (mem_iff_ord V u).2 (hpole V hne)
  have : V.1.valuation u ≤ 1 := (V.1.valuation_le_one_iff u).2 hmem
  exact absurd this (not_le.2 h)

theorem exists_finite_ratFunc_algHom_X_eq {u : M} (hu : Transcendental k u) :
    ∃ φ : RatFunc k →ₐ[k] M, φ RatFunc.X = u ∧ φ.toRingHom.Finite := by
  have hfd : FiniteDimensional k⟮u⟯ M := FunctionField.finiteDimensional_of_adjoin_transcendental hu
  let e := RatFunc.algEquivOfTranscendental u hu
  refine ⟨k⟮u⟯.val.comp e.toAlgHom, RatFunc.algEquivOfTranscendental_X u hu, ?_⟩
  have h1 : (algebraMap k⟮u⟯ M).Finite := RingHom.finite_algebraMap.2 hfd
  exact h1.comp (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
end

theorem exists_coordinate_single_pole : Rec_Cut := by
  intro k _ _ _ M _ A _ _ _ P
  obtain ⟨u, hu, hpole⟩ := exists_transcendental_single_pole P
  obtain ⟨φ, hφX, hfin⟩ := exists_finite_ratFunc_algHom_X_eq hu
  have ht : @IsScalarTower k (RatFunc k) M _ φ.toRingHom.toAlgebra.toSMul _ := by
    letI := φ.toRingHom.toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  refine ⟨φ.toRingHom.toAlgebra, hfin, ht, @genus_eq_of_change_of_coordinate k _ _ _ M _ A _ _ _ _ hfin ht, fun V hV => ?_⟩
  have h2 : 1 < V.1.valuation (φ RatFunc.X) := hV
  rw [hφX] at h2
  exact @place_eq_of_one_lt_valuation k _ _ _ M _ A _ _ _ P u hpole V h2

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.De
