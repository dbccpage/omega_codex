import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.BranchPoints

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem exists_places_over_larger_branch_set (S : Finset (Place k M)) (D1 : Finset k) (S1 : Finset (Place k M)) (hS : S ⊆ S1)
    (h1 : CurveSurfaceGroup.IsBranchLocusOverLine D1 S1) (D : Finset k) (hD : D1 ⊆ D) :
    ∃ S' : Finset (Place k M), S ⊆ S' ∧ CurveSurfaceGroup.IsBranchLocusOverLine D S' := by
  classical
  have hfin : {V : Place k M | LiesOverInfty V ∨ ∃ a ∈ D, LiesOver V (X - C a)}.Finite := by
    refine (finite_liesOverInfty_thm.union (D.finite_toSet.biUnion fun a _ =>
      finite_liesOver_thm (F := M) (monic_X_sub_C a) (irreducible_X_sub_C a))).subset ?_
    rintro V (h | ⟨a, ha, h⟩)
    · exact Or.inl h
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 ha) h)
  obtain ⟨hc, hm, hu, a, ha, hua⟩ := h1
  refine ⟨hfin.toFinset, fun V hV => (Set.Finite.mem_toFinset _).2 ?_, ?_, fun V => Set.Finite.mem_toFinset _,
    fun b V hb => hu b V (fun h => hb (hD h)), a, hD ha, hua⟩
  · rcases (hm V).1 (hS hV) with h | ⟨b, hb, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, hD hb, h⟩
  · exact le_trans hc (Finset.card_le_card hD)

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
