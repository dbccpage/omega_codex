import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FinitelyFixedStatements

noncomputable section
namespace ProPGrothendieck.IR
open Cardinal
theorem sk_hom {F A B ι : Type} [Field F] [Field A] [Field B] [Algebra F A] [Algebra F B] {x : ι → A} {y : ι → B} (hx : AlgebraicIndependent F x) (hy : AlgebraicIndependent F y) :
    Nonempty ((IntermediateField.adjoin F (Set.range x)).toSubfield →+* B) :=
  ⟨((IntermediateField.val _).comp (hx.aevalEquivField.symm.trans hy.aevalEquivField).toAlgHom).toRingHom⟩

theorem sk_holds : SubPadicSubfieldExists := by
  intro p _ k _ _ h
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℚ k
  obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' ℚ ℚ_[p]
  have c : 𝔠 ≤ #κ := by
    have := hy.isAlgebraic_field
    have a := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (Algebra.IsAlgebraic.cardinalMk_le_max (IntermediateField.adjoin ℚ (Set.range y)) ℚ_[p])
    have b := ((le_max_iff.1 a).resolve_right aleph0_lt_continuum.not_ge).trans (IntermediateField.cardinalMk_adjoin_le ℚ _)
    rw [Cardinal.mkRat, le_max_iff, le_max_iff] at b
    exact ((b.resolve_right aleph0_lt_continuum.not_ge).resolve_left aleph0_lt_continuum.not_ge).trans mk_range_le
  obtain ⟨e⟩ := (le_def _ _).1 (((mk_le_of_injective hx.1.injective).trans h).trans c)
  exact ⟨(IntermediateField.adjoin ℚ (Set.range x)).toSubfield, hx.isAlgebraic_field, ℚ_[p], inferInstance, inferInstance, ⟨∅, Subsingleton.elim _ _⟩, sk_hom hx.1 (hy.1.comp e e.injective)⟩
end ProPGrothendieck.IR
