import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.LinearIndependence
import Gln.AnabelianGeometry.Foundations.FrobeniusConjugacy

namespace PadicSections
namespace G

theorem finiteDimensional_algebraicClosure_of_essFiniteType {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F] :
    FiniteDimensional K (algebraicClosure K F) := by
  obtain ⟨t, ht⟩ := exists_finset_isTranscendenceBasis K F
  let E := IntermediateField.adjoin K (Set.range ((↑) : t → F))
  have : Algebra.IsAlgebraic E F := ht.isAlgebraic_field
  have : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp K E F
  have : Module.Finite E F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsAlgebraic K (algebraicClosure K F).toSubalgebra :=
    inferInstanceAs (Algebra.IsAlgebraic K (algebraicClosure K F))
  have key : ∀ u : Finset (algebraicClosure K F),
      (LinearIndependent K fun i : u => (i : algebraicClosure K F)) →
        u.card ≤ Module.finrank E F := by
    intro u hu
    have h1 := cFinCoreA_linIndepE (algebraicClosure K F).toSubalgebra ht.1
      (b := fun i : u => (i : (algebraicClosure K F).toSubalgebra)) hu
    simpa using h1.fintype_card_le_finrank
  have hr : Module.rank K (algebraicClosure K F) ≤ Module.finrank E F := rank_le key
  exact Module.rank_lt_aleph0_iff.mp (hr.trans_lt (Cardinal.natCast_lt_aleph0))

theorem ConjugationAuxiliaryProofs.algebraicConstantsFinite_holds : PadicSections.G.LevelZeroConjugationFacts.AlgebraicConstantsFinite := by
  intro p _ L _ _ s
  let : Algebra (ZMod p) L := ZMod.algebra L p
  let F := IntermediateField.adjoin (ZMod p) (s : Set L)
  have : Algebra.EssFiniteType (ZMod p) F :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite s.finite_toSet)
  have : FiniteDimensional (ZMod p) (algebraicClosure (ZMod p) F) := finiteDimensional_algebraicClosure_of_essFiniteType
  have : Finite (algebraicClosure (ZMod p) F) := Module.finite_of_finite (ZMod p)
  apply (Set.finite_range (fun a : algebraicClosure (ZMod p) F => ((a : F) : L))).subset
  rintro x ⟨hx, n, hn, hxn⟩
  have hle : Subfield.closure (s : Set L) ≤ F.toSubfield :=
    Subfield.closure_le.mpr (IntermediateField.subset_adjoin (ZMod p) (s : Set L))
  have hxF : x ∈ F := hle hx
  refine ⟨⟨⟨x, hxF⟩, ?_⟩, rfl⟩
  rw [mem_algebraicClosure_iff']
  have hp1 : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_⟩
  · rw [Polynomial.degree_X]; exact_mod_cast hp1
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
    rw [sub_eq_zero]
    exact Subtype.ext (by simpa using hxn)

end G
end PadicSections
