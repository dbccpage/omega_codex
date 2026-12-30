import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.EmbeddingsConjugate
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas Polynomial
noncomputable section

section
variable (k : Type) [Field k] [CharZero k]

abbrev largeConstantField : Type := AlgebraicClosure (FractionRing (MvPolynomial ℕ k))

instance instCharZeroLargeConstantField : CharZero (largeConstantField k) := charZero_of_injective_algebraMap (algebraMap k (largeConstantField k)).injective

theorem aleph0_le_trdeg_largeConstantField : Cardinal.aleph0 ≤ Algebra.trdeg k (largeConstantField k) := by
  let f : MvPolynomial ℕ k →ₐ[k] largeConstantField k :=
    (IsScalarTower.toAlgHom k (FractionRing (MvPolynomial ℕ k)) (largeConstantField k)).comp
      (IsScalarTower.toAlgHom k (MvPolynomial ℕ k) (FractionRing (MvPolynomial ℕ k)))
  have hf : Function.Injective f := by
    intro a b h
    have h1 := (algebraMap (FractionRing (MvPolynomial ℕ k)) (largeConstantField k)).injective h
    exact IsFractionRing.injective (MvPolynomial ℕ k) (FractionRing (MvPolynomial ℕ k)) h1
  have hi := ((MvPolynomial.algebraicIndependent_X ℕ k).map' hf).cardinalMk_le_trdeg
  simpa using hi

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_transcendental_largeConstantField (T : Finset (largeConstantField k)) :
    ∃ w : largeConstantField k, Transcendental (IntermediateField.adjoin k (T : Set (largeConstantField k))) w := by
  set K0 := IntermediateField.adjoin k (T : Set (largeConstantField k))
  haveI : Algebra.EssFiniteType k K0 :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite T.finite_toSet)
  have hfin := trdeg_lt_aleph0 k K0
  have hadd := trdeg_add_eq (A := largeConstantField k) k K0
  by_contra hno
  simp only [not_exists] at hno
  haveI : Algebra.IsAlgebraic K0 (largeConstantField k) := ⟨fun w => not_not.1 (hno w)⟩
  rw [trdeg_eq_zero (R := K0) (A := largeConstantField k), add_zero] at hadd
  exact absurd (hadd ▸ hfin) (not_lt.2 (aleph0_le_trdeg_largeConstantField k))

end

theorem large_constant_extension_holds : Big_Cut := by
  intro k _ _ _ M _ _ _ _ _
  refine ⟨largeConstantField k, inferInstance, inferInstance, inferInstance, inferInstance,
    AdjoinRoot (constExtMinpoly k (largeConstantField k) M), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    toConstantExtension₂ k _ M, constantExtensionAction k _ M, isConstExt_ruptureEmbedding k _ M, constantAction_ruptureEmbedding k _ M, constantExtensionAction_algebraMap k _ M, ?_, ?_⟩
  · intro T
    obtain ⟨w, hw⟩ := exists_transcendental_largeConstantField k T
    have hwk : Transcendental k w := fun h => hw (h.tower_top _)
    obtain ⟨φ, hφ⟩ := exists_algHom_X_eq_of_transcendental k M w hwk
    exact ⟨φ, hφ ▸ hw⟩
  · intro T φ ψ hφ hψ
    exact exists_conj_embeddings_of_transcendental k M _ T φ ψ hφ hψ

end
end AbsoluteGrothendieck.CurveSurfaceGroup
