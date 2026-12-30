import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

theorem exists_aut_frobenius_on_constants (p : ℕ) {k F : Type} [Field k] [Field F] [Algebra k F] [CharP k p]
    (hp : p.Prime) (hk : IsAlgClosed k) (hF : IsFunField k F) {x₀ : F} (hx : Transcendental k x₀) :
    ∃ T : AlgebraicClosure F ≃+* AlgebraicClosure F,
      T (algebraMap F _ x₀) = algebraMap F _ x₀ ∧
      ∀ c : k, T (algebraMap F _ (algebraMap k F c)) = algebraMap F _ (algebraMap k F (c ^ p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have := hk
  set S := Algebra.adjoin k ({x₀} : Set F) with hS
  have hinj : Function.Injective (Polynomial.aeval (R := k) x₀) :=
    (transcendental_iff_injective).1 hx
  let e : Polynomial k ≃ₐ[k] S := (AlgEquiv.ofInjective _ hinj).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k x₀).symm)
  let φ : S ≃+* S := (e.symm.toRingEquiv.trans (Polynomial.mapEquiv (frobeniusEquiv k p))).trans
    e.toRingEquiv
  have hWordProductStarSubalgebra : Algebra.IsAlgebraic S F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 (PadicSections.V.CPDeg1_alg hF hx)
  have : IsAlgClosure S (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans S F _⟩
  have hX : e Polynomial.X = ⟨x₀, Algebra.subset_adjoin rfl⟩ := by
    apply Subtype.ext
    simp [e, AlgEquiv.ofInjective_apply]
  have hφx : φ ⟨x₀, Algebra.subset_adjoin rfl⟩ = ⟨x₀, Algebra.subset_adjoin rfl⟩ := by
    simp only [φ, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
    rw [← hX, AlgEquiv.symm_apply_apply]
    simp
  have hφc : ∀ c : k, φ (algebraMap k S c) = algebraMap k S (c ^ p) := by
    intro c
    simp only [φ, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
      AlgEquiv.commutes]
    rw [Polynomial.algebraMap_apply, Polynomial.mapEquiv_apply, Polynomial.map_C]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes]
    congr 1
  refine ⟨IsAlgClosure.equivOfEquiv (AlgebraicClosure F) (AlgebraicClosure F) φ, ?_, ?_⟩
  · have h := IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure F) (AlgebraicClosure F) φ
      ⟨x₀, Algebra.subset_adjoin rfl⟩
    rw [hφx] at h
    exact h
  · intro c
    have h := IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure F) (AlgebraicClosure F) φ
      (algebraMap k S c)
    rw [hφc] at h
    exact h

end PadicSections.G.Mv
