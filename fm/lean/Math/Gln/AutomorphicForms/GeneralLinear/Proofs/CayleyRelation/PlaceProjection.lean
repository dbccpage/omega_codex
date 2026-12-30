import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion
import Gln.AutomorphicForms.GeneralLinear.Proofs.DeterminantOperators.Part05

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EmbeddingPlaceProjection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation InfinitePlace InfinitePlace.Completion GeneralLinearForms.Proofs₂.InfinitePartSingle

variable {k : Type} [Field k] [NumberField k]

theorem continuous_completion_equiv_real (w : InfinitePlace k) (e : w.Completion ≃+* ℝ) : Continuous e := by
  by_cases hv : w.IsReal
  · have h1 : ((extensionEmbeddingOfIsReal hv).comp e.symm.toRingHom) = RingHom.id ℝ := Subsingleton.elim _ _
    have h2 : (e : w.Completion → ℝ) = extensionEmbeddingOfIsReal hv := by
      funext z
      have := congrArg (fun f : ℝ →+* ℝ => f (e z)) h1
      simp only [RingHom.comp_apply, RingHom.id_apply] at this
      rw [← this]
      simp
    rw [h2]
    exact (isometry_extensionEmbeddingOfIsReal hv).continuous
  · exact (not_ringHom_complex_real₂ (e.toRingHom.comp (ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.1 hv)).symm.toRingHom)).elim

theorem gen (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (w : InfinitePlace k) (e : w.Completion ≃+* 𝕜) (he : Continuous e) :
    ∃ π : G k n → GL (Fin n) 𝕜, Continuous π ∧ ∀ y x, π (y * infinitePlaceEmbedding _ e x) = π y * x := by
  let ρ : Ad k →+* 𝕜 :=
    { toFun := fun b => e (b.1 w)
      map_one' := map_one e
      map_mul' := fun a b => map_mul e _ _
      map_zero' := map_zero e
      map_add' := fun a b => map_add e _ _ }
  have hρ : Continuous ρ := he.comp ((continuous_apply w).comp continuous_fst)
  refine ⟨GeneralLinearGroup.map ρ, ?_, fun y x => ?_⟩
  · have hm : Continuous ((RingHom.mapMatrix ρ : Matrix (Fin n) (Fin n) (Ad k) →+* Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) (Ad k) →* Matrix (Fin n) (Fin n) 𝕜) :=
      continuous_id.matrix_map hρ
    exact Continuous.units_map _ hm
  · rw [map_mul]
    congr 1
    apply Units.ext
    ext a b
    show ρ ((1 + (x.val - 1).map _ : Matrix (Fin n) (Fin n) (Ad k)) a b) = x.val a b
    rw [Matrix.add_apply, map_add, Matrix.map_apply]
    have h1 : ρ ((1 : Matrix (Fin n) (Fin n) (Ad k)) a b) = (1 : Matrix (Fin n) (Fin n) 𝕜) a b := by
      by_cases hab : a = b
      · subst hab; simp only [Matrix.one_apply_eq, map_one]
      · simp only [Matrix.one_apply_ne hab, map_zero]
    rw [h1]
    show _ + e ((Pi.single (M := fun w : InfinitePlace k => w.Completion) w (e.symm ((x.val - 1) a b))) w) = _
    simp

theorem main : DeterminantOperators.ArchimedeanPlaceCoordinates → St_prj := by
  intro _ k _ _ n σ
  exact ⟨fun e => gen ℝ n _ e (continuous_completion_equiv_real _ e), fun e he _ => gen ℂ n _ e he⟩

end GeneralLinearForms.Proofs₂.EmbeddingPlaceProjection
