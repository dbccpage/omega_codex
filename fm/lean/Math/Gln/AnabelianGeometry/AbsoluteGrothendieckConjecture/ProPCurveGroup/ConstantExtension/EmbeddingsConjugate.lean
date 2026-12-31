import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.TranscendentalEmbeddings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection.ConjugateEmbeddings

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas Polynomial
noncomputable section

theorem finTrdeg_ratFunc (K : Type) [Field K] : FinTrdeg K (RatFunc K) := by
  haveI : Algebra.EssFiniteType K[X] (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors K[X])
  haveI : Algebra.EssFiniteType K (RatFunc K) := Algebra.EssFiniteType.comp K K[X] (RatFunc K)
  infer_instance

section
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M]
  [IsScalarTower k (RatFunc k) M]

theorem exists_conj_embeddings_of_transcendental (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] (T : Finset k')
    (φ ψ : M →ₐ[k] k')
    (hφ : Transcendental (IntermediateField.adjoin k (T : Set k')) (φ (algebraMap (RatFunc k) M RatFunc.X)))
    (hψ : Transcendental (IntermediateField.adjoin k (T : Set k')) (ψ (algebraMap (RatFunc k) M RatFunc.X))) :
    ∃ τ : k' ≃ₐ[k] k', (∀ c : k', IsAlgebraic (IntermediateField.adjoin k (T : Set k')) c → τ c = c) ∧
      ∀ a : M, τ (φ a) = ψ a := by
  set K0 := IntermediateField.adjoin k (T : Set k')
  set K := algebraicClosure K0 k'
  haveI : IsScalarTower k K k' := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  have htr : ∀ w : k', Transcendental K0 w → Transcendental K w := by
    intro w hw h
    exact hw (h.restrictScalars K0)
  obtain ⟨f, hf⟩ := exists_algHom_extend_toConstantExtension k M K φ (htr _ hφ)
  obtain ⟨g, hg⟩ := exists_algHom_extend_toConstantExtension k M K ψ (htr _ hψ)
  haveI := finTrdeg_ratFunc K
  haveI : FinTrdeg K (AdjoinRoot (constExtMinpoly k K M)) := FinTrdeg.trans K (RatFunc K) _
  obtain ⟨σ, -, hσ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.exists_algEquiv_conj_embeddings (trdeg_lt_aleph0 K _) f g (Empty.elim : Empty → k')
    (algebraicIndependent_empty_type) (algebraicIndependent_empty_type)
  refine ⟨σ.restrictScalars k, fun c hc => ?_, fun a => ?_⟩
  · have hcK : c ∈ K := mem_algebraicClosure_iff.2 hc
    exact σ.commutes ⟨c, hcK⟩
  · rw [AlgEquiv.restrictScalars_apply, ← hf, hσ, hg]

end
end
end AbsoluteGrothendieck.CurveSurfaceGroup
