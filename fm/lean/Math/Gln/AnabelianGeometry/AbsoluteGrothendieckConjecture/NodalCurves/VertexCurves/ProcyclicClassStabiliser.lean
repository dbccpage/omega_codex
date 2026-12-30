import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] {ρ : H0 →* MulAut F}

theorem keep_cover (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hA : isJointlyContinuousAction p H0 F ρ) {c : F}
    (hc : MaxCyc c) (S0 : Finset F) (hcov : ∀ σ : H0, ∃ w ∈ S0, ConjCyc w (ρ σ c)) :
    AbsoluteGrothendieck.ProPTreeDecomposition.OpenKeepsCyclicClass p ρ c := by
  classical
  have : Nonempty H0 := ⟨1⟩
  let S : Subgroup H0 :=
    { carrier := {σ | ConjCyc c (ρ σ c)}
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one, MulAut.one_apply]
        exact conjCyc_refl₂ c
      mul_mem' := fun {σ τ} hσ hτ => by
        simp only [Set.mem_ofPred_eq, map_mul, MulAut.mul_apply] at hσ hτ ⊢
        exact conjCyc_trans hσ (conjCyc_action p hA σ hτ)
      inv_mem' := fun {σ} hσ => by
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        have h := conjCyc_action p hA σ⁻¹ hσ
        rw [action_inv_apply_apply₂ p σ] at h
        exact conjCyc_symm₂ h }
  have hSK : ∀ σ : H0, σ ∈ S ↔ ρ σ c ∈ procyclicConjugateUnion c := fun σ =>
    conjCyc_iff_mem_procyclicConjugateUnion (maxCyc_action p hA σ hc)
  have hcont : Continuous fun σ : H0 => ρ σ c := hA.comp (continuous_id.prodMk continuous_const)
  have hScl : IsClosed (S : Set H0) := by
    have : (S : Set H0) = (fun σ : H0 => ρ σ c) ⁻¹' procyclicConjugateUnion c := by
      ext σ
      exact hSK σ
    rw [this]
    exact (isClosed_procyclicConjugateUnion c).preimage hcont
  let τ : S0 → H0 := fun w => Classical.epsilon fun σ : H0 => ConjCyc (w : F) (ρ σ c)
  have hsurj : Function.Surjective (fun w : S0 => (QuotientGroup.mk (τ w) : H0 ⧸ S)) := by
    intro q
    refine QuotientGroup.induction_on q fun σ => ?_
    obtain ⟨w, hw, hi⟩ := hcov σ
    have hex : ∃ σ' : H0, ConjCyc w (ρ σ' c) := ⟨σ, hi⟩
    have h1 : ConjCyc w (ρ (τ ⟨w, hw⟩) c) := Classical.epsilon_spec hex
    have h0 : ConjCyc (ρ (τ ⟨w, hw⟩) c) (ρ σ c) := conjCyc_trans (conjCyc_symm₂ h1) hi
    refine ⟨⟨w, hw⟩, QuotientGroup.eq.mpr ?_⟩
    show ConjCyc c (ρ ((τ ⟨w, hw⟩)⁻¹ * σ) c)
    have h := conjCyc_action p hA (τ ⟨w, hw⟩)⁻¹ h0
    rw [action_inv_apply_apply₂ p] at h
    rw [map_mul, MulAut.mul_apply]
    exact h
  have : Finite (H0 ⧸ S) := Finite.of_surjective _ hsurj
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hSo : IsOpen (S : Set H0) := S.isOpen_of_isClosed_of_finiteIndex hScl
  refine ⟨S.map H0.subtype, ?_, Subgroup.map_subtype_le S, ?_⟩
  · rw [Subgroup.coe_map]
    show IsOpen (Subtype.val '' (S : Set H0))
    exact hH0.isOpenEmbedding_subtypeVal.isOpenMap _ hSo
  · intro σ hσ
    exact (Subgroup.mem_map_iff_mem H0.subtype_injective (x := σ)).mp hσ

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
