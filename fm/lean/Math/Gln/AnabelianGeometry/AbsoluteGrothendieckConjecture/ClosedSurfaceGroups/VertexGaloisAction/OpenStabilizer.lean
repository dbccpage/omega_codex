import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.NormalizingSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isOpen_iInf_inertia_subgroup {k : ℕ} (Hs : Fin k → Subgroup (padicInertiaSubgroup p))
    (h : ∀ s, IsOpen (Hs s : Set (padicInertiaSubgroup p))) : IsOpen ((⨅ s, Hs s : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite h

theorem continuous_action_comp_inclusion {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (h : H1 ≤ H0) :
    isJointlyContinuousAction p H1 F (ρ.comp (Subgroup.inclusion h)) :=
  Continuous.comp (g := fun q : H0 × F => ρ q.1 q.2) hA
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] {ρ : H0 →* MulAut F}

theorem exists_open_stabiliser_conjCyc (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hA : isJointlyContinuousAction p H0 F ρ) {c : F} (hc : MaxCyc c)
    {B : ℕ} (y : Fin B → F) (hcov : ∀ σ : H0, ∃ i, ConjCyc (y i) (ρ σ c)) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc c (ρ σ c) := by
  classical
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
  choose gi hgi using hcov
  have hq : ∀ σ τ : H0, gi σ = gi τ → σ⁻¹ * τ ∈ S := by
    intro σ τ h
    have h1 := hgi σ
    rw [h] at h1
    have h3 : ConjCyc (ρ σ c) (ρ τ c) := conjCyc_trans (conjCyc_symm₂ h1) (hgi τ)
    have h4 := conjCyc_action p hA σ⁻¹ h3
    rw [action_inv_apply_apply₂ p σ] at h4
    show ConjCyc c (ρ (σ⁻¹ * τ) c)
    rw [map_mul, MulAut.mul_apply]
    exact h4
  have : Finite (H0 ⧸ S) := by
    refine Finite.of_surjective
      (fun i : {i : Fin B // ∃ σ, gi σ = i} => (QuotientGroup.mk i.2.choose : H0 ⧸ S)) ?_
    intro q
    refine QuotientGroup.induction_on q fun σ => ?_
    have hex : ∃ τ, gi τ = gi σ := ⟨σ, rfl⟩
    exact ⟨⟨gi σ, hex⟩, QuotientGroup.eq.mpr (hq _ _ hex.choose_spec)⟩
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hSo : IsOpen (S : Set H0) := S.isOpen_of_isClosed_of_finiteIndex hScl
  refine ⟨S.map H0.subtype, ?_, Subgroup.map_subtype_le S, ?_⟩
  · rw [Subgroup.coe_map]
    show IsOpen (Subtype.val '' (S : Set H0))
    exact hH0.isOpenEmbedding_subtypeVal.isOpenMap _ hSo
  · intro σ hσ
    exact (Subgroup.mem_map_iff_mem H0.subtype_injective (x := σ)).mp hσ
end

theorem prop_sub {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [TotallyDisconnectedSpace F] (hP : ProP p F) (D : Subgroup F) : ProP p D :=
  InertiaProjectiveLifting.SectionConsequences.proP_ind p D.subtype Topology.IsInducing.subtypeVal hP

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
