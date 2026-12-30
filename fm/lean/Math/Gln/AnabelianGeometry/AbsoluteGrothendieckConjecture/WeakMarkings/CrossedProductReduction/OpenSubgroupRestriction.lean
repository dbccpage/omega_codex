import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.CircleWithSection.Transport

namespace AbsoluteGrothendieck.WeakMarkings.CrossedProductReduction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalSurfaceGroup (res Over)
open AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection (kerRestrictEquiv sh_prop)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E]

theorem continuous_restrictionKerEquiv (π : E →* Γ) (Γ0 : Subgroup (padicAbsGaloisGroup p)) : Continuous (kerRestrictEquiv π Γ0) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem continuous_restrictionKerEquiv_symm (π : E →* Γ) (Γ0 : Subgroup (padicAbsGaloisGroup p)) : Continuous (kerRestrictEquiv π Γ0).symm :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem isOpen_over_of_isOpen {π : E →* Γ} (hπ : Continuous π) {Γ0 : Subgroup (padicAbsGaloisGroup p)}
    (ho : IsOpen (Γ0 : Set (padicAbsGaloisGroup p))) : IsOpen (Over π Γ0 : Set E) :=
  ho.preimage (continuous_subtype_val.comp hπ)

theorem compactSpace_over_of_isOpen [CompactSpace E] {π : E →* Γ} (hπ : Continuous π) {Γ0 : Subgroup (padicAbsGaloisGroup p)}
    (ho : IsOpen (Γ0 : Set (padicAbsGaloisGroup p))) : CompactSpace (Over π Γ0) :=
  isCompact_iff_compactSpace.1 ((Over π Γ0).isClosed_of_isOpen (isOpen_over_of_isOpen hπ ho)).isCompact

theorem isWeakMarking_restrict {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {u : Γ →* ℤ_[p]ˣ} (h : IsWeakMarking p π x u)
    {Γ0 : Subgroup (padicAbsGaloisGroup p)} (hle : Γ0 ≤ Γ) :
    IsWeakMarking p (res π Γ0) (fun c : Fin n => (kerRestrictEquiv π Γ0).symm (x c)) (u.comp (Subgroup.inclusion hle)) := by
  intro c
  obtain ⟨f, f1, f2, f3⟩ := h c
  refine ⟨(kerRestrictEquiv π Γ0).symm.toMonoidHom.comp f, (continuous_restrictionKerEquiv_symm π Γ0).comp f1, congrArg (kerRestrictEquiv π Γ0).symm f2, fun e => ?_⟩
  obtain ⟨t, ht⟩ := f3 e.1
  exact ⟨(kerRestrictEquiv π Γ0).symm t, Subtype.ext ht⟩

variable [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem weak_hypotheses_restrict {π : E →* Γ} {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} (hπ : Continuous π)
    (hs : Function.Surjective π) (hP : ProP p π.ker) (hM : MarkSys p α β x) (hW : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π)
    (hN : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x) {Γ0 : Subgroup (padicAbsGaloisGroup p)} (ho : IsOpen (Γ0 : Set (padicAbsGaloisGroup p))) (hle : Γ0 ≤ Γ) :
    Continuous (res π Γ0) ∧ Function.Surjective (res π Γ0) ∧ ProP p (res π Γ0).ker ∧
      MarkSys p (fun i : Fin g => (kerRestrictEquiv π Γ0).symm (α i)) (fun i : Fin g => (kerRestrictEquiv π Γ0).symm (β i))
        (fun c : Fin n => (kerRestrictEquiv π Γ0).symm (x c)) ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (res π Γ0) ∧
      ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p (res π Γ0) fun c : Fin n => (kerRestrictEquiv π Γ0).symm (x c) := by
  have c1 := continuous_restrictionKerEquiv π Γ0
  have c2 := continuous_restrictionKerEquiv_symm π Γ0
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have : CompactSpace (res π Γ0).ker := ⟨by
    rw [← (kerRestrictEquiv π Γ0).symm.surjective.range_eq]
    exact isCompact_range c2⟩
  refine ⟨(continuous_subtype_val.comp (hπ.comp continuous_subtype_val)).subtype_mk _, fun σ => ?_,
    sh_prop _ c2 hP, markedSystem_map_symm p _ c1 c2 hM,
    we_of_kernel_equiv p (Over π Γ0).subtype (kerRestrictEquiv π Γ0) continuous_subtype_val (fun _ => rfl) c1 c2 (fun _ => rfl) hW,
    noStableNoncuspidalClass_map_symm p (Over π Γ0).subtype (kerRestrictEquiv π Γ0) ?_ c1 c2 (fun _ => rfl) Subtype.val_injective hN⟩
  · obtain ⟨e, he⟩ := hs ⟨σ, hle σ.2⟩
    have k : ((π e : Γ) : padicAbsGaloisGroup p) = σ := congrArg Subtype.val he
    exact ⟨⟨e, show ((π e : Γ) : padicAbsGaloisGroup p) ∈ Γ0 from k ▸ σ.2⟩, Subtype.ext k⟩
  · rw [Subgroup.range_subtype]
    exact isOpen_over_of_isOpen hπ ho

end
end AbsoluteGrothendieck.WeakMarkings.CrossedProductReduction
