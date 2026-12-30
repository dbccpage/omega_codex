import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]

def extensionOverInertia (π : E →* Γ) : Subgroup E := (padicInertiaSubgroup p).comap (Γ.subtype.comp π)

def extensionOverInertiaProj (π : E →* Γ) : extensionOverInertia p π →* InertiaOfOpenSubgroup p Γ where
  toFun g := ⟨⟨((π (g : E) : Γ) : padicAbsGaloisGroup p), g.2⟩, (π (g : E)).2⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    show ((π ((1 : extensionOverInertia p π) : E) : Γ) : padicAbsGaloisGroup p) = 1
    simp
  map_mul' a b := by
    apply Subtype.ext; apply Subtype.ext
    show ((π ((a * b : extensionOverInertia p π) : E) : Γ) : padicAbsGaloisGroup p) =
      ((π (a : E) : Γ) : padicAbsGaloisGroup p) * ((π (b : E) : Γ) : padicAbsGaloisGroup p)
    simp

theorem piI_val (π : E →* Γ) (g : extensionOverInertia p π) :
    (((extensionOverInertiaProj p π g : InertiaOfOpenSubgroup p Γ) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = ((π (g : E) : Γ) : padicAbsGaloisGroup p) := rfl

theorem isOpen_inertiaOfOpenSubgroup (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) :
    IsOpen ((InertiaOfOpenSubgroup p Γ : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) :=
  hΓ.preimage continuous_subtype_val

theorem compactSpace_ker_galois_extension [CompactSpace E] (π : E →* Γ) (hπ : Continuous π) : CompactSpace π.ker :=
  isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hπ : IsClosed (π.ker : Set E)).isCompact
end

theorem exists_section_galois_extension : ExistsSectionGaloisGroupExtension p := by
  intro Γ E _ _ _ _ _ _ π hΓ hπ hsurj hPk
  let EI := extensionOverInertia p π
  have hcl : IsClosed (EI : Set E) :=
    (padicInertiaSubgroup_closed p).preimage (continuous_subtype_val.comp hπ)
  have : CompactSpace EI := isCompact_iff_compactSpace.mp hcl.isCompact
  let πI : EI →* InertiaOfOpenSubgroup p Γ := extensionOverInertiaProj p π
  have hπI : Continuous πI :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_subtype_val.comp (hπ.comp continuous_subtype_val)) _) _
  have hsI : Function.Surjective πI := by
    intro σ
    obtain ⟨g, hg⟩ := hsurj ⟨((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), σ.2⟩
    have hg' : ((π g : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := by rw [hg]
    refine ⟨⟨g, ?_⟩, ?_⟩
    · show ((π g : Γ) : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p
      rw [hg']; exact (σ : padicInertiaSubgroup p).2
    · apply Subtype.ext; apply Subtype.ext
      exact hg'
  have hker : ∀ g : πI.ker, (((g : EI) : E)) ∈ π.ker := by
    intro g
    have h1 : πI (g : EI) = 1 := g.2
    have h2 := piI_val p π (g : EI)
    rw [show extensionOverInertiaProj p π (g : EI) = 1 from h1] at h2
    apply Subtype.ext
    rw [← h2]; rfl
  let j : πI.ker →* π.ker := (EI.subtype.comp πI.ker.subtype).codRestrict π.ker hker
  have hj : Topology.IsInducing j := by
    refine (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).mp ?_
    have h2 : Topology.IsInducing ((Subtype.val : EI → E) ∘ (Subtype.val : πI.ker → EI)) :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    exact h2
  have : CompactSpace π.ker := compactSpace_ker_galois_extension p π hπ
  obtain ⟨s0, hs0c, hs0⟩ := AbsoluteGrothendieck.InertiaProjectiveLifting.inertiaProjectiveProP_holds p (InertiaOfOpenSubgroup p Γ) EI πI (isOpen_inertiaOfOpenSubgroup p hΓ) hπI hsI
    (AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences.proP_ind p j hj hPk)
  let s : InertiaOfOpenSubgroup p Γ →* E := EI.subtype.comp s0
  have hsc : Continuous s := continuous_subtype_val.comp hs0c
  have hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := by
    intro σ
    have h := piI_val p π (s0 σ)
    rw [show extensionOverInertiaProj p π (s0 σ) = σ from hs0 σ] at h
    exact h.symm
  let ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker := MulAut.conjNormal.comp s
  have hρ : ∀ σ (f : π.ker), ((ρ σ f : π.ker) : E) = s σ * f * (s σ)⁻¹ := fun σ f =>
    MulAut.conjNormal_apply _ _
  refine ⟨ρ, ⟨s, hsc, hs, hρ⟩, ?_⟩
  show Continuous fun q : InertiaOfOpenSubgroup p Γ × π.ker => ρ q.1 q.2
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ fun q : InertiaOfOpenSubgroup p Γ × π.ker => ρ q.1 q.2) =
      fun q => s q.1 * q.2 * (s q.1)⁻¹ := by
    funext q; exact hρ q.1 q.2
  rw [this]
  exact ((hsc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
    (hsc.comp continuous_fst).inv

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension
