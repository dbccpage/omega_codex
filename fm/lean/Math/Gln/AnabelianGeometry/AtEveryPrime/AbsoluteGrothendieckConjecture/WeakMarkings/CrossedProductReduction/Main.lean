import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProductReduction.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProductReduction.SetSectionData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.CharacterStatements

namespace AbsoluteGrothendieck.WeakMarkings.CrossedProductReduction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.FactorSystem

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem character_eq_chi_on_open_of_eq_on_inertia_atEveryPrime (hL : AbsoluteGrothendieck.WeakMarkings.U.CyclotomicNearOneOfManyCuspsAtEveryPrime p 1) (hp : 2 ≤ p) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* Γ) {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} {u : Γ →* ℤ_[p]ˣ}
    (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π) (hsurj : Function.Surjective π) (hP : ProP p π.ker)
    (hMS : MarkSys p α β x) (hMU : IsWeakMarking p π x u) (huc : Continuous fun σ : Γ => ((u σ : ℤ_[p]ˣ) : ℤ_[p]))
    (hu : ∀ σ : Γ, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → u σ = padicCyclotomicChar (σ : padicAbsGaloisGroup p))
    (hWE : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) (hNS : NoStableNoncuspidalClassInExtension p π x) : ChO p u := by
  obtain ⟨ρ, ⟨s0, hs0c, hs0, hρ⟩, hM, hW, hG, hAt, hN⟩ :=
    weak_marking_exists_inertia_action_atEveryPrime hp π hΓ hπ hsurj hP hMS hMU hu hWE hNS ⟨0, hMS.1⟩
  obtain ⟨s, hsc, hs, hsC⟩ := exists_continuous_section_extending_inertia p AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections.profinite_surjection_section π hΓ hπ hsurj s0 hs0c hs0
  have hs1 : s 1 = 1 := by
    have h := hsC ⟨1, one_mem_inertiaSet p Γ⟩
    rw [toInertia_one, map_one] at h
    exact h
  have hsH : ∀ σ τ : Γ, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → (τ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p →
      s (σ * τ) = s σ * s τ := by
    intro σ τ hσ hτ
    have h := hsC ⟨σ * τ, mul_mem_inertiaSet p ⟨σ, hσ⟩ ⟨τ, hτ⟩⟩
    have h1 : s σ = s0 (rdI p ⟨σ, hσ⟩) := hsC ⟨σ, hσ⟩
    have h2 : s τ = s0 (rdI p ⟨τ, hτ⟩) := hsC ⟨τ, hτ⟩
    rw [h1, h2, ← map_mul, ← toInertia_mul p ⟨σ, hσ⟩ ⟨τ, hτ⟩ (mul_mem_inertiaSet p ⟨σ, hσ⟩ ⟨τ, hτ⟩)]
    exact h
  have hsρ : ∀ (τ : InertiaOfOpenSubgroup p Γ) (σ : Γ), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) →
      ∀ f : π.ker, ((ρ τ f : π.ker) : E) = s σ * f * (s σ)⁻¹ := by
    intro τ σ h f
    have hσ : (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p := h ▸ (τ : padicInertiaSubgroup p).2
    have h1 : s σ = s0 (rdI p ⟨σ, hσ⟩) := hsC ⟨σ, hσ⟩
    have h2 : rdI p ⟨σ, hσ⟩ = τ := Subtype.ext (Subtype.ext h)
    rw [h1, h2]
    exact hρ τ f
  exact hL (rdXAtEveryPrime p π hπ ρ g n α β x hM hW hG)
    (weakMarkingFactorSystemExtensionAtEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ u huc hu hMU hWE) ⟨0, hMS.1⟩ hAt hMS.1 hN

theorem weakHypothesesSuffice_of_local_section_atEveryPrime (hL : AbsoluteGrothendieck.WeakMarkings.U.CyclotomicNearOneOfManyCuspsAtEveryPrime p 1) : AbsoluteGrothendieck.WeakMarkings.WeakMarkingCharacterEqChiOnOpenAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x u hΓ hπ hsurj hP hMS hMU ⟨huc, U, hU, hu⟩ hWE hNS
  have ho : IsOpen ((Γ ⊓ U : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := hΓ.inter hU
  have hle : Γ ⊓ U ≤ Γ := inf_le_left
  have := compactSpace_over_of_isOpen hπ ho
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := weak_hypotheses_restrict hπ hsurj hP hMS hWE hNS ho hle
  obtain ⟨V, hV, hv⟩ := character_eq_chi_on_open_of_eq_on_inertia_atEveryPrime p hL hp (NodalSurfaceGroup.res π (Γ ⊓ U)) ho b1 b2 b3 b4 (isWeakMarking_restrict hMU hle)
    (huc.comp (continuous_subtype_val.subtype_mk fun σ : (Γ ⊓ U : Subgroup (padicAbsGaloisGroup p)) => hle σ.2))
    (fun σ hσ => hu ⟨σ, hle σ.2⟩ σ.2.2 hσ) b5 b6
  exact ⟨V ⊓ U, hV.inter hU, fun σ hσ => hv ⟨σ, σ.2, hσ.2⟩ hσ.1⟩

end

end AbsoluteGrothendieck.WeakMarkings.CrossedProductReduction
