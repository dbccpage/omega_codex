import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.Isomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.Transport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.SetSection

namespace AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isCurveE_of_noStableNoncuspidalClass (hS : Sec_Cut) (hC : Ctx_Cut p) (m : ℕ) (hL : CrossedProductLocalTheorem p m) (hp : p ≠ 2)
    (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p)))
    (hπ : Continuous π) (hsurj : Function.Surjective π) (hP : ProP p π.ker) (hMS : MarkSys p α β x)
    (hME : IsMarkedExtension p π x) (hWE : KernelHomologyHodgeTateZeroOne p π) (hNS : NoStableNoncuspidalClassInExtension p π x) (hm : m ≤ n) :
    IsCurveE p π.ker.subtype π x g := by
  obtain ⟨ρ, ⟨s0, hs0c, hs0, hρ⟩, hM, hW, hG, hAt, hN⟩ :=
    hC hp Γ E π g n α β x ⟨0, hMS.1⟩ hΓ hπ hsurj hP hMS hME hWE hNS
  obtain ⟨s, hsc, hs, hsC⟩ := exists_continuous_section_extending_inertia p hS π hΓ hπ hsurj s0 hs0c hs0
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
  have h := hL (rdX p π hπ ρ g n α β x hM hW hG)
    (rdA π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE) ⟨0, hMS.1⟩ hAt hm hN
  exact isCurveE_of_extension_iso (Γ := Γ) (F := π.ker) π.ker.subtype π
    (GroupCrossedProduct.inl (A := rdA π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE))
    (GroupCrossedProduct.rightHom (A := rdA π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE))
    (rdθ π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)
    (rdθ_cont π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)
    (rdθ_bij π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)
    (rdθ_inl π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)
    (rdθ_right π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE) x g h

theorem reduction_to_crossed_products : Red_Cut p := by
  intro hS hC
  refine ⟨fun hL hp Γ E _ _ _ _ _ _ π g n α β x hΓ hπ hsurj hP hMS hME hWE hNS hn => ?_,
    fun hL hp Γ E _ _ _ _ _ _ π g n α β x hΓ hπ hsurj hP hMS hME hWE hNS => ?_⟩
  · exact isCurveE_of_noStableNoncuspidalClass p hS hC 2 hL hp Γ E π g n α β x hΓ hπ hsurj hP hMS hME hWE hNS hn
  · exact isCurveE_of_noStableNoncuspidalClass p hS hC 1 hL hp Γ E π g n α β x hΓ hπ hsurj hP hMS hME hWE hNS hMS.1

end
end AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
