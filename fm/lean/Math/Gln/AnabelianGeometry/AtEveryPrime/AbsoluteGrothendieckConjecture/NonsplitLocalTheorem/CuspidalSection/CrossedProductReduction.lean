import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.CrossedProductReduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.Isomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspSections

namespace AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.FactorSystem

noncomputable section

theorem t2Space_SD_atEveryPrime {p : ℕ} [Fact p.Prime] {X : AbsoluteGrothendieck.L0.CtxAtEveryPrime p} (A : AbsoluteGrothendieck.CrossedProductExtension.L0.ArithAtEveryPrime X) : T2Space (GroupCrossedProductAtEveryPrime A) :=
  T2Space.of_injective_continuous (f := fun a : GroupCrossedProductAtEveryPrime A => (a.left, a.right))
    (fun _ _ h => GroupCrossedProductAtEveryPrime.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) GroupCrossedProductAtEveryPrime.continuous_pair
variable (p : ℕ) [Fact p.Prime]

theorem crossedProductReduction_holds_atEveryPrime : AbsoluteGrothendieck.CrossedProductExtension.CuspSectionReductionAtEveryPrime p := by
  intro hL hp Γ E _ _ _ _ _ _ π g n α β x hΓ hπ hsurj hP hMS hME hWE hNS
  obtain ⟨ρ, ⟨s0, hs0c, hs0, hρ⟩, hM, hW, hG, hAt, hN⟩ :=
    AbsoluteGrothendieck.CrossedProductExtension.InertiaSection.inertia_section_at_cusp_atEveryPrime p hp Γ E π g n α β x ⟨0, hMS.1⟩ hΓ hπ hsurj hP hMS hME hWE hNS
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
  have h := hL (rdXAtEveryPrime p π hπ ρ g n α β x hM hW hG)
    (rdAAtEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE) ⟨0, hMS.1⟩ hAt hMS.1 hN
  have := t2Space_SD_atEveryPrime (rdAAtEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)
  let θ := MulEquiv.ofBijective (rdθAtEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)
    (rdθ_bij_atEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)
  have hθc : Continuous θ.toEquiv := rdθ_cont_atEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE
  exact crossedProduct_split_of_split π.ker.subtype π (GroupCrossedProductAtEveryPrime.inl (A := rdAAtEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)) (GroupCrossedProductAtEveryPrime.rightHom (A := rdAAtEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)) θ
    hθc.continuous_symm_of_equiv_compact_to_t2 (fun f => rdθ_inl_atEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE f)
    (fun e => rdθ_right_atEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE e) x h

end

end AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
