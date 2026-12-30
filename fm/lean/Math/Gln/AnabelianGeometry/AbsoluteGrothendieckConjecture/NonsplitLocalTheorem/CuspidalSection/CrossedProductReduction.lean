import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.Main

namespace AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
noncomputable section

theorem crossedProduct_split_of_split {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E E' F : Type} [Group E]
    [TopologicalSpace E] [Group E'] [TopologicalSpace E'] [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ι : F →* E) (pr : E →* Γ) (ι' : F →* E') (pr' : E' →* Γ) (θ : E ≃* E')
    (hθ : Continuous θ.symm) (hι : ∀ f : F, θ (ι f) = ι' f) (hpr : ∀ e : E, pr' (θ e) = pr e)
    {n : ℕ} (x : Fin n → F) (h : AbsoluteGrothendieck.CrossedProductExtension.Split p ι' pr' x) : AbsoluteGrothendieck.CrossedProductExtension.Split p ι pr x := by
  obtain ⟨G3, s, y, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨G3, θ.symm.toMonoidHom.comp s, y, h1, hθ.comp h2, fun σ => ?_, h4, h5, fun σ => ?_⟩
  · show ((pr (θ.symm (s σ)) : Γ) : padicAbsGaloisGroup p) = σ
    rw [← hpr, MulEquiv.apply_symm_apply]
    exact h3 σ
  · obtain ⟨y', hy', e⟩ := h6 σ
    refine ⟨y', hy', θ.injective ?_⟩
    show θ (ι y') = θ (θ.symm (s σ) * ι y * (θ.symm (s σ))⁻¹)
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, hι, hι, e]

theorem t2Space_SD {p : ℕ} [Fact p.Prime] {X : AbsoluteGrothendieck.L0.Ctx p} (A : AbsoluteGrothendieck.CrossedProductExtension.L0.Arith X) : T2Space (GroupCrossedProduct A) :=
  T2Space.of_injective_continuous (f := fun a : GroupCrossedProduct A => (a.left, a.right))
    (fun _ _ h => GroupCrossedProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) GroupCrossedProduct.continuous_pair

variable (p : ℕ) [Fact p.Prime]

theorem crossedProductReduction_holds : AbsoluteGrothendieck.CrossedProductExtension.CuspSectionReduction p := by
  intro hL hp Γ E _ _ _ _ _ _ π g n α β x hΓ hπ hsurj hP hMS hME hWE hNS
  obtain ⟨ρ, ⟨s0, hs0c, hs0, hρ⟩, hM, hW, hG, hAt, hN⟩ :=
    AbsoluteGrothendieck.CrossedProductExtension.InertiaSection.inertia_section_at_cusp p hp Γ E π g n α β x ⟨0, hMS.1⟩ hΓ hπ hsurj hP hMS hME hWE hNS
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
  have h := hL (rdX p π hπ ρ g n α β x hM hW hG)
    (rdA π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE) ⟨0, hMS.1⟩ hAt hMS.1 hN
  have := t2Space_SD (rdA π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)
  let θ := MulEquiv.ofBijective (rdθ π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)
    (rdθ_bij π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)
  have hθc : Continuous θ.toEquiv := rdθ_cont π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE
  exact crossedProduct_split_of_split π.ker.subtype π (GroupCrossedProduct.inl (A := rdA π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)) (GroupCrossedProduct.rightHom (A := rdA π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE)) θ
    hθc.continuous_symm_of_equiv_compact_to_t2 (fun f => rdθ_inl π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE f)
    (fun e => rdθ_right π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE e) x h

end
end AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
