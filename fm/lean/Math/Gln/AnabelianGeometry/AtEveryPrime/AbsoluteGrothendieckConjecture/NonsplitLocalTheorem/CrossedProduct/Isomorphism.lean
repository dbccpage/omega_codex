import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.Isomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.Data

namespace AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (hπ : Continuous π)
  (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker)
  (hM : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkedGaloisHypothesesAtEveryPrime p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x) (hW : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p ρ) (hG : AbsoluteGrothendieck.L0.Good p ρ)
  (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (s : Γ → E) (hsc : Continuous s) (hs : ∀ σ, π (s σ) = σ)
  (hs1 : s 1 = 1)
  (hsH : ∀ σ τ : Γ, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → (τ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → s (σ * τ) = s σ * s τ)
  (hsρ : ∀ (τ : InertiaOfOpenSubgroup p Γ) (σ : Γ), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) →
    ∀ f : π.ker, ((ρ τ f : π.ker) : E) = s σ * f * (s σ)⁻¹)
  (hME : IsMarkedExtension p π x) (hWE : KernelHomologyHodgeTateZeroOne p π)
local notation "AA" => rdAAtEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE

def rdθAtEveryPrime : E →* GroupCrossedProductAtEveryPrime AA where
  toFun e := ⟨kernelComponent π s hs e, π e⟩
  map_one' := by
    refine GroupCrossedProductAtEveryPrime.ext ?_ (map_one π)
    show kernelComponent π s hs 1 = 1
    apply Subtype.ext
    simp [coe_kernelComponent, hs1]
  map_mul' a b := by
    refine GroupCrossedProductAtEveryPrime.ext ?_ (map_mul π a b)
    show kernelComponent π s hs (a * b) = kernelComponent π s hs a * rdR π s (π a) (kernelComponent π s hs b) * sectionFactorSystem π s hs (π a) (π b)
    apply Subtype.ext
    simp only [Subgroup.coe_mul, coe_sectionConj, sectionFactorSystem_val, coe_kernelComponent, map_mul]
    group

theorem rdθ_cont_atEveryPrime : Continuous (rdθAtEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE) := by
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ hπ)
  refine continuous_induced_rng.2 ?_
  exact continuous_id.mul (hsc.comp hπ).inv

theorem rdθ_bij_atEveryPrime : Function.Bijective (rdθAtEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE) := by
  refine ⟨fun a b h => ?_, fun q => ?_⟩
  · have h2 : π a = π b := congrArg GroupCrossedProductAtEveryPrime.right h
    have h1 : kernelComponent π s hs a = kernelComponent π s hs b := congrArg GroupCrossedProductAtEveryPrime.left h
    have h3 := congrArg Subtype.val h1
    simp only [coe_kernelComponent, h2] at h3
    simpa using h3
  · have key : ∀ (f : π.ker) (σ : Γ), kernelComponent π s hs ((f : E) * s σ) = f ∧ π ((f : E) * s σ) = σ := by
      intro f σ
      have hf : π (f : E) = 1 := f.2
      refine ⟨Subtype.ext ?_, ?_⟩
      · simp [coe_kernelComponent, hf, hs]
      · simp [hf, hs]
    exact ⟨_, GroupCrossedProductAtEveryPrime.ext (key q.left q.right).1 (key q.left q.right).2⟩

theorem rdθ_inl_atEveryPrime (f : π.ker) :
    rdθAtEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE (π.ker.subtype f) = GroupCrossedProductAtEveryPrime.inl f := by
  have hf : π (f : E) = 1 := f.2
  refine GroupCrossedProductAtEveryPrime.ext ?_ hf
  show kernelComponent π s hs (f : E) = f
  apply Subtype.ext
  simp [coe_kernelComponent, hf, hs1]

theorem rdθ_right_atEveryPrime (e : E) :
    GroupCrossedProductAtEveryPrime.rightHom (rdθAtEveryPrime π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE e) = π e := rfl

end

end AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
