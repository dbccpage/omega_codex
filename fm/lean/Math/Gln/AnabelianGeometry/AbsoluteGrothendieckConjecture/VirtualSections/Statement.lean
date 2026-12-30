import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalPoints.Defs

namespace AbsoluteGrothendieck.VirtualSectionRetraction
open AbsoluteGrothendieck.VirtualCharacterLemmas AbsoluteGrothendieck.LocalPointsOfSections Pointwise
noncomputable section

section
variable {P G : Type} [Group P] [TopologicalSpace P] [Group G] [TopologicalSpace G]
structure Lam (res : P →* G) (Φ : (P → ℂ) → G → ℂ) : Prop where
  auxiliaryChoiceDatum : ∀ θ, VCh θ → VCh (Φ θ)
  add : ∀ θ η, VCh θ → VCh η → Φ (θ + η) = Φ θ + Φ η
  mul : ∀ θ η, VCh θ → VCh η → Φ (θ * η) = Φ θ * Φ η
  ret : ∀ θ : G → ℂ, VCh θ → Φ (θ ∘ res) = θ
  psi : ∀ θ (j : ℕ), 0 < j → VCh θ → VCh (fun d => θ (d ^ j)) →
    Φ (fun d => θ (d ^ j)) = fun g => Φ θ (g ^ j)
structure IsVirtualSection (res : P →* G) (C0 : G → Set P) : Prop where
  cls : ∀ g, ∃ d0, res d0 = g ∧ C0 g = {d | ∃ e, d = e * d0 * e⁻¹}
  lc : ∀ U : Subgroup P, U.Normal → IsOpen (U : Set P) → IsLocallyConstant fun g => C0 g * (U : Set P)
  v1 : ∀ χ, IsOpenKernelCharacter χ → ∃ θ, VCh θ ∧ ∀ g, ∀ d ∈ C0 g, χ d = θ g
  v2 : ∀ g, ∀ d ∈ C0 g, ∀ j : ℕ, 0 < j → d ^ j ∈ C0 (g ^ j)
end

def RetractionGivesClassMap : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k)
  (Φ : (PP k → ℂ) → GG k → ℂ), IsRes res → Lam res Φ →
  ∃ C0, IsVirtualSection res C0 ∧ ∀ θ, VCh θ → ∀ g, ∀ d ∈ C0 g, θ d = Φ θ g
def VirtualSectionExtends : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k)
  (C0 : GG k → Set (PP k)), IsRes res → IsVirtualSection res C0 → ∃ C, IsVirtualSection₂ res C ∧ ∀ g, C ⊤ g = C0 g
def RetractionIsSectionPullback : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k)
  (Φ : (PP k → ℂ) → GG k → ℂ), IsRes res → Lam res Φ →
  ∃ s : GG k →* PP k, Continuous s ∧ (∀ g, res (s g) = g) ∧ ∀ θ, VCh θ → Φ θ = θ ∘ s
def SectionPullbackIsRetraction : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k)
  (s : GG k →* PP k), Continuous s → (∀ g, res (s g) = g) → Lam res fun θ => θ ∘ s
end
end AbsoluteGrothendieck.VirtualSectionRetraction
