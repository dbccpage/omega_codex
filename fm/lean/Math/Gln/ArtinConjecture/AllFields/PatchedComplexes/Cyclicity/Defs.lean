import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.IdealDefs
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory Ideal
variable {A : Type} [CommRing A] {r : ℕ} {E X : Cx A}

structure Frame.Over [IsLocalRing A] (Φ : Frame r E X) (p q : ℕ) (u : Fin (r + 1) → A) (σ : Fin (r + 1)) (g j : ℤ) (𝔯 : Ideal A)
    (L : Bool → A) (dL : Fin (r + 1) → A) : Prop where
  units : IsUnits p q u σ
  cut : Φ.IsCut p u g
  line : IsLine E (ParameterIdeal u) j 𝔯
  laws : ∃ Z dZ, Φ.Laws p u g Z dZ ∧ (∀ s, HasVal (ParameterIdeal u) j (Z s) (L s)) ∧ ∀ a, HasVal (ParameterIdeal u) j (dZ a) (dL a)

structure IsExterior (p : ℕ) (u : Fin (r + 1) → A) (κ : Cap r → Mat X X) (k : ℤ) (𝔰 : Ideal A) (dL : Fin (r + 1) → A) : Prop where
  ch : ∀ a, IsChainMapMod (spanPSupIU p u) 1 (κ (some a))
  deriv : ∀ a, ∃ D : Derivation ℤ A (A ⧸ spanPSupIU p u), (∀ b, D (u b) = if a = b then 1 else 0) ∧ IsDeriv D (κ (some a))
  top : IsTop X (spanPSupIU p u) k 𝔰
  gen : ∃ y ∈ cyc X (spanPSupIU p u) (k - r), (∀ a ∈ 𝔰, a • y ∈ boundary₂ X (spanPSupIU p u) (k - r)) ∧
    ∑ a, dL a • κ (some a) (k - r) (k - r + 1) y ∈ boundary₂ X (spanPSupIU p u) (k - r + 1) ∧
    ∀ i, cyc X (spanPSupIU p u) i ≤ boundary₂ X (spanPSupIU p u) i ⊔
      Submodule.span A {x | ∃ η : List (Fin (r + 1)), k - r + η.length = i ∧ x = word κ (η.map some) (k - r) i y}

end ArtinAllFields.CyclicPatchedModules
