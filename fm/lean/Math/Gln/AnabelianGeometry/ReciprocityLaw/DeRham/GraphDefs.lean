import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GeometricStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph
open Matrix
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)

def filledH1 (p : ℕ) [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {n : ℕ}
    (x : Fin n → F) : Submodule ℚ_[p] (F → ℚ_[p]) where
  carrier := {f | Continuous f ∧ (∀ u w, f (u * w) = f u + f w) ∧ ∀ i, f (x i) = 0}
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun u w => by simp [hf.2.1, hg.2.1, add_add_add_comm],
    fun i => by simp [hf.2.2 i, hg.2.2 i]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun u w => by simp [hf.2.1, mul_add],
    fun i => by simp [hf.2.2 i]⟩

def FilledIsCurveRep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Subgroup (padicAbsGaloisGroup p)) (E F : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] (ι : F →* E) (π : E →* Γ) (n g N : ℕ)
    (x : Fin n → F) (b : Module.Basis (Fin N) ℚ_[p] (filledH1 p x)), IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    Continuous π → Function.Surjective π → Function.Injective ι → ι.range = π.ker →
    AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.IsQuotE p ι π x g True →
    ∃ τ, IsCurveRep N τ ∧ ∀ (e : E) (u w : F), ι w = e * ι u * e⁻¹ →
      (fun i => (b i).1 w) = τ (π e).1 *ᵥ fun i => (b i).1 u

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph
