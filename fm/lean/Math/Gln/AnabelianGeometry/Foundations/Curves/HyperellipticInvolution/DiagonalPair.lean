import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace NonHyperellipticDiagonalPair

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def dg (𝒯 : T2 K k) : T2 K k where
  T := 𝒯.T'
  T' := 𝒯.T'
  Pg := 𝒯.Pg
  d := 𝒯.d
  ρ := 𝒯.ρ'
  ρ' := 𝒯.ρ'

theorem diagonalPair_ok (𝒯 : T2 K k) (l : ℕ) (h : 𝒯.IsValidTowerPair l) : (dg 𝒯).IsValidTowerPair l :=
  ⟨h.2.1, h.2.1, fun y => ⟨{y}, fun _ hg => hg y (Finset.mem_singleton_self y)⟩, h.2.2.2.1, h.2.2.2.2⟩

def HyperellipticInvolutionExists : Prop :=
  ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → B.IsFunField k F →
  ∀ g : ℤ, B.IsGenus k F g → 2 ≤ g → ∀ D : B.HDiv k F, B.HDiv.deg D = 2 →
    2 ≤ Module.finrank k (B.LSp D) →
  ∃ ω : F ≃ₐ[k] F, (∀ σ : F ≃ₐ[k] F, σ.trans ω = ω.trans σ) ∧
    ∀ x ∈ AddCommGroup.primaryComponent (B.Pic k F) l, B.Pic.push (kaA ω) x = -x

def GenusTwoDegreeTwoPencil : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → B.IsFunField k F →
    B.IsGenus k F 2 → ∃ D : B.HDiv k F, B.HDiv.deg D = 2 ∧ 2 ≤ Module.finrank k (B.LSp D)

def HGenUp : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E], IsAlgClosed k →
    B.IsFunField k F → B.IsFunField k E → ∀ (_ : F →ₐ[k] E) (g g' : ℤ), B.IsGenus k F g →
    B.IsGenus k E g' → 2 ≤ g → 2 ≤ g'

def GenEx : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → B.IsFunField k F →
    ∃ g : ℕ, B.IsGenus k F g

end NonHyperellipticDiagonalPair

end PadicSections.G.Mv
