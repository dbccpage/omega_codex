import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.GaussianForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.LiftableForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.UniquenessSets
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.ClassicalPoints
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Chars

variable {p : ℕ} [Fact p.Prime] {ι G Λ C : Type} [Fintype ι] [DecidableEq ι] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G)
  [CommRing Λ] [IsLocalRing Λ] [NormedField C] [NormedAlgebra ℚ_[p] C]

def IsWeights (P : Chars G C → C) : Prop :=
  ∃ (α : Type) (s : Finset α) (c : α → G →₀ C) (κ : α → C) (μ : G →ₜ* Multiplicative ℚ_[p]), (∀ i ∈ s, linForm (c i) E.ℓ ≠ 0) ∧
    (∀ i ∈ s, ∀ q : ℚ_[p], linForm (c i) μ ≠ algebraMap _ C q * linForm (c i) E.ℓ) ∧ ∀ χ, P χ = ∏ i ∈ s, (logForm (c i) χ + κ i)

def Extends (r : ℕ) (A : Chars G C → Bool → Finset ι → C) : Prop := ∃ P, IsWeights E P ∧ ∃ U ∈ E.near C,
  ∀ ϖ : C, ϖ ≠ 0 → ‖ϖ‖ < 1 → ∀ π : tateAlg (ball C (.univ : Set G) ‖ϖ‖), π = 0 ∨ Prime π →
    ∃ (β : Fin r → Fin r) (z : _ → _ → tateAlg (ball C (.univ : Set G) ‖ϖ‖)) (δ g : tateAlg (ball C (.univ : Set G) ‖ϖ‖)), ¬ π ∣ δ ∧ g ≠ 0 ∧
      ∀ χ, g.1 χ ≠ 0 → χ.1 ∈ U → IsGauss β (fun J a => (z J a).1 χ) ∧ Cuts β (fun J a => (z J a).1 χ) (P χ * δ.1 χ) (A χ)

variable (p Λ) in
structure CPt extends Fam.Pt p Λ where
  𝒞 : Type
  [field : NormedField 𝒞] [algebra : NormedAlgebra ℚ_[p] 𝒞] [ultra : IsUltrametricDist 𝒞] [complete : CompleteSpace 𝒞] [closed : IsAlgClosed 𝒞]
  ι : toPt.C.WW →+* 𝒞
  point : IsPoint ι
  inj : Function.Injective ι

attribute [instance] CPt.field CPt.algebra CPt.ultra CPt.complete CPt.closed

structure CPt.Extends (x : CPt p Λ) (r : ℕ) (A : Bool → Finset ι → E.𝔸 Λ) : Prop where
  isOver : ∀ t J, (E.spec x.f (A t J)).IsOver
  out : LagrangianBundles.Extends (C := x.𝒞) E r fun χ t J => E.val x.ι (E.spec x.f (A t J)) χ

def Forms.Extends {D : R.Setting p} (F : Forms D (E.𝔸 Λ)) (L : D.Layer) (Q : Finset D.Probe) : Prop :=
  ∀ b ≠ 0, ∃ x : CPt p Λ, x.f b ≠ 0 ∧ ∀ M, M = L ∨ M = ⊤ → x.Extends E M.r (F.lay M Q)

end ArtinSoluble.L.LagrangianBundles
