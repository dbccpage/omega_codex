import Gln.AnabelianGeometry.Foundations.FreeProPGroup.TruncatedMagnusMap
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

namespace PadicSections
namespace U

open LemD

def FreeStages.Mono : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) (n : ℕ) (v : FreeGroup X),
    LemD.InD (ZMod p) (n + 1) v → LemD.InD (ZMod p) n v

def FreeStages.Letter : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) (v : FreeGroup X),
    ¬ LemD.InD (ZMod p) n v → ∃ x₁ : X,
      (LemD.magnusAuxiliaryRingMap (ZMod p) X n v : LemD.Trunc (ZMod p) X n) ≠ LemD.magnusAuxiliaryRingMap (ZMod p) X n (LemD.kill x₁ v)

def FreeStages.DegInv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Φ : Type) [Group Φ] (X X' : Type) [Fintype X] [Fintype X']
    (e : FreeGroup X →* Φ) (e' : FreeGroup X' →* Φ), Function.Injective e →
    Function.Injective e' → e.range = e'.range → ∀ (n : ℕ) (v : FreeGroup X) (v' : FreeGroup X'),
    e v = e' v' → LemD.InD (ZMod p) n v → LemD.InD (ZMod p) n v'

def FreeStages.IsTree (p : ℕ) {Φ F : Type} [Group Φ] [Group F] [TopologicalSpace F]
    (ι : Φ →* F) (Nd : Subgroup Φ → Prop) : Prop :=
  Nd ⊤ ∧ ∀ Ψ, Nd Ψ → ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (e : FreeGroup X →* Φ),
    Function.Injective e ∧ e.range = Ψ ∧
    (∃ U : Subgroup F, IsOpen (U : Set F) ∧ ∀ v, ι (e v) ∈ U → LemD.ab p v = 1) ∧
    ∀ x₁ : X, Nd ((LemD.H p x₁).map e)

def FreeStages.TreeDepthOpenSubgroup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ι : FreeGroup Bool →* F) (Nd : Subgroup (FreeGroup Bool) → Prop),
    FreeStages.IsTree p ι Nd → ∀ n : ℕ,
    ∃ U : Subgroup F, IsOpen (U : Set F) ∧ ∀ v, ι v ∈ U → LemD.InD (ZMod p) n v

def FreeStages.MagnusFactorsFinitePQuotient : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Finite X] (Q : Type) [Group Q] [Finite Q],
    IsPGroup p Q → ∀ π : FreeGroup X →* Q, ∃ n, ∀ v, LemD.InD (ZMod p) n v → π v = 1

def FreeStages.Factor : Prop :=
  ∀ (p : ℕ) {Φ F : Type} [Group Φ] [Group F] [TopologicalSpace F] (ι : Φ →* F),
    IsProP p F → Dense (ι.range : Set F) → ∀ (Q : Type) [Group Q] [Finite Q] (π : Φ →* Q)
    (U : Subgroup F), IsOpen (U : Set F) → (∀ v, ι v ∈ U → π v = 1) →
    ∃ φ : F →* Q, IsOpen (φ.ker : Set F) ∧ ∀ v, φ (ι v) = π v

end U
end PadicSections
