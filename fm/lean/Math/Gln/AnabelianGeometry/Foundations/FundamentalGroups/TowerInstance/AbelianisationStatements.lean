import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.AbelianizedLayer

noncomputable section

namespace PadicSections
namespace G
namespace CcGFiveH

open B

def contHomVanishingOn {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) (Z : Set G) (q : ℕ) :
    Submodule (ZMod q) (U → ZMod q) :=
  FiniteLevelTraceDefs.ContinuousHomToZMod U q ⊓
  { carrier := {f | ∀ u : U, (u : G) ∈ Z → f u = 0}
    add_mem' := by intro a b ha hb u hu; simp [ha u hu, hb u hu]
    zero_mem' := by intro u _; rfl
    smul_mem' := by intro c a ha u hu; simp [ha u hu] }

def ZlL : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (U : Subgroup G), IsOpen (U : Set G) →
  ∀ (Z : Set G) (d : ℕ), (∀ c : ℕ, 1 ≤ c → ∃ (_ : Module.Free (ZMod (l ^ c)) (contHomVanishingOn U Z (l ^ c)))
      (_ : Module.Finite (ZMod (l ^ c)) (contHomVanishingOn U Z (l ^ c))),
      Module.finrank (ZMod (l ^ c)) (contHomVanishingOn U Z (l ^ c)) = d) →
  ∃ ψ : U →* Multiplicative (Fin d → ℤ_[l]), Continuous ψ ∧ Function.Surjective ψ ∧
    (∀ u, ψ u = 1 ↔ ∀ c : ℕ, 1 ≤ c → ∀ f ∈ contHomVanishingOn U Z (l ^ c), f u = 0) ∧
    ∀ β : U ≃* U, Continuous β →
      (∀ c : ℕ, 1 ≤ c → ∀ f ∈ contHomVanishingOn U Z (l ^ c), (fun u => f (β u)) ∈ contHomVanishingOn U Z (l ^ c)) →
      ∃ A : Matrix (Fin d) (Fin d) ℤ_[l],
        (∀ u, Multiplicative.toAdd (ψ (β u)) = A.mulVec (Multiplicative.toAdd (ψ u))) ∧
        ∀ c : ℕ, 1 ≤ c → ∀ (_ : Module.Free (ZMod (l ^ c)) (contHomVanishingOn U Z (l ^ c)))
          (_ : Module.Finite (ZMod (l ^ c)) (contHomVanishingOn U Z (l ^ c))) (Aβ : contHomVanishingOn U Z (l ^ c) →ₗ[ZMod (l ^ c)] contHomVanishingOn U Z (l ^ c)),
          (∀ f u, (Aβ f).1 u = f.1 (β u)) →
          LinearMap.charpoly Aβ = A.charpoly.map (PadicInt.toZModPow c)

def TowerPlacesConjugate₂ : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), IsAlgClosed A → Algebra.IsAlgebraic L A →
  ∀ W₁ W₂ : towerPlace k L A l S, W₁.1.comap (algebraMap L _) = W₂.1.comap (algebraMap L _) →
    ∃ σ : towerGaloisGroup₂ k L A l S, ∀ a, σ a ∈ W₂.1 ↔ a ∈ W₁.1

end CcGFiveH
end G
end PadicSections
