import Gln.AnabelianGeometry.PadicSection.Index.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisibilityTorsionPairing

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (Dv deg gen)

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)}

structure IsWeilPairing (e : ℕ → J Y → J Y → PadicAlgCl p) : Prop where
  pair : AbsoluteGrothendieck.PicTorsionPairing.Pair e
  eq : ∀ N x y ζ, 1 ≤ N → AbsoluteGrothendieck.PicTorsionPairing.IsWeilPairingValue N x y ζ → e N x y = ζ
  equivariant : ∀ (τ : PadicAlgCl p ≃+* PadicAlgCl p) (σ : RingAut Y.F),
    Semi (X := Y) (Y := Y) τ σ → ∀ (N : ℕ) (x y : J Y), 1 ≤ N → N • x = 0 → N • y = 0 →
      e N (aJ σ x) (aJ σ y) = τ (e N x y)

namespace GaloisModel
variable (M : GaloisModel Y)

def TateBound (n : ℕ) : Prop :=
  ∀ (r : ℕ) (e : ℕ → J Y → J Y → PadicAlgCl p) (Z : AddSubgroup (M.Γ → J Y)), IsWeilPairing e →
    M.IsUnipotent n r → (∀ z ∈ Z, M.IsCocycle (n ^ r) z) →
    (∀ z ∈ Z, ∀ z' ∈ Z, M.Orthogonal (e (n ^ r)) z z') →
    Finite Z ∧ Nat.card Z ≤ (n ^ r) ^ (gen (PadicAlgCl p) Y.F * (2 + wildDegree M.Γ n))

def KummerIsotropic : Prop :=
  ∀ (N : ℕ) (e : ℕ → J Y → J Y → PadicAlgCl p) (z z' : M.Γ → J Y), 1 ≤ N → IsWeilPairing e →
    M.IsKummerCocycle N z → M.IsKummerCocycle N z' → M.Orthogonal (e N) z z'

def MattuckBound (n : ℕ) : Prop :=
  ∀ r : ℕ, (((n ^ r) ^ (gen (PadicAlgCl p) Y.F * (2 + wildDegree M.Γ n)) : ℕ) : ℕ∞) ≤
    ((fun (x : J Y) (γ : M.Γ) => aJ (M.ρ γ) x - x) '' {x | n ^ r • x ∈ M.points}).encard

end GaloisModel
end MainClauses.AnabelianReciprocity.PadicSection.Index
