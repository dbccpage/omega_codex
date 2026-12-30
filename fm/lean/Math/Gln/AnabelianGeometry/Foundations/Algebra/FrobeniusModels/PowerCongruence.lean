import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing

noncomputable section

namespace PadicSections
namespace G
namespace StableImageTrace

open Polynomial

def PowCong : Prop :=
  ∀ (R : Type) [CommRing R] (p : ℕ), p.Prime → ∀ a b : R, (∃ c, a - b = p * c) → ∀ κ, 1 ≤ κ →
    ∃ c, a ^ (p ^ (κ - 1)) - b ^ (p ^ (κ - 1)) = (p : R) ^ κ * c

def ContrA0 : Prop :=
  ∀ (R : Type) [CommRing R] (p f κ : ℕ), p.Prime → 1 ≤ f → (p : R) ^ κ = 0 →
    ∀ Y : Finset R, (∀ a ∈ Y, a ^ (p ^ f) = a ∧ IsUnit a) →
    ∀ (D : PsiSemilinearData.Dat (A0 R Y) (p ^ f)) [NeZero (p ^ f)], D.si (yA R Y) = yA R Y ^ (p ^ f) →
    (∀ r : R, D.si (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R[X] (A0 R Y) (C r)) →
    D.y = yA R Y →
    ∃ C : ℕ, ∀ N, ∀ x ∈ PoleOrderFiltrationStep R Y N, PsiSemilinearData.psi D x ∈ PoleOrderFiltrationStep R Y (N / p ^ f + C)

def TrBlk : Prop :=
  ∀ (R : Type) [CommRing R] (A0 A : Type) [CommRing A0] [CommRing A] [Algebra R A0] [Algebra A0 A]
    [Algebra R A] [IsScalarTower R A0 A] (d : ℕ) (m : Module.Basis (Fin d) A0 A)
    (F : Submodule R A0) [Module.Free R F] [Module.Finite R F]
    (φ : Fin d → Fin d → Module.End R A0) (Φ : Module.End R A),
    (∀ k l, ∀ c ∈ F, φ k l c ∈ F) →
    (∀ (c : A0) l, Φ (c • m l) = ∑ k, φ k l c • m k) →
    ∀ (hF : ∀ x ∈ (⨆ l, F.map ((LinearMap.toSpanSingleton A0 A (m l)).restrictScalars R)),
        Φ x ∈ ⨆ l, F.map ((LinearMap.toSpanSingleton A0 A (m l)).restrictScalars R))
      (hφ : ∀ l, ∀ c ∈ F, φ l l c ∈ F),
    LinearMap.trace R _ (Φ.restrict hF) = ∑ l, LinearMap.trace R F ((φ l l).restrict (hφ l))

def TrFib : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [Finite R] (p Q : ℕ), p.Prime →
    IsLocalRing.maximalIdeal R = Ideal.span {(p : R)} →
    Nat.card (IsLocalRing.ResidueField R) = Q →
    ∀ G : R[X], G.Monic → IsUnit (aeval (AdjoinRoot.root G) (derivative G)) →
    ∀ φ : AdjoinRoot G ≃ₐ[R] AdjoinRoot G, (∀ x, ∃ c, φ x - x ^ Q = p * c) →
    ∀ b : AdjoinRoot G,
      LinearMap.trace R (AdjoinRoot G)
          ((φ.symm.toLinearEquiv.toLinearMap) ∘ₗ LinearMap.mulLeft R b) =
        ∑ᶠ x ∈ {x : AdjoinRoot G →ₐ[R] R | x.comp φ.toAlgHom = x}, x b

end StableImageTrace
end G
end PadicSections
