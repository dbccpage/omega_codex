import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Statement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.R1

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

def evalEigenspace {CC N : Type*} [Field CC] [AddCommGroup N] [Module CC N] {d0 : ℕ}
    (na : N →ₗ[CC] N) (ev : N →ₗ[CC] (Fin d0 → CC)) (lam : CC) :
    Submodule CC (Fin d0 → CC) :=
  (LinearMap.ker (na - lam • LinearMap.id)).map ev

def abstractEigenspaceShift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (h k m d0 : ℕ) (ψ : Fin h → Fin h → ℤ_[p])
    (β : (Fin h → ℤ_[p]) →+ CC) (xt : CC) (P : Fin h → isometricAutFixing S.FF → ℤ_[p])
    (N : Type) [AddCommGroup N] [Module CC N] (na : N →ₗ[CC] N)
    (act : isometricAutFixing S.FF → N →+ N) (ev : N →ₗ[CC] (Fin d0 → CC))
    (C : Fin h → N ≃ₗ[CC] N) (V : Fin h → Matrix (Fin d0) (Fin d0) S.FF)
    (U : (Fin h → ℤ_[p]) → N ≃ₗ[CC] N)
    (L : Type) [Field L] [Algebra S.FF L] [FiniteDimensional S.FF L] [Algebra L CC]
    (π : isometricAutFixing S.FF →* (L ≃ₐ[S.FF] L)),
    isCompatibleRootsOfUnity p ε →
    Function.Injective β → (∀ a, β a ∈ S.FF) →
    (∀ σ : isometricAutFixing S.FF, σ.1 xt - xt = β (fun i => P i σ)) →
    (∀ σ (c : CC) (v : N), act σ (c • v) = σ.1 c • act σ v) →
    (∀ σ (v : N), act σ (na v) = na (act σ v)) →
    (∀ σ (v : N) (j : Fin d0), ev (act σ v) j = σ.1 (ev v j)) →
    (∀ i (v : N), na (C i v) = C i (na v - β (Pi.single i 1) • v)) →
    (∀ i (v : N), ev (C i v) = ((V i).map (fun a : S.FF => (a : CC))).mulVec (ev v)) →
    (∀ i, V i ^ (p ^ k) = 1) →
    (∀ i l, l < i → (V i * V l).map (fun a : S.FF => (a : CC)) =
      ε k ^ (PadicInt.toZModPow k (ψ i l)).val • (V l * V i).map (fun a : S.FF => (a : CC))) →
    (∀ a (v : N), na (U a v) = U a (na v + β ((p ^ k : ℕ) • a) • v)) →
    (∀ a (v : N), ev (U a v) = ev v) →
    Module.finrank CC (evalEigenspace na ev xt) = m →
    (∀ a : S.FF, algebraMap L CC (algebraMap S.FF L a) = a) →
    Function.Surjective π →
    (∀ (σ : isometricAutFixing S.FF) (x : L), σ.1 (algebraMap L CC x) = algebraMap L CC (π σ x)) →
    (∀ σ, π σ = 1 → ∀ i, PadicInt.toZModPow k (P i σ) = 0) →
    (∀ z : CC, (∀ σ, π σ = 1 → σ.1 z = z) → z ∈ Set.range (algebraMap L CC)) →
    ∃ n : isometricAutFixing S.FF → ZMod (p ^ k), factorsThroughFiniteQuotient S.FF n ∧
      ∀ σ τ, n τ - n (σ * τ) + n σ = (m : ZMod (p ^ k)) * cupCochainModPow S k ψ P σ τ

end AbsoluteGrothendieck.GaussFields.R1

end
