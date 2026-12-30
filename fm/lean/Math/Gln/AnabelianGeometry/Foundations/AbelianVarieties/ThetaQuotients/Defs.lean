import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

namespace PadicSections.G.ThetaQuotientsDefs

open PadicSections.G.ThetaVarieties

def i1 {r : ℕ} (v : Fin (r + 1) → ℤ) : Fin (r + 2) → ℤ := Fin.cons (v 0) (Fin.cons 0 (Fin.tail v))

def i2 {r : ℕ} (v : Fin (r + 1) → ℤ) : Fin (r + 2) → ℤ := Fin.cons 0 (Fin.cons (v 0) (Fin.tail v))

def lift {r : ℕ} (ν : (Fin (r + 1) → ℤ) →₀ ℤ) : (Fin (r + 2) → ℤ) →₀ ℤ :=
  ν.mapDomain i1 - ν.mapDomain i2

def gf {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {r : ℕ}
    (ν : (Fin (r + 1) → ℤ) →₀ ℤ) (B : Fin r → T.M) (X : T.M) : Ω :=
  ν.prod fun v n => T.ϑ (T.intLinearCombination v (Fin.cons X B)) ^ n

def LiftAnnihilatesDegreeTwo : Prop :=
  ∀ (r : ℕ) (ν : (Fin (r + 1) → ℤ) →₀ ℤ), (ν.sum fun v n => n * v 0) = 0 →
    (ν.sum fun v n => n * v 0 ^ 2) = 0 →
    (∀ j : Fin r, (ν.sum fun v n => n * (v 0 * v j.succ)) = 0) → K2 (lift ν)

def LatticeInvarianceStatement : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω),
    (∀ X (y : T.Λ), T.ϑ (X + y) = T.c y * T.χv y X * T.ϑ X) →
    (∀ y y' : T.Λ, T.χ y y' = T.χ y' y ∧
      T.c (y + y') = T.c y * T.c y' * Additive.toMul (T.χ y y')) →
    ∀ (r : ℕ) (B : Fin r → T.M) (ν : (Fin (r + 1) → ℤ) →₀ ℤ),
    (ν.sum fun v n => n * v 0) = 0 → (ν.sum fun v n => n * v 0 ^ 2) = 0 →
    (∀ j : Fin r, (ν.sum fun v n => n * (v 0 * v j.succ)) = 0) →
    ∀ X, ∀ y ∈ T.Λ, gf T ν B (X + y) = gf T ν B X

end PadicSections.G.ThetaQuotientsDefs
