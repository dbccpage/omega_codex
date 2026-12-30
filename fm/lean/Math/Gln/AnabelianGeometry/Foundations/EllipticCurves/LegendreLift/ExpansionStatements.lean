import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def ExpansionsNearlyOnCurve : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) i u (x y : F), x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) →
  X.ex x ∈ S.C.A ∧ X.ex y ∈ S.C.A ∧ ‖X.ex x‖ ≤ 1 ∧ ‖X.ex y‖ ≤ 1 ∧
    (∀ j n, S.C.co (X.ex x) j n ∈ k.1 ∧ S.C.co (X.ex y) j n ∈ k.1) ∧
    ‖X.ex y ^ 2 - X.ex x * (X.ex x - 1) * (X.ex x - S.C.c E.la.1)‖ ≤ ρ

def ExpansionPoleOrders : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) i u (x y : F), x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) →
  ∃ e : Fin (r + 1) → ℕ, ∀ j, (∀ n : ℤ, n < -(2 * e j : ℤ) → ‖S.C.co (X.ex x) j n‖ < 1) ∧
    (∀ n : ℤ, n < -(3 * e j : ℤ) → ‖S.C.co (X.ex y) j n‖ < 1) ∧ (0 < e j → ‖S.C.co (X.ex x) j (-(2 * e j : ℤ))‖ = 1)

end PadicSections.G.LocalCurveModels
