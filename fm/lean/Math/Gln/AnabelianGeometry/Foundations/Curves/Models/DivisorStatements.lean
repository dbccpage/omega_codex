import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def B1 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk), M.ok →
  ∀ (f : Fk) (D : B.HDiv k Fk), f ≠ 0 →
    (B.IsDivOf k Fk f D ↔ B.IsDivOf Ω M.C.F (M.j f) (M.md D))

def B2 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk), M.ok →
  ∀ D : B.HDiv k Fk, M.md D ∈ B.Prin Ω M.C.F → D ∈ B.Prin k Fk

def B3 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk), M.ok →
  ∀ (T : ThetaVarietyData k Ω) (Φ : M.C.Frm) (d : M.C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)), M.C.IsJacobianData (k0 k k Ω) T Φ d η iJ → T.IsThetaVariety p k M.C.g →
  ∀ (X : M.C.Dv) (m : ℕ), X ∈ B.DegreeZeroDivisors Ω M.C.F → m • X ∈ B.Prin Ω M.C.F → ¬ p ∣ m →
    ∃ D : B.HDiv k Fk, X - M.md D ∈ B.Prin Ω M.C.F

def B4 : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime] (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk), M.ok →
  ∀ (T : ThetaVarietyData k Ω) (Φ : M.C.Frm) (d : M.C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)), M.C.IsJacobianData (k0 k k Ω) T Φ d η iJ →
  ∀ (ζ : ℕ → Ω) {n : Type} [Fintype n] (ι : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (Ψ : Matrix n n ℤ_[l]),
    ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι Ψ →
  ∀ (X : T.M) (D : B.HDiv k Fk), (iJ X : M.C.Dv) = M.md D →
    ((∃ w, ι w = ZarhinThetaJacobians.cl T X) ↔ ∃ j : ℕ, l ^ j • D ∈ B.Prin k Fk)


def B3' : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk), M.ok →
  ∀ (X : M.C.Dv) (m : ℕ), X ∈ B.DegreeZeroDivisors Ω M.C.F → m • X ∈ B.Prin Ω M.C.F → ¬ p ∣ m →
    ∃ D : B.HDiv k Fk, X - M.md D ∈ B.Prin Ω M.C.F

def TateMapOnPicard : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime] (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk), M.ok →
  ∀ (T : ThetaVarietyData k Ω) (Φ : M.C.Frm) (d : M.C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)), M.C.IsJacobianData (k0 k k Ω) T Φ d η iJ → T.IsThetaVariety p k M.C.g →
  ∀ (ζ : ℕ → Ω) {n : Type} [Fintype n] (ι : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (Ψ : Matrix n n ℤ_[l]),
    ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι Ψ → l ≠ p →
  ∃ κ : (n → ℚ_[l]) →+ B.Pic k Fk,
    κ.range = AddCommGroup.primaryComponent (B.Pic k Fk) l ∧
    (∀ v, κ v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) ∧
    (∀ v, ∃ (X : T.M) (D : B.HDiv k Fk), ZarhinThetaJacobians.cl T X = ι v ∧ (iJ X : M.C.Dv) = M.md D ∧
      κ v = QuotientAddGroup.mk D) ∧
    ∀ v (X : T.M) (D : B.HDiv k Fk), ZarhinThetaJacobians.cl T X = ι v → (iJ X : M.C.Dv) = M.md D →
      κ v = QuotientAddGroup.mk D

def MX : Prop :=
  ∀ (A A' : Type) [AddCommGroup A] [AddCommGroup A'] (l : ℕ) [Fact l.Prime] (n n' : Type)
    [Fintype n] [Fintype n'] (κ : (n → ℚ_[l]) →+ A) (κ' : (n' → ℚ_[l]) →+ A') (φ : κ.range →+ A'),
    (∀ v, κ v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) → (∀ v, κ' v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) → φ.range ≤ κ'.range →
    ∃! Mt : Matrix n' n ℤ_[l], ∀ v, φ ⟨κ v, v, rfl⟩ = κ' (Matrix.mulVec (Mt.map (fun x : ℤ_[l] => (x : ℚ_[l]))) v)

end PadicSections.G.Mv
