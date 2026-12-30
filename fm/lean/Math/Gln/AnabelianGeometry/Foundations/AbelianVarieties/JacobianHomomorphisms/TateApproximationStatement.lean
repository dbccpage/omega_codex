import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.TateBasisMatrixApproximation

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def TateMatrixApproximable : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ C C' : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T Φ d η i →
  T.IsThetaVariety p k C.g →
  ∀ (T' : ThetaVarietyData k Ω) (Φ' : C'.Frm) (d' : C'.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ)
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)), C'.IsJacobianData (k0 k k Ω) T' Φ' d' η' i' →
  T'.IsThetaVariety p k C'.g →
  ∀ (F F' : Type) [Field F] [Field F'] [Algebra k F] [Algebra k F'], B.IsFunField k F → B.IsFunField k F' →
  ∀ (g g' : ℕ) (j : F →+* C.F) (e : B.HPlace k F → C.CurvePlace₂) (j' : F' →+* C'.F) (e' : B.HPlace k F' → C'.CurvePlace₂),
    ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) g j e → ZarhinThetaJacobians.CarriesFunctionFieldToCurve C' (k0 k k Ω) g' j' e' →
  ∀ (F₀ : Subfield F) (F₀' : Subfield F'), ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ φ : AddCommGroup.primaryComponent (B.Pic k F) l →+ B.Pic k F',
    (∀ (d : k ≃ₐ[K] k) (s : B.ConstantPreservingAut₃ k F) (s' : B.ConstantPreservingAut₃ k F'), ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀ d s → ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀' d s' →
      ∀ x y : AddCommGroup.primaryComponent (B.Pic k F) l, y.1 = B.Pic.push s x.1 →
        φ y = B.Pic.push s' (φ x)) →
  ∃ (m : ℕ) (ι' : (Fin m → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T') (Φm : Matrix (Fin m) n ℚ_[l]),
    (∀ (z : ℤ) (v : n → ℚ_[l]) (x : AddCommGroup.primaryComponent (B.Pic k F) l) (D : B.HDiv k F)
      (D' : B.HDiv k F') (X : T.M) (X' : T'.M),
      x.1 = QuotientAddGroup.mk D → (i X : C.Dv) = Finsupp.mapDomain e D → ZarhinThetaJacobians.cl T X = ι₀ v →
      z • φ x = QuotientAddGroup.mk D' → (i' X' : C'.Dv) = Finsupp.mapDomain e' D' →
      ZarhinThetaJacobians.cl T' X' = z • ι' (Matrix.mulVec Φm v)) ∧
    ∀ N : ℕ, ∃ w ∈ ZarhinThetaJacobians.Hom k T T', ∃ a : Matrix (Fin m) n ℚ_[l], ZarhinThetaJacobians.Mx ι₀ ι' w a ∧
      ∀ i j, ‖a i j - Φm i j‖ ≤ ((l : ℝ) ^ N)⁻¹

end PadicSections.G.TateBasisMatrixApproximation
