import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WeightTwo.WeightPolynomials
import Gln.AnabelianGeometry.Foundations.NumberFields.OpenSubgroups.PointConditions
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.HermiteFrobeniusStatement

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField Matrix

def CommonIdempotentModTwo : Prop := ∀ h : ℕ, h ≠ 0 → ∀ (ι : Type) (t : ι → Matrix (Fin h) (Fin h) (ZMod 2)),
  (∀ i j, Commute (t i) (t j)) → (∀ i, t i *ᵥ (1 : Fin h → ZMod 2) = 0) →
  ∃ e ∈ Algebra.adjoin (ZMod 2) (Set.range t), e * e = e ∧ e ≠ 0 ∧ ∀ i, t i ^ h * e = 0

def UnitEigenvalueCountNearIdempotent : Prop := ∀ (n : ℕ) (B P : Matrix (Fin n) (Fin n) (PadicAlgCl 2)) (D : Fin n → PadicAlgCl 2)
  (e : Matrix (Fin n) (Fin n) ℤ), IsUnit P → B * P = P * Matrix.diagonal D →
  (∀ i j, ‖B i j - (e i j : PadicAlgCl 2)‖ < 1) →
  e.map (Int.castRingHom (ZMod 2)) * e.map (Int.castRingHom (ZMod 2)) =
    e.map (Int.castRingHom (ZMod 2)) →
  (Finset.univ.filter fun i => ‖D i‖ = 1).card = (e.map (Int.castRingHom (ZMod 2))).rank

def CommonIdempotentImplication : Prop := HermiteFrobeniusOpenSubgroup → Mx → CommonIdempotentModTwo → UnitEigenvalueCountNearIdempotent → N1b → N1

end RealQuadraticModularity
end G
end PadicSections
