import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {R : Type} [CommRing R] {h : ℕ} (ξ : Fin h ⊕ Fin h → R)
def SymplecticOrthogonal : Submodule R (Fin h ⊕ Fin h → R) := Submodule.span R {w | mu ξ w = 0}
abbrev OrthogonalModSpan : Type := SymplecticOrthogonal ξ ⧸ (Submodule.span R {ξ}).submoduleOf (SymplecticOrthogonal ξ)
end
def KoszulMiddleHomologyFree : Prop := ∀ (R : Type) [CommRing R] (h : ℕ) (ξ : Fin h ⊕ Fin h → R), (∃ i, IsUnit (ξ i)) → Nonempty (Module.Basis (Fin (2 * h - 2)) R (OrthogonalModSpan ξ)) ∧ ∀ (J : Matrix _ _ R) (m : R), J *ᵥ ξ = ξ →
  (∀ w, mu ξ (J *ᵥ w) = m * mu ξ w) → ∃ A : Module.End R (OrthogonalModSpan ξ), (∀ w : SymplecticOrthogonal ξ, ∃ w' : SymplecticOrthogonal ξ, w'.1 = J *ᵥ w.1 ∧ A (Submodule.Quotient.mk w) = Submodule.Quotient.mk w') ∧ LinearMap.trace _ _ A = J.trace - 1 - m ∧ m * LinearMap.det A = J.det
def SurfaceFoxMatrixProducts : Prop := ForallSurfaceLayer fun p _ Q _ _ G O h x χ => 2 ≤ h ∧ (∀ y : O, (χ y = 1 ↔ y ∈ closure (commutator O : Set O)) ∧ (χ y = 1 ↔ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l y = 1) ∧ (χ y = 1 ↔ ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l y = 0)) ∧
  ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ k' ∈ HomologyTrivialStabilizer₂ p G O, k ∘ k' ∈ HomologyTrivialStabilizer₂ p G O ∧ ∀ J t δ J' t' δ' J'' t'' δ'', IsSurfaceCohomologyMatrix x χ k J t δ → IsSurfaceCohomologyMatrix x χ k' J' t' δ' → IsSurfaceCohomologyMatrix x χ (k ∘ k') J'' t'' δ'' → J *ᵥ X = X ∧
    ∀ (R : Type) [CommRing R] (ev : SurfacePowerSeriesRing p h →+* R) w, mu (ev ∘ X) w = 0 → J''.map ev *ᵥ w = J'.map ev *ᵥ (J.map ev *ᵥ w)
def OfK : Prop := FX → SurfaceFoxMatrixProducts
end ProPGrothendieck.IR
