import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part04.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Group01.Part01

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.R
open IntermediateField Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.FourPuncturedLine Filter Matrix TensorProduct
open scoped commutatorElement PadicComplex
def HasPeriodMatrixNonUnipotentCommutator {p : ℕ} [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))] {K : Subfield (PadicAlgCl p)} (r : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* S.M2 (PadicAlgCl p)) : Prop := ∃ (a : _) (σ τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (n : ℕ),
  (∀ y, ‖σ y‖ = ‖y‖ ∧ ‖τ y‖ = ‖y‖ ∧ (‖y‖ ≤ 1 → ‖(⁅σ, τ⁆ ^ n) y - y‖ < 1)) ∧ (a (⁅σ, τ⁆ ^ n)).trace ≠ 2 ∧ N.Pq r a
def LocalGlobalComparisonThree : Prop := ∀ (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))] (K : Subfield (PadicAlgCl p)) [NumberField K] [NumberField.IsTotallyReal K] r r', p ≠ 2 → Odd (Module.finrank ℚ K) → 1 < Module.finrank ℚ K →
  (∀ g : PadicAlgCl p ≃+* PadicAlgCl p, ∀ y ∈ K, ‖g y‖ = ‖y‖) → Rq (K := K) r → Rq (K := K) r' → (∀ σ, (∀ y, ‖σ y‖ = ‖y‖) → r' σ = r σ) → HasPeriodMatrixNonUnipotentCommutator r → Ht r →
  ∃ c : Finset (PadicAlgCl p), ∀ σ, (∀ y ∈ c, σ y = y) → r' σ = r σ
def MovesThreeCuspsOverOne {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (X : MovingFourthPointWithInvolution χ) (k : X.E) : Prop := χ (X.M.π k) = 1 ∧
  ∃ q, k * X.M.j (X.Φ.y (ofAdd 1)) * k⁻¹ = X.M.j (q * X.Φ.y (ofAdd 1) * q⁻¹) ∧ IsUnit (X.Φ.ex q).toAdd
def FirstLocalStatement : Prop := A3 fun _ _ _ _ _ _ X => ∀ k g h, MovesThreeCuspsOverOne X k → (∃ q, k * X.M.j (X.Φ.x (ofAdd 1)) * k⁻¹ = X.M.j (q * X.Φ.x (ofAdd 1) * q⁻¹)) → Z.AreIndependentCuspMovers X g h → ∀ᶠ m in atTop, ∀ θ ω r, IsRigidPlaneOfLevel X m θ ω r → Nl r {k, g, h}
variable (p : ℕ) [Fact p.Prime]
def KX : Prop := ForAllFunctionFieldGaloisMaps p fun _ _ _ t X j => ∀ V e (x : ℚ_[p]), IsPadicPlaceAtPoint t V e x → ‖x + 1‖ = 3⁻¹ → ∃ k ∈ LocalGaloisElements t V e, MovesThreeCuspsOverOne X (j k)
def SecondLocalStatement : Prop := ForAllFunctionFieldGaloisMaps p fun _ _ _ t X j => ∀ V e (x : ℚ_[p]) S S', IsPadicPlaceAtPoint t V e x → ‖x + 1‖ = 3⁻¹ → IsSectionPreimage p t S → IsSectionPreimage p t S' → LocalGaloisElements t V e ⊆ S → LocalGaloisElements t V e ⊆ S' → ∀ᶠ m in atTop, ∀ θ ω r, IsRigidPlaneOfLevel X m θ ω r → IsNearSubgroup X j S S' fun n => ∃ c, r n = scalar _ c
variable [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))]
def LocalClausesOnDiscOfNegOne : Prop := ForAllFunctionFieldGaloisMaps p fun _ _ _ t X j => ∀ V e (x : ℚ_[p]), IsPadicPlaceAtPoint t V e x → ‖x + 1‖ = 3⁻¹ → ∀ᶠ m in atTop, ∀ θ ω r (ρ : (PadicAlgCl p ≃ₐ[Subfield.closure {θ + θ⁻¹}] PadicAlgCl p) →* _), IsRigidPlaneOfLevel X m θ ω r →
  (∀ γ ∈ LocalGaloisElements t V e, ∀ σ : PadicAlgCl p ≃ₐ[Subfield.closure {θ + θ⁻¹}] PadicAlgCl p, SmC V e γ σ → ρ σ = r (j γ)) → HasPeriodMatrixNonUnipotentCommutator ρ ∧ Ht ρ
def OfW : Prop := (IrreducibleOnFiniteIndex → FirstLocalStatement) ∧ (LocalGlobalComparisonThree → IrreducibleOnFiniteIndex → CornerStatement → FirstLocalStatement → FinitelyRamified₃ p → LocalElementsExist p → KX p → LocalClausesOnDiscOfNegOne p → SecondLocalStatement p) ∧ (p = 3 → FourthReductionStatement → SlopeExistence → E3 p → SU p → SecondLocalStatement p → U1 p ∧ SectionUniqueAtRationalPoint p)
end ProPGrothendieck.GrothendieckReductions.R
