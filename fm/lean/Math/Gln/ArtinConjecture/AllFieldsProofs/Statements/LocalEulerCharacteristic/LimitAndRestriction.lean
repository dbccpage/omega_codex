import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.FiniteExtensionCoefficients
set_option autoImplicit false

open ArtinSoluble.P PadicHodge

namespace ArtinGalois.TateEulerLimit
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def cyclotomicCharPadic₂ (g : Γ p) : ℚ_[p] := (((cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])

def integralMatrixRep {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) (g : Γ p) : Module.End ℚ_[p] (Fin m → ℚ_[p]) :=
  Matrix.toLin' ((R g).map (algebraMap ℤ_[p] ℚ_[p]))

def EulerQ (H : Subgroup (Γ p)) (m : ℕ) (ρ : Γ p → Module.End ℚ_[p] (Fin m → ℚ_[p])) : Prop :=
  FiniteDimensional ℚ_[p] (H1F H ρ) ∧ Module.finrank ℚ_[p] (H1F H ρ) = H.index * m +
    Module.finrank ℚ_[p] (galoisInvariantsSpan H ρ) + Module.finrank ℚ_[p] (galoisInvariantsSpan H (twistedDualRepOverField (cyclotomicCharPadic₂ p) ρ))

def IntegralRepEulerFormula : Prop :=
  ArtinGalois.TateEulerCharacteristic.FinEuler p → ∀ (H : Subgroup (Γ p)) (m : ℕ) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]),
    IsOpen (H : Set (Γ p)) → R 1 = 1 → (∀ a ∈ H, ∀ b ∈ H, R (a * b) = R a * R b) → ContinuousOn R H →
    EulerQ p H m (integralMatrixRep p R)

def EulerFormulaRestrictScalars : Prop :=
  (∀ (H : Subgroup (Γ p)) (m : ℕ) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]),
    IsOpen (H : Set (Γ p)) → R 1 = 1 → (∀ a ∈ H, ∀ b ∈ H, R (a * b) = R a * R b) → ContinuousOn R H →
    EulerQ p H m (integralMatrixRep p R)) →
  ∀ (E : IntermediateField ℚ_[p] (Qp p)) (H : Subgroup (Γ p)) (V : Type) [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] (ρ : Γ p → Module.End E V) (m : ℕ) (w : Fin m → V),
    FiniteDimensional ℚ_[p] E → IsOpen (H : Set (Γ p)) → IsRepF H ρ → IntBasis H w ρ → EulerE E H V ρ

theorem limLatE_of (hZ : IntegralRepEulerFormula p) (hR : EulerFormulaRestrictScalars p) : LimLatE p := fun hF => hR (hZ hF)

end
end ArtinGalois.TateEulerLimit

namespace ArtinGalois.TateEulerLimit
def IntegralLimitEulerAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], IntegralRepEulerFormula q
def RestrictScalarsEulerAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], EulerFormulaRestrictScalars q
def LimitEulerOfIntegralLimit : Prop := IntegralLimitEulerAllPrimes → RestrictScalarsEulerAllPrimes → ArtinGalois.TateEulerCharacteristic.LimEulerC
end ArtinGalois.TateEulerLimit
