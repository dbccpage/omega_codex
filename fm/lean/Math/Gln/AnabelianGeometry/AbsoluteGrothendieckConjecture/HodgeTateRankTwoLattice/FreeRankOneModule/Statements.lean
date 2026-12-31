import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs

noncomputable section

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

def taylorShift {h : ℕ} (z : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) : MvPowerSeries (Fin h) ℂ_[p] :=
  fun I => padicSeriesTaylorCoeff p z f I

def congruenceLevelSet {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (n : ℕ) :
    Set (padicInertiaSubgroup p) :=
  {σ | isOneModPow p n (inertiaCyclotomicCharVal p σ) ∧
    ∀ i j, (p : ℤ_[p]) ^ n ∣ latticeActionMatrixEntry p act σ i j - if i = j then 1 else 0}

def shiftedActionSeries {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (z : Fin h → ℂ_[p]) (i : Fin h) : MvPowerSeries (Fin h) ℂ_[p] :=
  taylorShift p z (latticeActionSubst p act σ (X i)) - C (z i)

def logCoordinate {h : ℕ} (z : Fin h → ℂ_[p]) (i : Fin h) : MvPowerSeries (Fin h) ℂ_[p] :=
  PowerSeries.subst (C (1 + z i)⁻¹ * X i : MvPowerSeries (Fin h) ℂ_[p]) (PowerSeries.log ℂ_[p])

def jetTruncation {h : ℕ} (k : ℕ) (F : MvPowerSeries (Fin h) ℂ_[p]) : (Fin h →₀ ℕ) → ℂ_[p] :=
  fun I => if multiIndexTotalDegree I ≤ k then coeff I F else 0

def substitutionFixesOneZero : Prop := ∀ (h : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) σ,
  latticeActionSubst p act σ 1 = 1 ∧ latticeActionSubst p act σ 0 = 0

def freeRankOneTaylorStatementA : Prop := ∀ (e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
  (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])),
  isHodgeTateLatticeAction p e act c0 up → ∀ n : ℕ, ∃ Hz : Subgroup (padicInertiaSubgroup p), IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧
    (Hz : Set (padicInertiaSubgroup p)) = congruenceLevelSet p act n

def taylorShiftMultiplicative : Prop := ∀ (h : ℕ) (z : Fin h → ℂ_[p]), (∀ i, ‖z i‖ < 1) → ∀ f g : padicIntMvPowerSeries p h,
  taylorShift p z (f * g) = taylorShift p z f * taylorShift p z g ∧
  taylorShift p z (f + g) = taylorShift p z f + taylorShift p z g ∧ taylorShift p z 1 = 1

def freeRankOneTaylorStatementB : Prop := ∀ (e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
  (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])),
  isHodgeTateLatticeAction p e act c0 up → ∀ (n : ℕ) (z : Fin (1 + e) → ℂ_[p]), (∀ i, (1 + z i) ^ (p ^ n) = 1) →
  ∀ σ ∈ congruenceLevelSet p act n, (∀ i, constantCoeff (shiftedActionSeries p act σ z i) = 0) ∧
    ∀ f, taylorShift p z (latticeActionSubst p act σ f) =
      MvPowerSeries.subst (shiftedActionSeries p act σ z) (taylorShift p z f)

def freeRankOneTaylorStatementC : Prop := ∀ (e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
  (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])),
  isHodgeTateLatticeAction p e act c0 up → ∀ (n : ℕ) (z : Fin (1 + e) → ℂ_[p]), (∀ i, (1 + z i) ^ (p ^ n) = 1) →
  ∀ σ ∈ congruenceLevelSet p act n, ∀ i, MvPowerSeries.subst (shiftedActionSeries p act σ z) (logCoordinate p z i) =
    ∑ j, C ((rankOneBaseCp p).ι (latticeActionMatrixEntry p act σ i j)) * logCoordinate p z j

def freeRankOneTaylorStatementD : Prop := ∀ (e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
  (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])),
  isHodgeTateLatticeAction p e act c0 up → ∃ γ : Matrix (Fin (1 + e)) (Fin (1 + e)) ℂ_[p], IsUnit γ ∧
    ∀ σ r j, ∑ i, (σ • γ r i) * (rankOneBaseCp p).ι (latticeActionMatrixEntry p act σ i j) =
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (if r = 0 then 1 else 0) * γ r j

def freeRankOneLinearChangeAtPoint : Prop := ∀ (h : ℕ) (z : Fin h → ℂ_[p]) (γ : Matrix (Fin h) (Fin h) ℂ_[p]),
  (∀ i, ‖z i‖ < 1) → IsUnit γ → ∀ (k : ℕ) (v : (Fin h →₀ ℕ) → ℂ_[p]),
  (∀ I, k < multiIndexTotalDegree I → v I = 0) →
  v ∈ Submodule.span ℂ_[p] (Set.range fun J : AbsoluteGrothendieck.MultivariableSenOperator.J.multiIndicesDegreeLe h k =>
      jetTruncation p k (∏ r, (∑ i, C (γ r i) * logCoordinate p z i) ^ (J.1 r))) ∧
  v ∈ Submodule.span ℂ_[p] (Set.range fun J : AbsoluteGrothendieck.MultivariableSenOperator.J.multiIndicesDegreeLe h k =>
      padicSeriesVecJet p k z (fun _ : Fin 1 => (monomial J.1 1 : padicIntMvPowerSeries p h)) 0)

def galoisActionOnTaylorCoeffs : Prop := ∀ (h n : ℕ) (z : Fin h → ℂ_[p]), (∀ i, (1 + z i) ^ (p ^ n) = 1) →
  ∀ σ : padicInertiaSubgroup p, isOneModPow p n (inertiaCyclotomicCharVal p σ) → ∀ (f : padicIntMvPowerSeries p h) I,
    σ • padicSeriesTaylorCoeff p z f I = padicSeriesTaylorCoeff p z f I

def galoisRingHom (σ : padicInertiaSubgroup p) : ℂ_[p] →+* ℂ_[p] := galoisExtendCompletion (σ : padicAbsGaloisGroup p)

def galoisFixesLogCoordinate : Prop := ∀ (h n : ℕ) (z : Fin h → ℂ_[p]), (∀ i, (1 + z i) ^ (p ^ n) = 1) →
  ∀ σ : padicInertiaSubgroup p, isOneModPow p n (inertiaCyclotomicCharVal p σ) → ∀ i,
    MvPowerSeries.map (galoisRingHom p σ) (logCoordinate p z i) = logCoordinate p z i

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
