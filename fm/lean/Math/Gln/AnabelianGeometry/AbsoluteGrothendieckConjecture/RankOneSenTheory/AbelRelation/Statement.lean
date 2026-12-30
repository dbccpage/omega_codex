import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def evalCpSeries {h : ℕ} (z : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : ℂ_[p] :=
  ∑' J : Fin h →₀ ℕ, coeff J f * ∏ i, z i ^ (J i)

def isTorsionPointOfLevel {h : ℕ} (n : ℕ) (z : Fin h → ℂ_[p]) : Prop := ∀ i, (1 + z i) ^ (p ^ n) = 1

def isRankOneCocycle {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → padicIntMvPowerSeries p h) : Prop :=
  IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ U 1 = 1 ∧
  (∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * latticeActionSubst p act σ (U τ)) ∧
  ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 → U σ - 1 ∈ padicSeriesMaximalIdeal p h ^ k

def rankOneCocycleMatrix {h : ℕ} (U : padicInertiaSubgroup p → padicIntMvPowerSeries p h) : padicInertiaSubgroup p → Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h) :=
  fun σ => Matrix.of fun _ _ => U σ

def seriesFrobenius {h : ℕ} (f : padicIntMvPowerSeries p h) : padicIntMvPowerSeries p h :=
  MvPowerSeries.subst (fun i : Fin h => onePlusXPadicPow p i (p : ℤ_[p]) - 1) f

def isFrobeniusLog {h : ℕ} (c ν : padicIntMvPowerSeries p h) : Prop :=
  ∃ y : padicIntMvPowerSeries p h, c ^ p = seriesFrobenius p c * (1 + C (p : ℤ_[p]) * y) ∧
    ∀ I, ((coeff I ν : ℤ_[p]) : ℚ_[p]) =
      ∑' k : ℕ, ((-1 : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ k / ((k : ℚ_[p]) + 1)) *
        ((coeff I (y ^ (k + 1)) : ℤ_[p]) : ℚ_[p])

def homEqZeroOfCoboundary : Prop :=
  ∀ (H : Subgroup (padicInertiaSubgroup p)) (g : padicInertiaSubgroup p → ℤ_[p]) (v : ℂ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) → ContinuousOn g H →
    (∀ σ ∈ H, ∀ τ ∈ H, g (σ * τ) = g σ + g τ) →
    (∀ τ ∈ H, τ • v - v = (rankOneBaseCp p).ι (g τ)) → ∀ τ ∈ H, g τ = 0

def cyclotomicSubfield (ζ : ℂ_[p]) : Subfield ℂ_[p] :=
  Subfield.closure (Set.range (algebraMap ℚ_[p] ℂ_[p]) ∪ {ζ})

def senFinitenessRankOne : Prop :=
  ∀ (n : ℕ) (ζ : ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (f : padicInertiaSubgroup p → cyclotomicSubfield p ζ),
    IsPrimitiveRoot ζ (p ^ n) → IsOpen (H : Set (padicInertiaSubgroup p)) → (∀ τ ∈ H, τ • ζ = ζ) →
    ContinuousOn (fun τ => (f τ : ℂ_[p])) H →
    (∀ σ ∈ H, ∀ τ ∈ H, f (σ * τ) = f σ + f τ) →
    (∀ ι : cyclotomicSubfield p ζ →+* ℂ_[p], (∀ q : ℚ_[p], ι ⟨algebraMap ℚ_[p] ℂ_[p] q,
        Subfield.subset_closure (Or.inl ⟨q, rfl⟩)⟩ = algebraMap ℚ_[p] ℂ_[p] q) →
      ∃ v : ℂ_[p], ∀ τ ∈ H, ι (f τ) = τ • v - v) →
    ∀ τ ∈ H, f τ = 0

def abelRelationHypotheses (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (H0 H1 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e))
    (T0 : padicComplexPowerSeries p (d + 1 + e)) (n1 : ℕ) (c' : ℝ) (w0 : ℤ) : Prop :=
  isHodgeTateDatum p d e act c up ∧ isRankOneCocycle p act H0 U ∧
  isSenOperatorPowerSeries p d e act c up H0 H1 (rankOneCocycleMatrix p U) (Matrix.of fun _ _ => T0) n1 c' ∧
  ∀ (n : ℕ) (z : Fin (d + 1 + e) → ℂ_[p]), isTorsionPointOfLevel p n z → evalCpSeries p z T0 = (w0 : ℂ_[p])

def SenTorsionValueEqCyclotomicPow : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (H0 H1 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e))
    (T0 : padicComplexPowerSeries p (d + 1 + e)) (n1 : ℕ) (c' : ℝ) (w0 : ℤ),
    p ≠ 2 → abelRelationHypotheses p d e act c up H0 H1 U T0 n1 c' w0 →
    ∀ (n : ℕ) (z : Fin (d + 1 + e) → ℂ_[p]), isTorsionPointOfLevel p n z →
      ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H0 ∧
        ∀ σ ∈ H', padicSeriesTaylorCoeff p z (U σ) 0 = ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) ^ w0

def ShapiroTorsionConstantCocycleForm : Prop :=
  ∀ (h : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (H0 : Subgroup (padicInertiaSubgroup p)) (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h),
    p ≠ 2 → IsOpen (H0 : Set (padicInertiaSubgroup p)) →
    (∀ σ : padicInertiaSubgroup p, ∀ i, ∀ a : padicRationalSpace p h, (∀ j, ‖a j‖ ≤ 1) → ‖act σ a i‖ ≤ 1) →
    (∀ a, Continuous fun σ : padicInertiaSubgroup p => act σ a) →
    (∀ σ ∈ H0, ∀ τ ∈ H0, ν (σ * τ) = ν σ + latticeActionSubst p act σ (ν τ)) →
    (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 → ν σ ∈ padicSeriesMaximalIdeal p h ^ k) →
    (∀ n : ℕ, ∃ Gn : Subgroup (padicInertiaSubgroup p), IsOpen (Gn : Set (padicInertiaSubgroup p)) ∧ Gn ≤ H0 ∧
      ∀ σ ∈ Gn, ∀ z, isTorsionPointOfLevel p n z → padicSeriesTaylorCoeff p z (ν σ) 0 = padicSeriesTaylorCoeff p 0 (ν σ) 0) →
    ∃ (b : padicIntMvPowerSeries p h) (la : padicInertiaSubgroup p → ℤ_[p]), ContinuousOn la H0 ∧
      (∀ σ ∈ H0, ∀ τ ∈ H0, la (σ * τ) = la σ + la τ) ∧
      ∀ σ ∈ H0, ν σ = latticeActionSubst p act σ b - b + C (la σ)

def abelRelationForm (d e : ℕ) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (T0 : padicComplexPowerSeries p (d + 1 + e)) (w0 : ℤ) : Prop :=
  ∀ th uu, isLogHodgeTateDecomposition p d e c up th uu →
    ∃ (u : padicComplexPowerSeries p (d + 1 + e)) (a : Fin (d + 1) → ℂ_[p]) (b : Fin e → ℂ_[p]),
      (∀ I, ‖coeff I u‖ ≤ 1) ∧ ‖constantCoeff u‖ = 1 ∧
      T0 * u = C (w0 : ℂ_[p]) * u + senDerivation₂ p d e c th u + (∑ j, C (a j) * th j) * u +
        (∑ l, C (b l) * uu l) * u

def senFormOfFrobeniusLog : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (H0 H1 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e))
    (T0 : padicComplexPowerSeries p (d + 1 + e)) (n1 : ℕ) (c' : ℝ) (w0 : ℤ)
    (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e)) (b : padicIntMvPowerSeries p (d + 1 + e)) (la : padicInertiaSubgroup p → ℤ_[p]),
    p ≠ 2 → abelRelationHypotheses p d e act c up H0 H1 U T0 n1 c' w0 →
    (∀ σ ∈ H0, isFrobeniusLog p (U σ) (ν σ)) →
    ContinuousOn la H0 → (∀ σ ∈ H0, ∀ τ ∈ H0, la (σ * τ) = la σ + la τ) →
    (∀ σ ∈ H0, ν σ = latticeActionSubst p act σ b - b + C (la σ)) →
    abelRelationForm p d e c up T0 w0

def abelRelationRankOne : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (H0 H1 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e))
    (T0 : padicComplexPowerSeries p (d + 1 + e)) (n1 : ℕ) (c' : ℝ) (w0 : ℤ),
    p ≠ 2 → abelRelationHypotheses p d e act c up H0 H1 U T0 n1 c' w0 → abelRelationForm p d e c up T0 w0

def frobeniusLogTorsionConstant : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (H0 H1 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e))
    (T0 : padicComplexPowerSeries p (d + 1 + e)) (n1 : ℕ) (c' : ℝ) (w0 : ℤ),
    p ≠ 2 → abelRelationHypotheses p d e act c up H0 H1 U T0 n1 c' w0 →
    ∃ ν : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e), (∀ σ ∈ H0, isFrobeniusLog p (U σ) (ν σ)) ∧
      (∀ σ ∈ H0, ∀ τ ∈ H0, ν (σ * τ) = ν σ + latticeActionSubst p act σ (ν τ)) ∧
      (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 → ν σ ∈ padicSeriesMaximalIdeal p (d + 1 + e) ^ k) ∧
      ∀ n : ℕ, ∃ Gn : Subgroup (padicInertiaSubgroup p), IsOpen (Gn : Set (padicInertiaSubgroup p)) ∧ Gn ≤ H0 ∧
        ∀ σ ∈ Gn, ∀ z, isTorsionPointOfLevel p n z → padicSeriesTaylorCoeff p z (ν σ) 0 = padicSeriesTaylorCoeff p 0 (ν σ) 0

def cyclotomicPowCocycle (h : ℕ) (w0 : ℤ) : padicInertiaSubgroup p → padicIntMvPowerSeries p h :=
  fun σ => C (((inertiaCyclotomicChar p σ ^ w0 : ℤ_[p]ˣ) : ℤ_[p]))

def unitCoboundaryCocycle {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (u : (padicIntMvPowerSeries p h)ˣ) : padicInertiaSubgroup p → padicIntMvPowerSeries p h :=
  fun σ => latticeActionSubst p act σ (u : padicIntMvPowerSeries p h) * ((u⁻¹ : (padicIntMvPowerSeries p h)ˣ) : padicIntMvPowerSeries p h)

def binomialCocycle {h : ℕ} (y : padicInertiaSubgroup p → Fin h → ℤ_[p]) : padicInertiaSubgroup p → padicIntMvPowerSeries p h :=
  fun σ => ∏ i, onePlusXPadicPow p i (y σ i)

def abelHypothesesExamples : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (w0 : ℤ),
    (∃ (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : padicComplexPowerSeries p (1 + 1 + 0)) (n1 : ℕ) (c' : ℝ),
      abelRelationHypotheses p 1 0 (cyclotomicTwistAction₂ p) (coordinateCharacterToPadicComplex p) (fun l => l.elim0) ⊤ H1 (cyclotomicPowCocycle p _ w0) T0 n1 c'
        w0) ∧
    (∀ u : (padicIntMvPowerSeries p (1 + 1 + 0))ˣ, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : padicComplexPowerSeries p (1 + 1 + 0))
      (n1 : ℕ) (c' : ℝ),
      abelRelationHypotheses p 1 0 (cyclotomicTwistAction₂ p) (coordinateCharacterToPadicComplex p) (fun l => l.elim0) ⊤ H1
        (unitCoboundaryCocycle p (cyclotomicTwistAction₂ p) u) T0 n1 c' 0) ∧
    (∀ y : padicInertiaSubgroup p → Fin (1 + 1 + 0) → ℤ_[p], Continuous y →
      (∀ σ τ i, ((y (σ * τ) i : ℤ_[p]) : ℚ_[p]) =
        (y σ i : ℚ_[p]) + cyclotomicTwistAction₂ p σ (fun j => (y τ j : ℚ_[p])) i) →
      ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : padicComplexPowerSeries p (1 + 1 + 0)) (n1 : ℕ) (c' : ℝ),
        abelRelationHypotheses p 1 0 (cyclotomicTwistAction₂ p) (coordinateCharacterToPadicComplex p) (fun l => l.elim0) ⊤ H1 (binomialCocycle p y) T0 n1 c' 0)

def kummerLatticeExample : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (π ζ : ℕ → ℂ_[p]) (κ : padicInertiaSubgroup p → ℤ_[p])
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (0 + 1 + 1) ≃ₗ[ℚ_[p]] padicRationalSpace p (0 + 1 + 1))),
    IsKummerCocycleOfPrime p π ζ κ →
    (∀ σ a, act σ a = fun i => if i = 0 then (inertiaCyclotomicCharVal p σ : ℚ_[p]) * a 0 + (κ σ : ℚ_[p]) * a 1
      else a 1) →
    ∃ (c : Fin (0 + 1) → (padicRationalSpace p (0 + 1 + 1) →+ ℂ_[p])) (up : Fin 1 → (padicRationalSpace p (0 + 1 + 1) →+ ℂ_[p]))
      (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : padicComplexPowerSeries p (0 + 1 + 1)) (n1 : ℕ) (c' : ℝ),
      abelRelationHypotheses p 0 1 act c up ⊤ H1 (fun _ => 1) T0 n1 c' 0

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
