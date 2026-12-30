import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenFiniteness

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def twistedVectorAtTorsionPoint : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (H0 H1 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e))
    (T0 : padicComplexPowerSeries p (d + 1 + e)) (n1 : ℕ) (c' : ℝ) (w0 : ℤ),
    p ≠ 2 → abelRelationHypotheses p d e act c up H0 H1 U T0 n1 c' w0 →
    ∀ (n : ℕ) (z : Fin (d + 1 + e) → ℂ_[p]), isTorsionPointOfLevel p n z →
      ∃ Hb : Subgroup (padicInertiaSubgroup p), IsOpen (Hb : Set (padicInertiaSubgroup p)) ∧ Hb ≤ H0 ∧
        ∃ b : ℂ_[p], b ≠ 0 ∧
          (∀ σ ∈ Hb, inertiaCyclotomicCharVal p σ = 1 → padicSeriesTaylorCoeff p z (U σ) 0 * σ • b = b) ∧
          Tendsto (fun σ => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
              (padicSeriesTaylorCoeff p z (U σ) 0 * σ • b - b) - (w0 : ℂ_[p]) * b‖)
            (𝓝[{σ | σ ∈ Hb ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0)

def torsionValueCharacterConjugates : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (H0 H1 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → padicIntMvPowerSeries p (d + 1 + e))
    (T0 : padicComplexPowerSeries p (d + 1 + e)) (n1 : ℕ) (c' : ℝ) (w0 : ℤ),
    p ≠ 2 → abelRelationHypotheses p d e act c up H0 H1 U T0 n1 c' w0 →
    ∀ (n : ℕ) (z : Fin (d + 1 + e) → ℂ_[p]), isTorsionPointOfLevel p n z →
      ∃ (ζ : ℂ_[p]) (Gz : Subgroup (padicInertiaSubgroup p)) (val : padicInertiaSubgroup p → cyclotomicSubfield p ζ),
        IsPrimitiveRoot ζ (p ^ n) ∧ IsOpen (Gz : Set (padicInertiaSubgroup p)) ∧ Gz ≤ H0 ∧
        (∀ σ ∈ Gz, σ • ζ = ζ) ∧ (∀ σ ∈ Gz, (val σ : ℂ_[p]) = padicSeriesTaylorCoeff p z (U σ) 0) ∧
        (∀ σ ∈ Gz, ∀ τ ∈ Gz, val (σ * τ) = val σ * val τ) ∧
        ContinuousOn (fun σ => (val σ : ℂ_[p])) Gz ∧
        ∀ ιE : cyclotomicSubfield p ζ →+* ℂ_[p], (∀ q : ℚ_[p], ιE ⟨algebraMap ℚ_[p] ℂ_[p] q,
            Subfield.subset_closure (Or.inl ⟨q, rfl⟩)⟩ = algebraMap ℚ_[p] ℂ_[p] q) →
          ∃ z' : Fin (d + 1 + e) → ℂ_[p], isTorsionPointOfLevel p n z' ∧
            ∀ σ ∈ Gz, ιE (val σ) = padicSeriesTaylorCoeff p z' (U σ) 0

def senRankOneWeightZero : Prop :=
  p ≠ 2 → ∀ (n : ℕ) (ζ : ℂ_[p]) (H' : Subgroup (padicInertiaSubgroup p)) (cc : padicInertiaSubgroup p → cyclotomicSubfield p ζ),
    IsPrimitiveRoot ζ (p ^ n) → IsOpen (H' : Set (padicInertiaSubgroup p)) → (∀ τ ∈ H', τ • ζ = ζ) →
    ContinuousOn (fun τ => (cc τ : ℂ_[p])) H' →
    (∀ σ ∈ H', ∀ τ ∈ H', cc (σ * τ) = cc σ * cc τ) →
    (∀ ιE : cyclotomicSubfield p ζ →+* ℂ_[p], (∀ q : ℚ_[p], ιE ⟨algebraMap ℚ_[p] ℂ_[p] q,
        Subfield.subset_closure (Or.inl ⟨q, rfl⟩)⟩ = algebraMap ℚ_[p] ℂ_[p] q) →
      ∃ Hb : Subgroup (padicInertiaSubgroup p), IsOpen (Hb : Set (padicInertiaSubgroup p)) ∧ Hb ≤ H' ∧
        ∃ b : ℂ_[p], b ≠ 0 ∧ (∀ σ ∈ Hb, inertiaCyclotomicCharVal p σ = 1 → ιE (cc σ) * σ • b = b) ∧
          Tendsto (fun σ => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (ιE (cc σ) * σ • b - b)‖)
            (𝓝[{σ | σ ∈ Hb ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0)) →
    ∃ H'' : Subgroup (padicInertiaSubgroup p), IsOpen (H'' : Set (padicInertiaSubgroup p)) ∧ H'' ≤ H' ∧
      ∀ σ ∈ H'', cc σ = 1

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
