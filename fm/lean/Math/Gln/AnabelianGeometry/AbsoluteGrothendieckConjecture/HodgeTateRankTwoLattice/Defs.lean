import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt

def ExistsRankTwoHodgeTateLattice : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 5 ≤ p),
    ∃ (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + 1) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + 1)))
      (c0 : padicRationalSpace p (1 + 1) →+ ℂ_[p]) (up : Fin 1 → (padicRationalSpace p (1 + 1) →+ ℂ_[p])),
      isHodgeTateLatticeAction p 1 act c0 up ∧ AvoidsExpRadiusMulPrimePowers p 1 c0

def TrivialCocycleGaloisData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])),
    isHodgeTateLatticeAction p e act c0 up → hasGaloisHodgeTateJetsCocycle p (1 + e) 1 act ⊤ (fun _ => 1)

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Stmt
