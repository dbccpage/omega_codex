import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries

noncomputable section

def senModuleClassClause (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin 1) (Fin 1) (padicIntSeries p)) (lam : ℂ_[p]) : Prop :=
  ∀ D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3), IsSenDataOfCocycle p hp3 H0 U D →
  ∀ (C C' : Matrix (Fin D.R) (Fin D.R) (rankOneBaseCp p).PS)
    (N : leafBundle (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3)), leafBundleRealizesSenData D C C' N →
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∃ w ∈ idempotentBundleSections (N.B.e r) r, w ≠ 0 ∧
      N.B.na w = (MvPowerSeries.C lam : (rankOneBaseCp p).PS) • w) ∧
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ y ∈ leafClassLattice (rankOneBaseCp p), ∀ w ∈ idempotentBundleSections (N.B.e r) r,
      N.B.na w = (MvPowerSeries.C y : (rankOneBaseCp p).PS) • w → w = 0)

def binomialCocycleExample (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (H0 : Subgroup (padicInertiaSubgroup p)) : Prop :=
  ∃ (e : padicInertiaSubgroup p → ℤ_[p]) (U : padicInertiaSubgroup p → Matrix (Fin 1) (Fin 1) (padicIntSeries p)) (lam : ℂ_[p]),
    (∀ σ, U σ = fun _ _ => padicBinomialSeries₂ (RingHom.id ℤ_[p]) (e σ)) ∧
    (∀ σ ∈ H0, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • lam - lam = (rankOneBaseCp p).ι (e σ)) ∧
    (∀ q : ℚ_[p], lam ≠ algebraMap ℚ_[p] ℂ_[p] q) ∧
    isSenGaloisData p 1 H0 U ∧
    (∃ σ ∈ H0, MvPowerSeries.coeff (Finsupp.single 0 1) (U σ 0 0) ≠ 0) ∧
    (∃ σ ∈ H0, inertiaCyclotomicCharVal p σ = 1 ∧ U σ ≠ 1) ∧
    senModuleClassClause p hp3 H0 U lam

def binomialCocycleExampleExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p), ∃ H0 : Subgroup (padicInertiaSubgroup p),
    IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ binomialCocycleExample p hp3 H0

def binomialCocycleExampleTop : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p), binomialCocycleExample p hp3 ⊤

end

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx
