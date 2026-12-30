import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.TransportRankOne
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Sub {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (E : Matrix (Fin R) (Fin m) (PowerSeries CC))
    (La : Matrix (Fin m) (Fin R) (PowerSeries CC)) (g : PowerSeries CC)
    (Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)) : Prop :=
  g ≠ 0 ∧ Hol β g ∧ (∀ i j, Hol β (E i j)) ∧ (∀ i j, Hol β (La i j)) ∧ (∀ i j, Hol β (Γ i j)) ∧
  La * E = g • (1 : Matrix (Fin m) (Fin m) _) ∧
  ∀ j, g • ThetaConnection T (fun r => E r j) = (PowerSeries.X : PowerSeries CC) • fun r => (E * Γ) r j
def IsEigensectionInSubspace {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (E : Matrix (Fin R) (Fin m) (PowerSeries CC))
    (La : Matrix (Fin m) (Fin R) (PowerSeries CC)) (g : PowerSeries CC) (x : CC)
    (v : Fin R → PowerSeries CC) : Prop := IsEig β T x v ∧ g • v = E.mulVec (La.mulVec v)

def StableSubspaceFirstPart : Prop := ∀ (g0 h R m : ℕ) (G : GaussField₂ p g0) (β : (Fin h → ℤ_[p]) → G.CC) T xs ws E La g Γ,
    (∀ a, β a = ∑ i, G.zp (a i) * β (Pi.single i 1)) → EigBasis p (R := R) β T xs ws → 0 < m →
    Sub p (m := m) β T E La g Γ → ∃ x v, v ≠ 0 ∧ IsEigensectionInSubspace p β T E La g x v

def MinorLogDerivativePointIndependent : Prop := ∀ (g0 h R m : ℕ) (G : GaussField₂ p g0) (β : (Fin h → ℤ_[p]) → G.CC) T xs ws E La g Γ,
    (∀ a, β a = ∑ i, G.zp (a i) * β (Pi.single i 1)) → (∀ a, β a ∈ G.FF) → EigBasis p (R := R) β T xs ws →
    Sub p (m := m) β T E La g Γ → (∀ i j n, PowerSeries.coeff n (T i j) ∈ G.FF) →
    (∀ i j n, PowerSeries.coeff n (E i j) ∈ G.FF) → (∀ i j n, PowerSeries.coeff n (La i j) ∈ G.FF) →
    (∀ i j n, PowerSeries.coeff n (Γ i j) ∈ G.FF) → (∀ n, PowerSeries.coeff n g ∈ G.FF) →
    ∀ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (D : Fin g0 → G.CC → G.CC) (x : G.CC), isLogDerivations (G.ext hL) D → (∀ σ : isometricAutFixing L, Eqv β x (σ.1 x)) →
      (∃ v, v ≠ 0 ∧ IsEigensectionInSubspace p β T E La g x v) → ∃ μ : ℕ, 0 < μ ∧
      ∀ (k : Fin g0) (C : Matrix (Fin m) (Fin m) (PowerSeries G.CC)), (∀ i j, Hol β (C i j)) →
        (∃ g', Hol β g' ∧ CoefficientwiseDerivation₂ (D k) g = PowerSeries.X * g') →
        g • Γ.map (CoefficientwiseDerivation₂ (D k)) - CoefficientwiseDerivation₂ (D k) g • Γ + (PowerSeries.X : PowerSeries G.CC) • (C * Γ - Γ * C) -
          (g • ((PowerSeries.X : PowerSeries G.CC) • C).map (PowerSeries.derivative (R := G.CC)) -
            (PowerSeries.derivative (R := G.CC) g * PowerSeries.X) • C) = 0 →
        ∃ γ : G.CC, ∀ (ψ : AddChar (Fin h → ℤ_[p]) G.CC) (n : ℕ), Tors β ψ → (∀ a, ψ a ^ p ^ n = 1) →
          val β ψ g ≠ 0 → ∃ a : G.CC, a ≠ 0 ∧ a ^ p ^ n ∈ L ∧
            (∀ (σ : isometricAutFixing L) b, σ.1 x = x + β b → σ.1 a = ψ b ^ μ * a) ∧
            D k (a ^ p ^ n) = (p : G.CC) ^ n * γ * a ^ p ^ n

def StableSubspaceFirstPartReduction : Prop := FunAuxiliaryStatement p → StableSubspaceFirstPart p
def MinorLogDerivativeReduction : Prop := FunAuxiliaryStatement p → DerivationStep p → MinorLogDerivativePointIndependent p
def StableSubspaceFromParts : Prop := StableSubspaceFirstPart p → MinorLogDerivativePointIndependent p → S0_Of p

end
end AbsoluteGrothendieck.TransportRankOne
