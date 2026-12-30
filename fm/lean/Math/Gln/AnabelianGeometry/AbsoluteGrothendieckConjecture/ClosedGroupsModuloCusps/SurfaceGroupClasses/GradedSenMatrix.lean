import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (Hol Tors val EigBasis shift chi)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂)
noncomputable section

section Line
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ} {p : ℕ} [Fact p.Prime]

def Sat (C : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)) : Set (Fin R → PowerSeries CC) :=
  {w | ∃ c : PowerSeries CC, c ≠ 0 ∧ c • w ∈ C}

def Grd (F : Subfield CC) (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (d : Fin R → PowerSeries CC) (C : Submodule (PowerSeries CC) (Fin R → PowerSeries CC))
    (T' : Matrix (Fin R) (Fin R) (PowerSeries CC)) : Prop :=
  (∀ (i j : Fin R) (n : ℕ), PowerSeries.coeff n (T' i j) ∈ F) ∧
  (∀ v ∈ Sat C, T' *ᵥ v = T *ᵥ v) ∧
  (∀ v : Fin R → PowerSeries CC, d ⬝ᵥ v = 0 → T' *ᵥ v - T *ᵥ v ∈ C) ∧
  (∀ v : Fin R → PowerSeries CC, d ⬝ᵥ (T' *ᵥ v) = d ⬝ᵥ (T *ᵥ v)) ∧
  (∀ ψ : AddChar (Fin h → ℤ_[p]) CC, Tors β ψ →
    T'.map (val β ψ) = (3 : CC) • T.map (val β ψ) ^ 2 - (2 : CC) • T.map (val β ψ) ^ 3) ∧
  ∃ (x : Fin R → CC) (w : Fin R → Fin R → PowerSeries CC) (i0 : Fin R), EigBasis p β T' x w ∧ x i0 = 0 ∧
    d ⬝ᵥ w i0 = PowerSeries.X ∧ ∀ i : Fin R, i ≠ i0 → d ⬝ᵥ w i = 0

def ChosenGradedSenMatrix (F : Subfield CC) (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (d : Fin R → PowerSeries CC) (C : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)) :
    Matrix (Fin R) (Fin R) (PowerSeries CC) := Classical.epsilon (Grd F β T d C)
end Line

variable (p : ℕ) [Fact p.Prime]

def vectorAtPoint {h R : ℕ} (ζ : Fin h → ℂ_[p]) (m : Fin R → padicIntMvPowerSeries p h) : Fin R → padicComplexPowerSeries p h :=
  fun r : Fin R => shift p ζ (iA p (m r))
def VanishesToOrderModuloSpan {h R : ℕ} (S : Set (Fin R → padicIntMvPowerSeries p h)) (ζ : Fin h → ℂ_[p]) (k : ℕ) (u : Fin R → padicComplexPowerSeries p h) : Prop :=
  ∃ (n : ℕ) (f : Fin n → padicComplexPowerSeries p h) (m : Fin n → Fin R → padicIntMvPowerSeries p h), (∀ i : Fin n, m i ∈ S) ∧
    ∀ (r : Fin R) (I : Fin h →₀ ℕ), multiIndexTotalDegree I ≤ k →
      MvPowerSeries.coeff I (u r - ∑ i : Fin n, f i * vectorAtPoint p ζ (m i) r) = 0
def dz {h R : ℕ} (δ : Fin R → Fin h → ℤ_[p]) (ζ : Fin h → ℂ_[p]) (v : Fin R → padicComplexPowerSeries p h) : padicComplexPowerSeries p h :=
  ∑ r : Fin R, v r * (shift p ζ (iA p (th p (δ r))) - 1)
def Nil {h R : ℕ} (δ : Fin R → Fin h → ℤ_[p]) (ζ : Fin h → ℂ_[p]) (la : padicComplexPowerSeries p h) (y v : Fin R → padicComplexPowerSeries p h) :
    Fin R → padicComplexPowerSeries p h := dz p δ ζ v • y - la • v
def Thc {d e R : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (la : padicComplexPowerSeries p (d + 1 + e))
    (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) : Fin R → padicComplexPowerSeries p (d + 1 + e) :=
  (fun r : Fin R => senDerivation₂ p d e c t (v r)) + T *ᵥ v + la • v
def kos {h R : ℕ} (δ : Fin R → Fin h → ℤ_[p]) (r l : Fin R) : Fin R → padicIntMvPowerSeries p h :=
  (th p (δ r) - 1) • (Pi.single l 1 : Fin R → padicIntMvPowerSeries p h) - (th p (δ l) - 1) • (Pi.single r 1 : Fin R → padicIntMvPowerSeries p h)

section
variable {d e R : ℕ} (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
  (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
  (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
  (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p])
  (S : Set (Fin R → padicIntMvPowerSeries p (d + 1 + e))) (lam : Fin (d + 1 + e) → ℂ_[p])

def Lam : Prop :=
  (∀ j : Fin (d + 1), ∑ i : Fin (d + 1 + e), lam i * c j (Pi.single i 1) = 0) ∧
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ ∈ H, ∀ l : Fin e,
    σ • (∑ i : Fin (d + 1 + e), lam i * up l (Pi.single i 1)) = ∑ i : Fin (d + 1 + e), lam i * up l (Pi.single i 1)

def JetsSpannedByCorrectedEigenvectors : Prop := ∀ (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (u : Fin e → padicComplexPowerSeries p (d + 1 + e)),
  isLogHodgeTateDecomposition p d e c up t u → ∀ (n : ℕ) (ζ : Fin (d + 1 + e) → ℂ_[p]), (∀ i : Fin (d + 1 + e), ζ i ^ p ^ n = 1) →
  ∃ y : Fin R → padicComplexPowerSeries p (d + 1 + e), ∀ k : ℕ,
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
      (∀ σ ∈ H, AbsoluteGrothendieck.SenOperatorRankOne.Stmt.isOneModPow p n (inertiaCyclotomicCharVal p σ) ∧
        ∀ i j : Fin (d + 1 + e), (p : ℤ_[p]) ^ n ∣ openActionMatrixEntry p act σ i j - if i = j then 1 else 0) ∧
      ∃ (N K L : ℕ) (a : Fin N → Fin K → ℂ_[p]) (m : Fin N → Fin K → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (w : Fin N → ℕ)
        (v : Fin N → Fin R → padicComplexPowerSeries p (d + 1 + e)),
        (∀ l : Fin N, v l = ∑ q : Fin K, (MvPowerSeries.C (a l q) : padicComplexPowerSeries p (d + 1 + e)) • vectorAtPoint p ζ (m l q)) ∧
        (k = 0 → ∀ l : Fin N, w l ≤ 1) ∧
        (∀ v' : Fin R → padicComplexPowerSeries p (d + 1 + e), ∃ b : Fin N → ℂ_[p],
          VanishesToOrderModuloSpan p S ζ k (v' - ∑ l : Fin N, (MvPowerSeries.C (b l) : padicComplexPowerSeries p (d + 1 + e)) • v l)) ∧
        (∀ l : Fin N, VanishesToOrderModuloSpan p S ζ k (Thc p c t (T.map (shift p ζ)) (OpenSubgroupModule.lg p lam) (v l) - dz p δ ζ (v l) • y -
          (w l : padicComplexPowerSeries p (d + 1 + e)) • v l)) ∧
        (∀ l : Fin N, VanishesToOrderModuloSpan p S ζ k ((Nil p δ ζ (OpenSubgroupModule.lg p lam) y)^[L] (v l))) ∧
        ∀ σ ∈ H, ∀ l : Fin N, VanishesToOrderModuloSpan p S ζ k
          (∑ q : Fin K, (MvPowerSeries.C (σ • a l q) : padicComplexPowerSeries p (d + 1 + e)) • vectorAtPoint p ζ (auxiliaryActionDatum p act U σ (m l q)) -
            ∑ i ∈ Finset.range L, (MvPowerSeries.C (chi p (σ : padicAbsGaloisGroup p) ^ w l *
              AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.padicLogLimit p (chi p (σ : padicAbsGaloisGroup p)) ^ i / (i.factorial : ℂ_[p])) : padicComplexPowerSeries p (d + 1 + e)) •
              (Nil p δ ζ (OpenSubgroupModule.lg p lam) y)^[i] (v l))

def CorrectedJetsCondition : Prop := Lam p c up lam ∧ JetsSpannedByCorrectedEigenvectors p act c up U T δ S lam
end

def GalQ {h R : ℕ} (act : OpenInertiaAction p h) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (Q : Prop) : Prop :=
  (IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ H0 ≤ act.G) ∧ U 1 = 1 ∧
  (∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (openActionSubst p act σ)) ∧
  (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
    ∀ i j : Fin R, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k) ∧ Q

def IsFreeSenModuleWith (d e R : ℕ) (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (Q : Prop) : Prop :=
  openActionHodgeTateData p d e act c up ∧ ∃ (H0 H1 : Subgroup (padicInertiaSubgroup p)) (n1 : ℕ) (c' : ℝ),
    GalQ p act H0 U Q ∧ isSenOperatorOnSeries p d e act c up H0 H1 U T n1 c'

abbrev IsFreeSenModule (d e R : ℕ) (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) : Prop := IsFreeSenModuleWith p d e R act c up U T True

abbrev IsFreeSenModuleWithJetCondition (d e R : ℕ) (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p])
    (S : Set (Fin R → padicIntMvPowerSeries p (d + 1 + e))) (lam : Fin (d + 1 + e) → ℂ_[p]) : Prop :=
  IsFreeSenModuleWith p d e R act c up U T (CorrectedJetsCondition p act c up U T δ S lam)

def HasJetConditionForCleanPairs {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    (N : Subgroup F) : Prop :=
  ∀ V : Subgroup F, IsOpen (V : Set F) → N ≤ V → ∀ (d e R : ℕ) (b : Fin R → V), IsFreeProPBasis p V R b →
    ∀ (act : OpenInertiaAction p (d + 1 + e)) (ab : F → Fin (d + 1 + e) → ℤ_[p]), Pair p ρ V act ab → (∀ y ∈ N, ab y = 0) →
    ∀ (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (D : F → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))),
      IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U → IsFreeSenModule p d e R act c up U T →
      ∃ lam : Fin (d + 1 + e) → ℂ_[p], CorrectedJetsCondition p act c up U T (fun r : Fin R => ab (b r)) (D '' (N : Set F)) lam

end
end AbsoluteGrothendieck.ClosedSurfaceClasses
