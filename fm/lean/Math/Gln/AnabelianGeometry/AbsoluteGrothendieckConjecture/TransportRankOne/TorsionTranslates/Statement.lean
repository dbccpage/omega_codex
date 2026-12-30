import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.Statement

namespace AbsoluteGrothendieck.TransportRankOne
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def latticeMapMatrix₂ {h h' : ℕ} (q : (Fin h → ℤ_[p]) → Fin h' → ℤ_[p]) : Fin h → Fin h' → ℤ_[p] := fun i => q (Pi.single i 1)
def iA {h : ℕ} (f : padicIntMvPowerSeries p h) : padicComplexPowerSeries p h := MvPowerSeries.map (rankOneBaseCp p).ι f
def ConvergesOnOpenPolydisc₂ {h : ℕ} (f : padicComplexPowerSeries p h) : Prop := ∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r
def res {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (io : ℂ_[p] →+* CC)
    (β : (Fin h → ℤ_[p]) → CC) (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : PowerSeries CC := onS io β (shift p ζ f)
def IsPrimePowerTorsionPoint {h : ℕ} (ζ : Fin h → ℂ_[p]) : Prop := ∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1
def evZ {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : ℂ_[p] := evalCpPowerSeries p (fun i => ζ i - 1) f

def TorsionTranslationRingHom : Prop := ∀ h : ℕ,
    (∀ f : padicIntMvPowerSeries p h, ConvergesOnOpenPolydisc₂ p (iA p f)) ∧ (∀ f : padicComplexPowerSeries p h, shift p 1 f = f) ∧
    (∀ i : Fin h, ConvergesOnOpenPolydisc₂ p (logOneAddX₂ p i)) ∧ (∀ (i : Fin h) f, ConvergesOnOpenPolydisc₂ p f → ConvergesOnOpenPolydisc₂ p (invariantDerivationPadicComplex p i f)) ∧
    (∀ (h' : ℕ) (σ : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) f, ConvergesOnOpenPolydisc₂ p f → ConvergesOnOpenPolydisc₂ p (twistedSubstitutionCp p σ M f)) ∧
    ∀ ζ : Fin h → ℂ_[p], IsPrimePowerTorsionPoint p ζ →
      (∀ f, ConvergesOnOpenPolydisc₂ p f → ConvergesOnOpenPolydisc₂ p (shift p ζ f) ∧ MvPowerSeries.constantCoeff (shift p ζ f) = evZ p ζ f) ∧
      (∀ f g, ConvergesOnOpenPolydisc₂ p f → ConvergesOnOpenPolydisc₂ p g → shift p ζ (f + g) = shift p ζ f + shift p ζ g ∧
        shift p ζ (f * g) = shift p ζ f * shift p ζ g) ∧
      (∀ a, shift p ζ (MvPowerSeries.C a) = MvPowerSeries.C a) ∧
      (∀ a, shift p ζ (iA p (th p a)) = MvPowerSeries.C (evZ p ζ (iA p (th p a))) * iA p (th p a)) ∧
      (∀ ψ : AddChar (Fin h → ℤ_[p]) ℂ_[p], (∃ n : ℕ, ∀ a, ψ a ^ p ^ n = 1) → (∀ i, ζ i = ψ (Pi.single i 1)) →
        ∀ a, evZ p ζ (iA p (th p a)) = ψ a) ∧
      (∀ i, shift p ζ (logOneAddX₂ p i) = logOneAddX₂ p i) ∧
      (∀ i f, ConvergesOnOpenPolydisc₂ p f → shift p ζ (invariantDerivationPadicComplex p i f) = invariantDerivationPadicComplex p i (shift p ζ f)) ∧
      ∀ (h0 : ℕ) (σ : padicAbsGaloisGroup p) (M : Fin h0 → Fin h → ℤ_[p]) (ζ0 : Fin h0 → ℂ_[p]),
        (∀ i, σ • ζ0 i = evZ p ζ (iA p (th p (M i)))) → IsPrimePowerTorsionPoint p ζ0 ∧
        ∀ f, ConvergesOnOpenPolydisc₂ p f → shift p ζ (twistedSubstitutionCp p σ M f) = twistedSubstitutionCp p σ M (shift p ζ0 f)

end
end AbsoluteGrothendieck.TransportRankOne
