import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.FamilyRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.Evaluation

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Matrix

noncomputable section

open Classical

def formalExp {σ K : Type} [Field K] [CharZero K] (φ : MvPowerSeries σ K) : MvPowerSeries σ K :=
  MvPowerSeries.subst (fun _ : Unit => φ) (PowerSeries.exp K)

variable {p : ℕ} [Fact p.Prime] {d f e e'' : ℕ} {Q : hodgeTateQuotient p d f e e''} {F : completeAlgClosedFieldWithAction p}
  {S : W4Base p F.Cp F.G} {O : baseLyingOverHodgeTateDatum d e Q.actB Q.cb Q.upB S} (P : familyParameters Q F S O)

def familyLatticeBasisVec (k : Fin (d + f + 1 + (e + e''))) : P.Λ :=
  ⟨Pi.single k 1, fun i => by by_cases h : i = k <;> simp [h]⟩

def familySenOperator {R : ℕ} (ze : Fin (d + f + 1 + (e + e'')) → ℂ_[p])
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + f + 1 + (e + e'')))) : Matrix (Fin R) (Fin R) P.X :=
  fun i j => evalNilpotent O.io
    (fun k => algebraMap F.Cp P.X (O.io (ze k)) * (P.D.u (familyLatticeBasisVec P k) - 1))
    (taylorSeriesAtPoint (fun k => ze k - 1) (T0 i j))

def familyComponent (x : P.X) (a : P.ι) : MvPowerSeries P.σ F.Cp := (x.co P.D.expTwoCocycle a).val

def characterTaylorMap (χ : AddChar P.ι F.Cp) (x : P.X) : MvPowerSeries P.σ F.Cp :=
  ∑ a : P.ι, MvPowerSeries.C (χ a) * formalExp (P.y (P.rep a)).val * familyComponent P x a


end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1
