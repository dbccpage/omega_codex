import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.SymmetricSpace
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.HarishChandraModule
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.InductionStep
section
open Matrix MeasureTheory
open scoped Matrix.Norms.Operator
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryFactorCohomology
variable {N : ℕ} {s : Fin N → ℤˣ} {ι κ δ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] {sg : Fin N → Bool} {lam : Fin N → ℂ}
structure Compat (S : Sym (UnitaryWhittaker.UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ) (w : S.CoefficientSystem δ) (B : PB sg ι κ) (C : Coef δ lam) :
    Prop where
  sg_eq : ∀ a b, sg a = sg b ↔ s a = s b
  r_eq : ∀ x, S.r x = UnitaryWhittaker.mat x
  K_iff : ∀ k, k ∈ S.K ↔ (UnitaryWhittaker.mat k)ᴴ * UnitaryWhittaker.mat k = 1
  X_eq : ∀ a, (S.X a).1 = B.X a
  Y_eq : ∀ i, (S.Y i).1 = B.Y i
  c_eq : ∀ a, S.c a = B.c a
  derivativeEqAction : ∀ Z, w.dW Z = C.ξ Z.1
  cas : ∃ r : ℝ, 0 < r ∧ ∀ a b c d, ∑ i, B.Y i a b * B.Y i c d - ∑ t, B.X t a b * B.X t c d =
    if a = d ∧ b = c then (r : ℂ) else 0
def V1 (N k : ℕ) : Prop := ∀ (s : Fin N → ℤˣ) (ι κ δ : Type) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] (sg : Fin N → Bool) (lam : Fin N → ℂ) (S : Sym (UnitaryWhittaker.UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ)
  (w : S.CoefficientSystem δ) (B : PB sg ι κ) (C : Coef δ lam), Compat S w B C → IsArithmeticProgressionArrangement k lam →
  ∀ Y : SymplecticTransfer.URep (UnitaryWhittaker.UC (sgM s)), S.CasimirActsByScalar (ur Y) w.cas → ∀ c ∈ w.RelativeLieCochains (ur Y), ∀ p, 2 * p.1.card ≠ Fintype.card ι → c p = 0
def V2 (N k : ℕ) : Prop := ∀ (s : Fin N → ℤˣ) (ι κ δ : Type) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] (sg : Fin N → Bool) (lam : Fin N → ℂ) (S : Sym (UnitaryWhittaker.UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ)
  (w : S.CoefficientSystem δ) (B : PB sg ι κ) (C : Coef δ lam), Compat S w B C → IsArithmeticProgressionArrangement k lam →
  ∀ (Y : SymplecticTransfer.URep (UnitaryWhittaker.UC (sgM s))) (π : UnitaryContinuousRep (UnitaryWhittaker.UC (sgM s))), S.CasimirActsByScalar (ur Y) w.cas →
  (⨆ T ∈ BoundedIntertwiners Y π (MonoidHom.id _), LinearMap.range T.toLinearMap).topologicalClosure = ⊤ →
  ∀ c ∈ w.RelativeLieCochains π, ∀ p, 2 * p.1.card ≠ Fintype.card ι → c p = 0
def NonvanishingOneFactor (N k : ℕ) : Prop := ∀ (s : Fin N → ℤˣ) (ι κ δ : Type) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] (sg : Fin N → Bool) (lam : Fin N → ℂ) (S : Sym (UnitaryWhittaker.UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ)
  (w : S.CoefficientSystem δ) (B : PB sg ι κ) (C : Coef δ lam), Compat S w B C → IsArithmeticProgressionArrangement k lam →
  ∀ Y : SymplecticTransfer.URep (UnitaryWhittaker.UC (sgM s)), UnitaryWhittaker.InfChar Y lam → w.RelativeLieCochains (ur Y) ≠ ⊥ ∧ S.CasimirActsByScalar (ur Y) w.cas
def CasimirScalarOnIrreducible : Prop := ∀ (N : ℕ) (s : Fin N → ℤˣ) (ι κ : Type) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  (S : Sym (UnitaryWhittaker.UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ), (∀ x, S.r x = UnitaryWhittaker.mat x) →
  (∀ k, k ∈ S.K ↔ (UnitaryWhittaker.mat k)ᴴ * UnitaryWhittaker.mat k = 1) → ∀ Y : SymplecticTransfer.URep (UnitaryWhittaker.UC (sgM s)), ∃ c : ℝ, S.CasimirActsByScalar (ur Y) c
end UnitaryBaseChange.UnitaryFactorCohomology
end
end
section
open scoped Matrix Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
def UnitarySymmetricSpaceOneFactor (N : ℕ) : Prop := ∀ (s : Fin N → ℤˣ) (d : ℕ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (a : Fin N → ℤ), DefiniteUnitaryGroup.IsHighestWeightRep a ξ →
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : LinearOrder ι) (_ : Fintype κ) (_ : DecidableEq κ)
    (S : Sym (UnitaryWhittaker.UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ) (w : S.CoefficientSystem (Fin d)) (sg : Fin N → Bool) (B : PB sg ι κ)
    (C : Coef (Fin d) fun i => -((a i : ℂ) + AutomorphicRepresentationsGL.rhoB N i)),
    UnitaryFactorCohomology.Compat S w B C ∧ (∀ x, S.θ x = x) ∧ S.s = 1 ∧ (∀ k ∈ S.K, (UnitaryWhittaker.mat k).charpoly.Separable → S.Ell k) ∧
    (∀ x, (w.W x).trace = (ξ x.1).trace) ∧ w.I = 1
end UnitaryBaseChange
end
end
