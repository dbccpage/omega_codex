import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}
variable (p)
variable {p}

def classCocycleSumEraseAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : Fin M.R → z.G.CC) (i0 : Fin M.R) :
    z.G.De → M.B :=
  fun σ => ∑ i ∈ Finset.univ.erase i0, z.P (x i) σ
variable (p)

def etaClassSumAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (x : Fin M.R → z.G.CC)
    (w : Fin M.R → Fin M.R → PowerSeries z.G.CC) (i0 : Fin M.R), EigBasis p z.β z.T x w → x i0 = 0 →
    ∀ XX, z.Reps XX → z.G.IsContinuousHomOnOpenSubgroup (classCocycleSumEraseAtEveryPrime z x i0) ∧
      ∀ i k, z.G.hy (classCocycleSumEraseAtEveryPrime z x i0) i k = ∑ x' ∈ XX, (z.m x' : z.G.CC) * z.eta x' i k

def leadingCoeffEquivariantAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (gg : Fin (M.d + 1) → PowerSeries z.G.CC),
    IsEulerPrimitiveFamily z.G z.T.trace gg → (∀ k, Hol z.β (gg k)) →
    ∀ (x : Fin M.R → z.G.CC) (w : Fin M.R → Fin M.R → PowerSeries z.G.CC) (i0 : Fin M.R),
    EigBasis p z.β z.T x w → x i0 = 0 →
    ∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ → (∀ a, ψ a ∈ z.G.C') →
    ∃ c : z.G.CC, c ≠ 0 ∧
      (∀ σ : z.G.De, (∀ i, Eqv z.β (x i) (σ.1 (x i))) → σ.1 c = ψ (classCocycleSumEraseAtEveryPrime z x i0 σ) * c) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
        (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D ∧ c ∈ L ∧
        ∀ k, D k c = -(val z.β ψ (gg k) * c)

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
