import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Statement

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CleanPairModule₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
    (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
    Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T, IsModAtEveryPrime X V d e R b ab D T

def Full_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (V : Subgroup X.F), IsOpen (V : Set X.F) → ∃ M : ModAtEveryPrime X, M.V = V ∧ M.IsFull

def Rk_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), 2 ≤ M.R

def Dim_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), ∃ c : Fin (M.d + 1) → Fin M.h → ℂ_[p],
    (∀ j, M.FormHasWeight 1 (c j)) ∧ LinearIndependent ℂ_[p] c ∧
    (∀ c' : Fin M.h → ℂ_[p], M.FormHasWeight 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range c)) ∧
    ∀ a : M.B, (∀ j, form (c j) a = 0) → a = 0

def Ad_Cut_atEveryPrime : Prop := Dim_Cut_atEveryPrime p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M),
    (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
      Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
      Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

def Pi_Cut_atEveryPrime : Prop := Dim_Cut_atEveryPrime p → ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X), M'.V ≤ M.V → M'.IsFull →
    ∃ π : M'.B →ₗ[ℤ_[p]] M.B, ∀ v ∈ M'.V, M.ab v = π (M'.ab v)

def Alg_Cut_atEveryPrime : Prop := Dim_Cut_atEveryPrime p → (∀ g : ℕ, Nonempty (GaussField₂ p g)) → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (A : ArithAtEveryPrime X),
    M.IsFull → ∃ z : PtAtEveryPrime M, z.Alg A

theorem ex_of_atEveryPrime (hL : LinkStatementAtEveryPrime p) (h1 : CleanPairModule₂AtEveryPrime p) (h2 : Full_Cut_atEveryPrime p) (h3 : Rk_Cut_atEveryPrime p) (h4 : Dim_Cut_atEveryPrime p)
    (h5 : Ad_Cut_atEveryPrime p) (h6 : Pi_Cut_atEveryPrime p) (h7 : Alg_Cut_atEveryPrime p) (he : isCompatibleRootsOfUnity p (eps p))
    (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : GenusZeroDataExistAtEveryPrime p := by
  refine ⟨he, hG, hL, fun X => ⟨h2 X, h1 X, fun M => ⟨h3 X M, ?_, h7 h4 hG X M, h6 h4 X M, h5 h4 X M⟩⟩⟩
  obtain ⟨c, hc1, hc2, -⟩ := h4 X M
  exact ⟨⟨c, hc1, hc2, (hG _).some⟩⟩

end

end AbsoluteGrothendieck.W71.Ex
