import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CleanPairModule₂ : Prop := ∀ (X : Ctx p) (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
    (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
    Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T, IsMod X V d e R b ab D T
def Full_Cut : Prop := ∀ (X : Ctx p) (V : Subgroup X.F), IsOpen (V : Set X.F) → ∃ M : Mod X, M.V = V ∧ M.IsFull
def Rk_Cut : Prop := ∀ (X : Ctx p) (M : Mod X), 2 ≤ M.R
def Dim_Cut : Prop := ∀ (X : Ctx p) (M : Mod X), ∃ c : Fin (M.d + 1) → Fin M.h → ℂ_[p],
    (∀ j, M.FormHasWeight 1 (c j)) ∧ LinearIndependent ℂ_[p] c ∧
    (∀ c' : Fin M.h → ℂ_[p], M.FormHasWeight 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range c)) ∧
    ∀ a : M.B, (∀ j, form (c j) a = 0) → a = 0
def Ad_Cut : Prop := Dim_Cut p → ∀ (X : Ctx p) (M : Mod X) (z : Pt M),
    (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
      Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
      Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G
def Pi_Cut : Prop := Dim_Cut p → ∀ (X : Ctx p) (M M' : Mod X), M'.V ≤ M.V → M'.IsFull →
    ∃ π : M'.B →ₗ[ℤ_[p]] M.B, ∀ v ∈ M'.V, M.ab v = π (M'.ab v)
def Alg_Cut : Prop := Dim_Cut p → (∀ g : ℕ, Nonempty (GaussField₂ p g)) → ∀ (X : Ctx p) (M : Mod X) (A : Arith X),
    M.IsFull → ∃ z : Pt M, z.Alg A

theorem ex_of (hL : LinkStatement p) (h1 : CleanPairModule₂ p) (h2 : Full_Cut p) (h3 : Rk_Cut p) (h4 : Dim_Cut p)
    (h5 : Ad_Cut p) (h6 : Pi_Cut p) (h7 : Alg_Cut p) (he : isCompatibleRootsOfUnity p (eps p))
    (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : GenusZeroDataExist p := by
  refine ⟨he, hG, hL, fun X => ⟨h2 X, h1 X, fun M => ⟨h3 X M, ?_, h7 h4 hG X M, h6 h4 X M, h5 h4 X M⟩⟩⟩
  obtain ⟨c, hc1, hc2, -⟩ := h4 X M
  exact ⟨⟨c, hc1, hc2, (hG _).some⟩⟩
end
end AbsoluteGrothendieck.W71.Ex
