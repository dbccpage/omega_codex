import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Statement

namespace AbsoluteGrothendieck.W80
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CurveUniqueness : Prop := ∀ (X : Ctx p) (M : Mod X) (d e : ℕ) (ab : X.F → Fin (d + 1 + e) → ℤ_[p])
    (D : X.F → Fin M.R → padicIntMvPowerSeries p (d + 1 + e)) (T : Matrix (Fin M.R) (Fin M.R) (padicComplexPowerSeries p (d + 1 + e)))
    (π : (Fin (d + 1 + e) → ℤ_[p]) →ₗ[ℤ_[p]] M.B) (z : Pt M), IsMod X M.V d e M.R M.b ab D T →
    (∀ v ∈ M.V, M.ab v = π (ab v)) → T.map (onS z.G.io fun a => z.β (π a)) = z.T

def CoverMultiplicityFullLattice : Prop := ∀ (X : Ctx p) (MA M M1 : Mod X) (z : Pt M) (k : ℕ) (j : M1.B →ₗ[ℤ_[p]] M.B),
    MA.IsFull → MA.V = M.V → MA.IsModPowerKernel k M1.V → (∀ v ∈ M1.V, M.ab v = j (M1.ab v)) → ∀ y : z.G.CC,
    Module.finrank z.G.CC (KK (fun a => z.β (j a)) (M1.T.map (onS z.G.io fun a => z.β (j a)))
      (fun r => M1.ab (M1.b r)) y) = p ^ (k * (MA.h - M.h)) * z.m y

def EigensectionValuesAtZero : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    ∀ x : z.G.CC, (∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1))) →
    ∀ k, ∃ w ∈ z.K x, ∀ i, ∑ r, ev0 w r * z.G.zp (M.ab (M.b r) i) = z.G.hy (fun δ => M.ab (cc δ.1)) i k

def StepZeroStatement : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (π : M'.B →ₗ[ℤ_[p]] M.B), M'.V = M.V →
    (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) →
    (∃ (z' : Pt M') (s : Step z z'), s.k = 0 ∧ s.π = π) ∧
    ∀ A : Arith X, z.Alg A → (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M'.V, M'.ab v = 0 → M'.ab (A.ρ1 u v) = 0) →
      ∃ (z' : Pt M') (s : Step z z'), s.k = 0 ∧ s.π = π ∧ z'.Alg A

def IndependenceStatement₂ : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (g n : ℕ) (α β : Fin g → M.V) (y : Fin n → M.V),
    M.IsFull → MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y → 3 ≤ n → ∀ c c', c ≠ c' →
    LinearIndependent ℂ_[p] ![fun j => form (z.c j) (M.ab (y c)), fun j => form (z.c j) (M.ab (y c'))]

def CurveUniquenessReduction : Prop := GenusZeroDataExist p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPoint p → CurveUniqueness p
def BStep0 : Prop := GenusZeroDataExist p → EmbeddingStatement p → StepZeroStatement p
def CoverMultiplicityReduction : Prop := GenusZeroDataExist p → FunAuxiliaryStatement p → IndependenceStatement p → RestrictionToSigmaRingHom p → SplittingProperty p → BaseChangeStatement p → ClassesOfPoint p →
  StepProperties p → StepZeroStatement p → CoverMultiplicityFullLattice p
def BIndep : Prop := GenusZeroDataExist p → IndependenceStatement₂ p

end
end AbsoluteGrothendieck.W80
