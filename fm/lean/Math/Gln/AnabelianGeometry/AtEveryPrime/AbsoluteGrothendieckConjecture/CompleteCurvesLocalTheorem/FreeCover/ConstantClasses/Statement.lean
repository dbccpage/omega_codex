import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Notation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.StatementNotation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def BaseOverPointExistsAtEveryPrime : Prop := MarkedGroupDataExist₂AtEveryPrime p → EmbeddingStatement p → LeafBaseOverGaussFieldAtEveryPrime p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), Nonempty (SrcAtEveryPrime z)

def TateBoundNoTwistedInvariants₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ), IsOpen (H : Set s.Γ) →
    s.TateCharacterPowerBound H ∧ ∀ y : s.G.CC, (∀ σ ∈ H, s.ck σ * σ • y = y) → y = 0

def BaseOverPointPropertiesAtEveryPrime : Prop := FunAuxiliaryStatement p → IndependenceStatement p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ),
    IsOpen (H : Set s.Γ) → s.S.De ≤ H → s.IsPlaneBase H

def Onp_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ), s.IsPlaneBase H → s.OnP

def Ona_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ) (b : s.IsPlaneBase H), s.OnP →
    ∀ n : ℕ, (∀ f : padicComplexPowerSeries p M.h, (∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] M.h r) →
      (s.pb H b).A n s.G.FF (s.onP f)) ∧
    ∀ f : padicIntMvPowerSeries p M.h, (s.pb H b).A n s.G.FF (s.iwasawaToPlane f) ∧ (s.pb H b).gn n (s.iwasawaToPlane f) ≤ 1

def Grp_Cut_atEveryPrime : Prop := FunAuxiliaryStatement p → IndependenceStatement p → EtaEmbeddingNaturality p → BaseChangeStatement p → ClassesOfPointAtEveryPrime p →
    ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (x : z.G.CC), z.RepresentsMarkedClass₂ x → z.eta x = 0 →
    ∀ W : Subgroup (padicInertiaSubgroup p), IsOpen (W : Set (padicInertiaSubgroup p)) →
    ∃ (H : Subgroup s.Γ) (κ : s.Γ → M.B), IsOpen (H : Set s.Γ) ∧ s.S.De ≤ H ∧ (∀ σ ∈ H, s.O.res σ ∈ W) ∧
      s.φ x ∈ s.G.FF ∧ (∀ σ ∈ H, s.β (κ σ) = s.ck σ * σ • s.φ x - s.φ x) ∧ ∀ σ ∈ s.S.De, κ σ = 0

def Dth_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) t u,
    isLogHodgeTateDecomposition p M.d M.e s.c s.up t u → ∀ r : Fin M.R,
      ∑ i, M.T i r * (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (s.δ i)) - 1) =
        senDerivation₂ p M.d M.e s.c t (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (s.δ r)))

def Norm_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ) (b : s.IsPlaneBase H),
    (s.pb H b).Norm

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def MatrixActionCommutesWithDifferentialAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z), ∀ u ∈ s.act.G, ∀ r : Fin M.R,
    ∑ i, s.U u i r * (th p (s.δ i) - 1) = openActionSubst p s.act u (th p (s.δ r) - 1)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology

noncomputable section

section Src
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

def firstGaussVariableAtEveryPrime : s.G.CC := s.G.θ (Fin.castAdd M.e 0)

def upsilonGaussVariableAtEveryPrime (l : Fin s.S.e) : s.G.CC := s.G.θ (Fin.natAdd (M.d + 1) (Fin.cast s.O.he l))

def substitutionScalars₂AtEveryPrime (n : ℕ) : Fin s.S.g → s.G.CC :=
  Fin.cons ((p : s.G.CC) ^ n * firstGaussVariableAtEveryPrime s) fun l => (p : s.G.CC) ^ n * s.S.vr' l * upsilonGaussVariableAtEveryPrime s l

def rhoAtEveryPrime (n : ℕ) : s.S.Ainf →+* IteratedPowerSeries s.G.CC := leafRingToPlane s.S (substitutionScalars₂AtEveryPrime s n)

def seriesToPlaneHomAtEveryPrime (n : ℕ) : s.S.PS →+* IteratedPowerSeries s.G.CC := leafSeriesToPlane s.S (substitutionScalars₂AtEveryPrime s n)

def scaledLatticeVector₃AtEveryPrime (n : ℕ) (b : M.B) : padicRationalSpace p s.S.h := ((p ^ n : ℕ) : ℚ_[p])⁻¹ • fun i => toV p b (Fin.cast s.O.hh i)

end Src

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho

end
