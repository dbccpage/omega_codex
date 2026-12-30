import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Defs

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime (F g n x ρ)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers (IndAtEveryPrime gVAtEveryPrime)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (ArithAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb NoStableNoncuspidalProcyclic HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Tw
variable {p} {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X)

def SpnAtEveryPrime (V : Subgroup X.F) {m : ℕ} (w : Fin m → X.F → ℂ_[p]) : Prop :=
  (∀ j : Fin m, w j ∈ SplitWeightOneHomsAtEveryPrime A V) ∧ ∀ u ∈ SplitWeightOneHomsAtEveryPrime A V, ∃ c : Fin m → Qb p, ∀ v ∈ V,
    u v = ∑ j : Fin m, algebraMap (Qb p) ℂ_[p] (c j) * w j v

def PtsAtEveryPrime : Prop := ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
  ∃ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
    (_ : Algebra (Qb p) Ω) (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)), SpnAtEveryPrime A V w ∧ AlgebraicIndependent (Qb p) θ ∧
    Y.card + 2 ≤ 2 * gVAtEveryPrime X V ∧ ∀ (T : PreAtEveryPrime A) (g : Fin m → T.KK) (io : T.KK →ₐ[Qb p] Ω),
      (∀ j : Fin m, T.IsSplitFormOfHom V (w j) (g j)) → g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j

def ExistsOpenTower₂AtEveryPrime : Prop := ∃ T : PreAtEveryPrime A, T.Tower ∧ T.HasOpenTowerGroup

end Tw

def TowerGroupOpenAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A), T.Tower → T.HasOpenTowerGroup

def CurveOfOpenAndPointsAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X), ExistsOpenTower₂AtEveryPrime A → PtsAtEveryPrime A → IsCurve1 p A.ρ1 (nil X.F) X.g

def DimensionStatementAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    ∃ w : Fin (gVAtEveryPrime X V) → X.F → ℂ_[p], SpnAtEveryPrime A V w ∧ IndAtEveryPrime V w

def PuncturedCurveFullTowerAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (n0 : ℕ), IsOpen (V : Set X.F) →
    ∃ (Y : AbsoluteGrothendieck.L0.CtxAtEveryPrime p) (B : AbsoluteGrothendieck.L0.ArithAtEveryPrime Y) (T' : AbsoluteGrothendieck.CrossedProductTowers.PreAtEveryPrime B) (pr : Y.F →* X.F)
      (j : T.KK →ₐ[RatFunc (Qb p)] T'.KK) (c0 : Fin Y.n), T'.Full ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p Y.ρ (Y.x c0) ∧ n0 ≤ Y.n ∧
      Y.g = FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) ∧ IsCurve1 p B.ρ1 Y.x Y.g ∧ Continuous pr ∧ pr.range = T.D ⊓ V ∧
      (∀ c : Fin Y.n, pr (Y.x c) = 1) ∧ (∀ (d : Y.F) (z : T.KK), j (T.a (pr d) z) = T'.a d (j z)) ∧
      (∀ z : T'.KK, z ∈ T'.M ⊤ ↔ ∃ a ∈ T.M V, j a = z) ∧
      ∀ e' : T'.E, ∃ e : T.E, (e : GaloisSemidirectProductAtEveryPrime A).left ∈ V ∧
        (((e : GaloisSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = ((e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).right : B.G1) ∧
        (∀ z : T.KK, j (T.act e z) = T'.act e' (j z)) ∧ ∀ d : Y.F,
          SemidirectProduct.inl (pr ((e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).left * B.ρ1 (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).right d *
            (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).left⁻¹)) = (e : GaloisSemidirectProductAtEveryPrime A) * SemidirectProduct.inl (pr d) * (e : GaloisSemidirectProductAtEveryPrime A)⁻¹

def DifferentialInjectiveAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    ∀ w ∈ SplitWeightOneHomsAtEveryPrime A V, T.IsSplitFormOfHom V w 0 → ∀ v ∈ T.D ⊓ V, w v = 0

def FixedElementsStatementAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A), T.Tower → T.HasOpenTowerGroup →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ N ≤ T.D ∧ ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
      V ≤ N → ∀ z : T.KK, z ∈ T.M V ↔ z ∈ T.SplitFormRatioField V

def LevelStatementAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra (Qb p) Ω] (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)) (g : Fin m → T.KK),
    IsOpen (V : Set X.F) → V ≤ T.D → (∀ z : T.KK, z ∈ T.M V ↔ z ∈ T.SplitFormRatioField V) → SpnAtEveryPrime A V w →
    AlgebraicIndependent (Qb p) θ → Y.card + 2 ≤ 2 * gVAtEveryPrime X V → (∀ j : Fin m, T.IsSplitFormOfHom V (w j) (g j)) →
    (∀ io : T.KK →ₐ[Qb p] Ω, g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j) →
    FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) = gVAtEveryPrime X V ∧ Y.Nonempty ∧
      ∀ y ∈ Y, ∃ (io : T.KK →ₐ[Qb p] Ω) (la : Ω), la ≠ 0 ∧ ∀ j : Fin m, io (g j) = la * y j

def CurveUniquenessAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X), PtsAtEveryPrime A → OpenTowersSameCurves₂AtEveryPrime A

def RiemannHurwitzFormulaAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) : ℤ) - 1 = (T.D ⊓ V).relIndex T.D * ((FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) : ℤ) - 1)

def FullTowerIsCurveTowerAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    T.E = ⊤ → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g → IsCurve1 p A.ρ1 (nil X.F) X.g

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
