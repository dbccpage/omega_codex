import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Defs

namespace AbsoluteGrothendieck.ClosedSurfaceTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb NoStableNoncuspidalProcyclic HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Tw
variable {p} {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X)

def gVAtEveryPrime (X : BaseAtEveryPrime p) (V : Subgroup X.F) : ℕ := V.index * (X.g - 1) + 1

def SpnAtEveryPrime (V : Subgroup X.F) {m : ℕ} (w : Fin m → X.F → ℂ_[p]) : Prop :=
  (∀ j : Fin m, w j ∈ SurfaceWeightOneHomsAtEveryPrime A V) ∧ ∀ u ∈ SurfaceWeightOneHomsAtEveryPrime A V, ∃ c : Fin m → Qb p, ∀ v ∈ V,
    u v = ∑ j : Fin m, algebraMap (Qb p) ℂ_[p] (c j) * w j v

def IndAtEveryPrime (V : Subgroup X.F) {m : ℕ} (w : Fin m → X.F → ℂ_[p]) : Prop :=
  ∀ c : Fin m → Qb p, (∀ v ∈ V, ∑ j : Fin m, algebraMap (Qb p) ℂ_[p] (c j) * w j v = 0) → c = 0

def PtsAtEveryPrime : Prop := ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
  ∃ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
    (_ : Algebra (Qb p) Ω) (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)), SpnAtEveryPrime A V w ∧ AlgebraicIndependent (Qb p) θ ∧
    Y.card + 2 ≤ 2 * gVAtEveryPrime X V ∧ ∀ (T : PreAtEveryPrime A) (g : Fin m → T.KK) (io : T.KK →ₐ[Qb p] Ω),
      (∀ j : Fin m, T.IsDifferentialFormOf V (w j) (g j)) → g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j

def ExistsOpenTowerAtEveryPrime : Prop := ∃ T : PreAtEveryPrime A, T.Tower ∧ T.HasOpenGroup

end Tw

def TowerGroupOpenAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A), T.Tower → T.HasOpenGroup

def CurveOfOpenAndPointsAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X), ExistsOpenTowerAtEveryPrime A → PtsAtEveryPrime A → IsCurve1 p A.ρ1 (nil X.F) X.g

def LocalTheoremConverseAtEveryPrime : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ),
    2 ≤ g → CurveSurfaceGroup.Act p ρ1 ρ → IsCurve1 p ρ1 (nil F) g → SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ ∧ OnlyWeightsZeroOne p ρ ∧ HasHodgeTateHomology ρ1 ∧ HasHodgeTateSection₂ p ρ1 ∧
    (∃ a b : Fin g → (⊤ : Subgroup F), SurfSys p ⊤ g a b) ∧
    ∀ a b : Fin g → (⊤ : Subgroup F), SurfSys p ⊤ g a b → H2G p ρ1 a b

def QuotientBoundByGenusAtEveryPrime : Prop := 2 ≤ p → ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (π : GaM M →* F),
    ProP p F → SurfSys p ⊤ g a b → Continuous π → Function.Surjective π →
    (∀ γ : GaM M, FixesMaxProPUnramifiedOutside p (∅ : Finset (Place (Qb p) M)) γ → π γ = 1) → g ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M ∧
    (FunctionFieldAdelesRiemannRoch.gen (Qb p) M ≤ g → ∀ γ : GaM M, π γ = 1 → FixesMaxProPUnramifiedOutside p (∅ : Finset (Place (Qb p) M)) γ)

def DimensionStatementAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    ∃ w : Fin (gVAtEveryPrime X V) → X.F → ℂ_[p], SpnAtEveryPrime A V w ∧ IndAtEveryPrime V w

def PuncturedCurveFullTowerAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (n0 : ℕ), IsOpen (V : Set X.F) →
    ∃ (Y : AbsoluteGrothendieck.L0.CtxAtEveryPrime p) (B : AbsoluteGrothendieck.L0.ArithAtEveryPrime Y) (T' : AbsoluteGrothendieck.CrossedProductTowers.PreAtEveryPrime B) (pr : Y.F →* X.F)
      (j : T.KK →ₐ[RatFunc (Qb p)] T'.KK) (c0 : Fin Y.n), T'.Full ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p Y.ρ (Y.x c0) ∧ n0 ≤ Y.n ∧
      Y.g = FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) ∧ IsCurve1 p B.ρ1 Y.x Y.g ∧ Continuous pr ∧ pr.range = T.D ⊓ V ∧
      (∀ c : Fin Y.n, pr (Y.x c) = 1) ∧ (∀ (d : Y.F) (z : T.KK), j (T.a (pr d) z) = T'.a d (j z)) ∧
      (∀ z : T'.KK, z ∈ T'.M ⊤ ↔ ∃ a ∈ T.M V, j a = z) ∧
      ∀ e' : T'.E, ∃ e : T.E, (e : ArithSemidirectProductAtEveryPrime A).left ∈ V ∧
        (((e : ArithSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = ((e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).right : B.G1) ∧
        (∀ z : T.KK, j (T.act e z) = T'.act e' (j z)) ∧ ∀ d : Y.F,
          SemidirectProduct.inl (pr ((e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).left * B.ρ1 (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).right d *
            (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂AtEveryPrime B).left⁻¹)) = (e : ArithSemidirectProductAtEveryPrime A) * SemidirectProduct.inl (pr d) * (e : ArithSemidirectProductAtEveryPrime A)⁻¹

def DifferentialInjectiveAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    ∀ w ∈ SurfaceWeightOneHomsAtEveryPrime A V, T.IsDifferentialFormOf V w 0 → ∀ v ∈ T.D ⊓ V, w v = 0

def FixedElementsStatementAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A), T.Tower → T.HasOpenGroup →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ N ≤ T.D ∧ ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
      V ≤ N → ∀ z : T.KK, z ∈ T.M V ↔ z ∈ T.KY V

def LevelStatementAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra (Qb p) Ω] (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)) (g : Fin m → T.KK),
    IsOpen (V : Set X.F) → V ≤ T.D → (∀ z : T.KK, z ∈ T.M V ↔ z ∈ T.KY V) → SpnAtEveryPrime A V w →
    AlgebraicIndependent (Qb p) θ → Y.card + 2 ≤ 2 * gVAtEveryPrime X V → (∀ j : Fin m, T.IsDifferentialFormOf V (w j) (g j)) →
    (∀ io : T.KK →ₐ[Qb p] Ω, g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j) →
    FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) = gVAtEveryPrime X V ∧ Y.Nonempty ∧
      ∀ y ∈ Y, ∃ (io : T.KK →ₐ[Qb p] Ω) (la : Ω), la ≠ 0 ∧ ∀ j : Fin m, io (g j) = la * y j

def CurveUniquenessAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X), PtsAtEveryPrime A → OpenTowersSameCurvesAtEveryPrime A

def RiemannHurwitzFormulaAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) : ℤ) - 1 = (T.D ⊓ V).relIndex T.D * ((FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) : ℤ) - 1)

def FullTowerIsCurveTowerAtEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    T.E = ⊤ → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g → IsCurve1 p A.ρ1 (nil X.F) X.g

end

end AbsoluteGrothendieck.ClosedSurfaceTowers
