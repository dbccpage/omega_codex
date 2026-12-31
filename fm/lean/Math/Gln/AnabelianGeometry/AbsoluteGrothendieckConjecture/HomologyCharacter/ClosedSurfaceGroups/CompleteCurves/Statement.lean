import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Defs

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F g n x ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers (Ind gV nil)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerFormsPoints.ClassExtensionAuxiliary
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerFormsPoints.ClassExtensionAuxiliary


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb NoStableNoncuspidalProcyclic HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Gp
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F]
end Gp

section Tw
variable {p} {X : Base p} (A : Arith X)
def Spn (V : Subgroup X.F) {m : ℕ} (w : Fin m → X.F → ℂ_[p]) : Prop :=
  (∀ j : Fin m, w j ∈ SplitWeightOneHoms A V) ∧ ∀ u ∈ SplitWeightOneHoms A V, ∃ c : Fin m → Qb p, ∀ v ∈ V,
    u v = ∑ j : Fin m, algebraMap (Qb p) ℂ_[p] (c j) * w j v
def Pts : Prop := ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
  ∃ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
    (_ : Algebra (Qb p) Ω) (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)), Spn A V w ∧ AlgebraicIndependent (Qb p) θ ∧
    Y.card + 2 ≤ 2 * gV X V ∧ ∀ (T : Pre A) (g : Fin m → T.KK) (io : T.KK →ₐ[Qb p] Ω),
      (∀ j : Fin m, T.IsSplitFormOfHom V (w j) (g j)) → g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j
def ExistsOpenTower₂ : Prop := ∃ T : Pre A, T.Tower ∧ T.HasOpenTowerGroup
end Tw

def TowerProperty : Prop := ∀ (X : Base p) (A : Arith X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → NoStableMaximalProcyclicClass p X.ρ → ∃ T : Pre A, T.Tower
def TowerGroupOpen : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A), T.Tower → T.HasOpenTowerGroup

def CurveOfOpenAndPoints : Prop := ∀ (X : Base p) (A : Arith X), ExistsOpenTower₂ A → Pts A → IsCurve1 p A.ρ1 (nil X.F) X.g

def DimensionStatement : Prop := ∀ (X : Base p) (A : Arith X) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    ∃ w : Fin (gV X V) → X.F → ℂ_[p], Spn A V w ∧ Ind V w
def PuncturedCurveFullTower : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (n0 : ℕ), IsOpen (V : Set X.F) →
    ∃ (Y : AbsoluteGrothendieck.L0.Ctx p) (B : AbsoluteGrothendieck.L0.Arith Y) (T' : AbsoluteGrothendieck.CrossedProductTowers.Pre B) (pr : Y.F →* X.F)
      (j : T.KK →ₐ[RatFunc (Qb p)] T'.KK) (c0 : Fin Y.n), T'.Full ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p Y.ρ (Y.x c0) ∧ n0 ≤ Y.n ∧
      Y.g = FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) ∧ IsCurve1 p B.ρ1 Y.x Y.g ∧ Continuous pr ∧ pr.range = T.D ⊓ V ∧
      (∀ c : Fin Y.n, pr (Y.x c) = 1) ∧ (∀ (d : Y.F) (z : T.KK), j (T.a (pr d) z) = T'.a d (j z)) ∧
      (∀ z : T'.KK, z ∈ T'.M ⊤ ↔ ∃ a ∈ T.M V, j a = z) ∧
      ∀ e' : T'.E, ∃ e : T.E, (e : GaloisSemidirectProduct A).left ∈ V ∧
        (((e : GaloisSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) = ((e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).right : B.G1) ∧
        (∀ z : T.KK, j (T.act e z) = T'.act e' (j z)) ∧ ∀ d : Y.F,
          SemidirectProduct.inl (pr ((e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).left * B.ρ1 (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).right d *
            (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).left⁻¹)) = (e : GaloisSemidirectProduct A) * SemidirectProduct.inl (pr d) * (e : GaloisSemidirectProduct A)⁻¹
def DifferentialInjective : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    ∀ w ∈ SplitWeightOneHoms A V, T.IsSplitFormOfHom V w 0 → ∀ v ∈ T.D ⊓ V, w v = 0
def FixedElementsStatement : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A), T.Tower → T.HasOpenTowerGroup →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ N ≤ T.D ∧ ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
      V ≤ N → ∀ z : T.KK, z ∈ T.M V ↔ z ∈ T.SplitFormRatioField V
def LevelStatement : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra (Qb p) Ω] (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)) (g : Fin m → T.KK),
    IsOpen (V : Set X.F) → V ≤ T.D → (∀ z : T.KK, z ∈ T.M V ↔ z ∈ T.SplitFormRatioField V) → Spn A V w →
    AlgebraicIndependent (Qb p) θ → Y.card + 2 ≤ 2 * gV X V → (∀ j : Fin m, T.IsSplitFormOfHom V (w j) (g j)) →
    (∀ io : T.KK →ₐ[Qb p] Ω, g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j) →
    FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) = gV X V ∧ Y.Nonempty ∧
      ∀ y ∈ Y, ∃ (io : T.KK →ₐ[Qb p] Ω) (la : Ω), la ≠ 0 ∧ ∀ j : Fin m, io (g j) = la * y j
def CurveUniqueness : Prop := ∀ (X : Base p) (A : Arith X), Pts A → OpenTowersSameCurves₂ A
def RiemannHurwitzFormula : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) : ℤ) - 1 = (T.D ⊓ V).relIndex T.D * ((FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) : ℤ) - 1)
def FullTowerIsCurveTower : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    T.E = ⊤ → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g → IsCurve1 p A.ρ1 (nil X.F) X.g

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
