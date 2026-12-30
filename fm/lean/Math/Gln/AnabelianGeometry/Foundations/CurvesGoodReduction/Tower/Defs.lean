import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.LimitHypotheses

noncomputable section

namespace PadicSections
namespace V

variable (L FL F E : Type) [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E]

structure TowHyp : Prop where
  funField : B.IsFunField L FL
  agree : ∀ c : L, algebraMap FL F (algebraMap L FL c) =
    algebraMap (AlgebraicClosure L) F (algebraMap L (AlgebraicClosure L) c)
  gen : IntermediateField.adjoin (AlgebraicClosure L) (Set.range (algebraMap FL F)) = ⊤
  disj : ∀ (n : ℕ) (a : Fin n → FL), LinearIndependent L a →
    LinearIndependent (AlgebraicClosure L) (fun i => algebraMap FL F (a i))
  closedE : IsAlgClosed E
  alg : Algebra.IsAlgebraic F E

abbrev TowerField₂ (p : ℕ) : IntermediateField F E := K.S3M (AlgebraicClosure L) F E p

abbrev TowGrp (p : ℕ) : Type := K.MaximalProPGaloisGroup (AlgebraicClosure L) F E p

variable {L FL F E}

def TowIn (p : ℕ) (a : FL) : TowerField₂ L F E p :=
  algebraMap F (TowerField₂ L F E p) (algebraMap FL F a)

def ConstantInTowerField (p : ℕ) (c : AlgebraicClosure L) : TowerField₂ L F E p :=
  algebraMap F (TowerField₂ L F E p) (algebraMap (AlgebraicClosure L) F c)

def TowLifts (p : ℕ) (τ : AlgebraicClosure L ≃+* AlgebraicClosure L)
    (s : TowerField₂ L F E p ≃+* TowerField₂ L F E p) : Prop :=
  (∀ c, s (ConstantInTowerField (F := F) (E := E) p c) = ConstantInTowerField (F := F) (E := E) p (τ c)) ∧ ∀ a : FL, s (TowIn p a) = TowIn p a

def TowIsSec (p : ℕ) (s : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p))
    (W : ValuationSubring (TowerField₂ L F E p)) : Prop :=
  ∀ γ : B.AbsGaloisGroup L, TowLifts (FL := FL) p γ.toRingEquiv (s γ) ∧ K.S3Fixes (s γ) W

def TowOver (p : ℕ) (V : B.HPlace L FL) (W : ValuationSubring (TowerField₂ L F E p)) : Prop :=
  ∀ a : FL, TowIn (F := F) (E := E) p a ∈ W ↔ a ∈ V.1

end V
end PadicSections
