import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerActions.FourPuncturedLineMovingCusp
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.AlmostEverywhere
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact l.Prime]

section R1Defs
open RationalSubfieldSection

def IsContinuousFiniteCoefficient (X : Cv K) (ρ : X.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)) : Prop :=
  (∀ i k, Continuous fun g => (ρ g).val i k) ∧
    ∃ L : IntermediateField ℚ_[l] (EllAdicAlgClosure l), FiniteDimensional ℚ_[l] L ∧ ∀ g i k, (ρ g).val i k ∈ L
def RankTwoUnramifiedOffCusps (X : Cv K) (ρ : X.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)) : Prop :=
  ∀ w, Gd X.F X.S w → ∀ g : X.G, HE.InertAt g.1 w → ρ g = 1
def RankTwoFrobeniusTrace (Y : Cv K) (y : HE.Cl K) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (N x₁ x₂ : ℕ)
    (ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)) : Prop :=
  ∀ w (g : Y.G) (n : ℕ) (y₀ : kF (K := K) p), Gd Y.F Y.S w → HE.Fr p g.1 w n → w.valuation (y - (y₀ : HE.Cl K)) < 1 →
    (ρ g).val.trace = -∑ᶠ z ∈ {z : kF (K := K) p | z ^ p ^ n = z}, θ (z ^ x₁ * ((z - 1) / (z - y₀)) ^ x₂) ^ ((p ^ n - 1) / N)
def RankTwoFrobeniusDeterminant (Y : Cv K) (y : HE.Cl K) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (N x₁ x₂ : ℕ)
    (ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)) : Prop :=
  ∀ w (g : Y.G) (n : ℕ) (y₀ : kF (K := K) p), Gd Y.F Y.S w → HE.Fr p g.1 w n → w.valuation (y - (y₀ : HE.Cl K)) < 1 →
    (ρ g).val.det = (p : EllAdicAlgClosure l) ^ n * θ (y₀ ^ x₁ / y₀ ^ x₂) ^ ((p ^ n - 1) / N)
def GoodFrobeniusElementsDense (X : Cv K) : Prop :=
  ∀ U : Set (HE.GK K), IsOpen U → (∃ g ∈ U, g ∈ X.G) → ∃ g ∈ U, g ∈ X.G ∧ ∃ w n, Gd X.F X.S w ∧ HE.Fr p g w n

abbrev R1T (S : Fin 4 → HPlace (HE.Cl K) (Lr K)) : Type := twT (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range S)
def R1c {S : Fin 4 → HPlace (HE.Cl K) (Lr K)} (c : HE.Cl K) : R1T l S := algebraMap (Lr K) (R1T l S) (RatFunc.C c)
def R1z {S : Fin 4 → HPlace (HE.Cl K) (Lr K)} : R1T l S := algebraMap (Lr K) (R1T l S) RatFunc.X

structure FourCuspKummerTowerData (Y : Cv K) where
  S : Fin 4 → HPlace (HE.Cl K) (Lr K)
  s : Y.G → (R1T l S ≃+* R1T l S)
  α : R1T l S
  β : R1T l S

def IsFourCuspKummerTower (Y : Cv K) (y : HE.Cl K) (N : ℕ) (D : FourCuspKummerTowerData l Y) : Prop :=
  (∀ i, HR.OverPt (a4 y i) (D.S i)) ∧
  (∀ (g : Y.G) (c : HE.Cl K), D.s g (R1c l c) = R1c l (g.1 c)) ∧ (∀ g : Y.G, D.s g (R1z l) = R1z l) ∧
  D.α ^ N = R1z l ∧ D.β ^ N = algebraMap (Lr K) (R1T l D.S) ((RatFunc.X - 1) / (RatFunc.X - RatFunc.C y)) ∧
  (∀ g : Y.G, D.s g D.α = D.α ∧ D.s g D.β = D.β) ∧
  (∀ T : Finset (R1T l D.S), ∃ U : Set Y.G, IsOpen U ∧ (1 : Y.G) ∈ U ∧ ∀ g ∈ U,
    ∃ d : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range D.S), d D.α = D.α ∧ d D.β = D.β ∧ ∀ t ∈ T, D.s g t = d t) ∧
  ∀ g h : Y.G, ∃ d : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range D.S),
    d D.α = D.α ∧ d D.β = D.β ∧ ∀ t, D.s (g * h) t = D.s g (D.s h (d t))

end R1Defs

section R1Defs2
open RationalSubfieldSection

def CharacterRankOneRepresentation {G : Type} [Group G] {O : Type} [CommRing O] (χ : G →* Oˣ) : Representation O G O where
  toFun g := (χ g : O) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

def ContinuousOneCoboundaries {O : Type} [CommRing O] {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {S : Set (HPlace k L)} (ρ' : Representation O (towerGaloisGroup₂ k L A l S) O) : Submodule O (CurveTraceFormula.Z1 ρ') :=
  Submodule.span O {z | ∃ f : Module.Dual O O, ∀ d, z.1 d = CurveTraceFormula.dualRep ρ' d f - f}

def R1H (Y : Cv K) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (x₁ x₂ : ℕ) (D : FourCuspKummerTowerData l Y)
    (ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)) : Prop :=
  ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : Algebra ℤ_[l] O)
    (_ : Module.Finite ℤ_[l] O) (ι : O →+* EllAdicAlgClosure l) (χ : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range D.S) →* Oˣ),
    Function.Injective ι ∧
    (∀ d (ζ₁ ζ₂ : kF (K := K) p), d D.α = R1c l (ζ₁ : HE.Cl K) * D.α → d D.β = R1c l (ζ₂ : HE.Cl K) * D.β →
      ι (χ d : O) * (θ ζ₁ ^ x₁ * θ ζ₂ ^ x₂) = 1) ∧
    ∃ (A : Y.G → Module.End O (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)))
      (e : (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)) →ₗ[O] (Fin 2 → O)) (κ : Y.G → EllAdicAlgClosure l),
      Function.Surjective e ∧ LinearMap.ker e = Submodule.torsion O _ ∧
      (∀ g z, ∃ z' : CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ), A g (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' ∧
          ∀ d d', twIsConj (D.s g) d d' → z'.1 d' = z.1 d) ∧
      (∀ w (g : Y.G) n, Gd Y.F Y.S w → HE.Fr p g.1 w n → κ g = (p : EllAdicAlgClosure l) ^ n) ∧
      ∀ g v, (ρ g).val.mulVec (fun i => ι (e v i)) = κ g • fun i => ι (e (A g v) i)

def FourCuspLineGoodReduction {Y : Cv K} (D : FourCuspKummerTowerData l Y) (w : ValuationSubring (HE.Cl K)) : Prop :=
  IsClosedEquicharRankOneValuedField (HE.Cl K) w ∧ HR.IsHyperbolicCurveData (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) 0 D.S ∧
  ∃ R : GoodReductionWithPlaces (HE.Cl K) w (Lr K) (RatFunc (IsLocalRing.ResidueField w)) (Set.range D.S), R.Gr.genus = 0 ∧
    TowerReductionStatements.GaussL w (RatFunc.X : Lr K) R.Gr.A ∧ R.Gr.red (RatFunc.X : Lr K) = RatFunc.X

end R1Defs2

end AffineCurveCorrespondences
end G
end PadicSections
