import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCountStatements
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

abbrev EllAdicAlgClosure (l : ℕ) [Fact l.Prime] : Type := PadicAlgCl l

def qw {C : Type} [Field C] (w : ValuationSubring (HE.Cl C)) : ℕ :=
  Nat.card (IsLocalRing.ResidueField (HE.below w))

def InPowMulIntegralClosure (l : ℕ) [Fact l.Prime] (k : ℕ) {E : Type} [Field E] [Algebra ℚ_[l] E] (x : E) : Prop :=
  ∃ f : Polynomial ℤ_[l], f.Monic ∧
    (f.map ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom)).eval (x / (l : E) ^ k) = 0

def OrdAt (l : ℕ) [Fact l.Prime] (v : Valuation (EllAdicAlgClosure l) NNReal) {C E : Type} [Field C] [Field E]
    [Algebra ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (w : ValuationSubring (HE.Cl C)) : Prop :=
  ∀ g, HE.FrobAt g w → v (j (HE.tau W g) * (qw w : EllAdicAlgClosure l)) = 1

def TauEqFourOnGeometricPart (p : ℕ) {C E : Type} [Field C] [Field E]
    (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  ∀ g ∈ HE.barPart (K := C) p ⊤, HE.tau W g = 4

def IsUnramifiedOneModCube (l : ℕ) [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  HE.Unram W ∧
    ∀ g i j, InPowMulIntegralClosure l 3 ((W g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)

def FiniteNonordinaryOfExistsOrdinary : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ∀ v : Valuation (EllAdicAlgClosure l) NNReal,
    v (p : EllAdicAlgClosure l) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W →
    (∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ OrdAt l v j W w) →
    {s : ValuationSubring K | s ≠ ⊤ ∧
      ∃ w : ValuationSubring (HE.Cl K), HE.below w = s ∧ ¬ OrdAt l v j W w}.Finite

def ExistsNonordinaryPlace : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ∀ v : Valuation (EllAdicAlgClosure l) NNReal,
    v (p : EllAdicAlgClosure l) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W → ¬ TauEqFourOnGeometricPart p W →
    ∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ ¬ OrdAt l v j W w

def NonOrdinaryPlaceCoverAt (l p : ℕ) [Fact l.Prime] : Prop :=
  ∀ v : Valuation (EllAdicAlgClosure l) NNReal, v (p : EllAdicAlgClosure l) < 1 →
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p) (C : Type) (_ : Field C)
    (_ : Algebra (RatFunc F) C), FiniteDimensional (RatFunc F) C ∧ IsGalois (RatFunc F) C ∧
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E) (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (V : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l V ∧
    ∀ w : ValuationSubring (HE.Cl C), w ≠ ⊤ →
      (w.valuation (algebraMap (RatFunc F) (HE.Cl C) RatFunc.X) < 1 → ¬ OrdAt l v j V w) ∧
      (1 < w.valuation (algebraMap (RatFunc F) (HE.Cl C) RatFunc.X) → OrdAt l v j V w)

def OrdinaryIffOfPowEq : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (v : Valuation (EllAdicAlgClosure l) NNReal) (E : Type) [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (x y : Matrix.GeneralLinearGroup (Fin 2) E) (qx qy a b : ℕ),
    1 ≤ a → 1 ≤ b → x ^ a = y ^ b → qx ^ a = qy ^ b → v (qx : EllAdicAlgClosure l) < 1 →
    (v (j (TraceSqDivDet x) * (qx : EllAdicAlgClosure l)) = 1 ↔ v (j (TraceSqDivDet y) * (qy : EllAdicAlgClosure l)) = 1)

def V0 : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → ∃ v : Valuation (EllAdicAlgClosure l) NNReal, v (p : EllAdicAlgClosure l) < 1

def FinitenessOfNonOrdinaryCoverAt : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → (∀ _ : Fact l.Prime, NonOrdinaryPlaceCoverAt l p) →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ w, (InertialPairPointsOver p th w).Finite

end FunctionFieldLFunctionRoots
end G
end PadicSections
