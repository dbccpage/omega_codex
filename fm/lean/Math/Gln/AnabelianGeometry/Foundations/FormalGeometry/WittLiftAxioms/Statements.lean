import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfAxPl

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

def SiH : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p)
    (q : ℕ) [NeZero q], q = Nat.card k → ∀ (Fs : Finset k) (Fb : Polynomial (Polynomial k))
    (hf : Facts om q Fs Fb) (κ : ℕ) (P : MvPolynomial (Fin 3) k),
    (LevelFrobeniusLiftData om hf κ).si (hk om q κ Fs Fb P ^ (q ^ (κ - 1))) = (hk om q κ Fs Fb P ^ (q ^ (κ - 1))) ^ q

def ReductionFixesLifts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (om : TeichmullerMapData k p) (q : ℕ)
    (Fs : Finset k) (Fb : Polynomial (Polynomial k)) (κ : ℕ)
    (r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb), RedSpec om q κ Fs Fb r →
    ∀ P : MvPolynomial (Fin 3) k, r (hk om q (κ + 1) Fs Fb P) = hk om q κ Fs Fb P

def RedSurj : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (om : TeichmullerMapData k p) (q : ℕ)
    (Fs : Finset k) (Fb : Polynomial (Polynomial k)) (κ : ℕ)
    (r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb), RedSpec om q κ Fs Fb r →
    Function.Surjective r

def RedFilt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p)
    (q : ℕ), q = Nat.card k → ∀ (Fs : Finset k) (Fb : Polynomial (Polynomial k)), Fb.Monic →
    ∀ (κ : ℕ) (r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb), RedSpec om q κ Fs Fb r →
    (∀ a, r a = 0 ↔ ∃ b, a = algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb)
        (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ (κ + 1)}) ((p : ConstructionWittRing om q) ^ κ)) * b) ∧
    (∀ m, (LevelAlgebraFiltration om q (κ + 1) Fs Fb m).toAddSubgroup.map r.toAddMonoidHom = (LevelAlgebraFiltration om q κ Fs Fb m).toAddSubgroup) ∧
    (∀ m, ∀ a ∈ LevelAlgebraFiltration om q (κ + 1) Fs Fb m, r a = 0 → ∃ b ∈ LevelAlgebraFiltration om q (κ + 1) Fs Fb m,
        a = algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb)
          (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ (κ + 1)}) ((p : ConstructionWittRing om q) ^ κ)) * b)

def FreeSummandFiltration : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p)
    (q : ℕ), q = Nat.card k → ∀ (Fs : Finset k) (Fb : Polynomial (Polynomial k)), Fb.Monic → ∀ κ : ℕ,
    (∀ m, LevelAlgebraFiltration om q κ Fs Fb m ≤ LevelAlgebraFiltration om q κ Fs Fb (m + 1)) ∧ (∀ a : LevelAdjoinRootRing om q κ Fs Fb, ∃ m, a ∈ LevelAlgebraFiltration om q κ Fs Fb m) ∧
    (∀ m, Module.Free (WittLevelRing om q κ) (LevelAlgebraFiltration om q κ Fs Fb m) ∧ Module.Finite (WittLevelRing om q κ) (LevelAlgebraFiltration om q κ Fs Fb m) ∧
      ∃ C : Submodule (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb), IsCompl (LevelAlgebraFiltration om q κ Fs Fb m) C)

def MulShiftsFiltration : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p)
    (q : ℕ), q = Nat.card k → ∀ (Fs : Finset k) (Fb : Polynomial (Polynomial k)), Fb.Monic →
    ∀ (κ : ℕ) (x : LevelAdjoinRootRing om q κ Fs Fb), ∃ c, ∀ m, ∀ a ∈ LevelAlgebraFiltration om q κ Fs Fb m, x * a ∈ LevelAlgebraFiltration om q κ Fs Fb (m + c)

def PsiContractsFiltration : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p)
    (q : ℕ) [NeZero q], q = Nat.card k → ∀ (Fs : Finset k) (Fb : Polynomial (Polynomial k)), Fb.Monic →
    (0 : k) ∉ Fs → ∀ (hf : Facts om q Fs Fb) (κ : ℕ),
    ∃ C, ∀ m, ∀ a ∈ LevelAlgebraFiltration om q κ Fs Fb m, PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ) a ∈ LevelAlgebraFiltration om q κ Fs Fb (m / q + C)

def EtK : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ (q : ℕ), q = Nat.card k → ∀ κ,
    IsUnit (aeval (levelAdjoinedRoot om q κ Fs Fb) (derivative (LevelPolynomialLift om q κ Fs Fb)))

def ReductionCommutesFrobeniusLift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p)
    (q : ℕ) [NeZero q], q = Nat.card k → ∀ (Fs : Finset k) (Fb : Polynomial (Polynomial k)), Fb.Monic →
    (∀ κ, IsUnit (aeval (levelAdjoinedRoot om q κ Fs Fb) (derivative (LevelPolynomialLift om q κ Fs Fb)))) →
    ∀ (hf : Facts om q Fs Fb) (κ : ℕ) (r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb),
    RedSpec om q κ Fs Fb r → ∀ a, r ((LevelFrobeniusLiftData om hf (κ + 1)).si a) = (LevelFrobeniusLiftData om hf κ).si (r a)

end GeoOfAxPl
end G
end PadicSections
