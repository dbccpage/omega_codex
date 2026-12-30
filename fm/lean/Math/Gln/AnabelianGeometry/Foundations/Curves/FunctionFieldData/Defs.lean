import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

structure FrobeniusLevelData where
  Wk : Type
  [ring : CommRing Wk]
  [loc : IsLocalRing Wk]
  [nz : NeZero (Nat.card (IsLocalRing.ResidueField Wk))]
  pk : Wk
  κ : ℕ
  p : ℕ
  b : ℕ
  A : Type
  [ringA : CommRing A]
  [alg : Algebra Wk A]
  Dt : PsiSemilinearData.Dat A (Nat.card (IsLocalRing.ResidueField Wk))
  K : Type
  [fld : Field K]
  [algK : Algebra (IsLocalRing.ResidueField Wk) K]
  red : A →+* K
  D0 : Polynomial Wk
  act : (K ≃ₐ[IntermediateField.adjoin (IsLocalRing.ResidueField Wk) {red Dt.y}] K) →* (A ≃ₐ[Wk] A)
  t : ℕ
  h : Fin t → Aˣ
  ist : Fin t

attribute [instance] FrobeniusLevelData.ring FrobeniusLevelData.loc FrobeniusLevelData.nz FrobeniusLevelData.ringA FrobeniusLevelData.alg FrobeniusLevelData.fld FrobeniusLevelData.algK

namespace FrobeniusLevelData
variable (X : FrobeniusLevelData)

abbrev k : Type := IsLocalRing.ResidueField X.Wk
abbrev q : ℕ := Nat.card X.k
abbrev K0 : IntermediateField X.k X.K := IntermediateField.adjoin X.k {X.red X.Dt.y}
abbrev LevelGaloisGroup : Type := X.K ≃ₐ[X.K0] X.K
def pA : Ideal X.A := Ideal.span {algebraMap X.Wk X.A X.pk}
def yD : X.K := X.red X.Dt.y * X.red ((X.D0.map (algebraMap X.Wk X.A)).eval X.Dt.y)
def hb (i : Fin X.t) : X.K := X.red (X.h i)
def H (i : Fin X.t) : X.A := (X.h i : X.A) ^ (X.q ^ (X.κ - 1))
def hpow (x : Fin X.t → ℕ) : X.K := ∏ i, X.hb i ^ x i

def IsFrobeniusLevelData : Prop :=
  1 ≤ X.κ ∧ IsLocalRing.maximalIdeal X.Wk = Ideal.span {X.pk} ∧ X.pk ^ X.κ = 0 ∧ Finite X.k ∧
  CharP X.k X.p ∧ X.p.Prime ∧
  (∀ (i : ℕ) (a : X.A), X.pk ^ i • a = 0 → ∃ c : X.A, a = X.pk ^ (X.κ - i) • c) ∧
  IsUnit X.Dt.y ∧ (∀ c : X.Wk, X.Dt.si (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c) ∧
  X.Dt.si X.Dt.y = X.Dt.y ^ X.q ∧ (∀ a, X.Dt.si a - a ^ X.q ∈ X.pA) ∧
  (∀ c : X.Wk, X.red (algebraMap X.Wk X.A c) =
    algebraMap X.k X.K (IsLocalRing.residue X.Wk c)) ∧
  RingHom.ker X.red = X.pA ∧ FiniteDimensional X.K0 X.K ∧ IsGalois X.K0 X.K ∧
  B.IsFunField X.k X.K ∧ X.D0.Monic ∧ IsUnit (X.D0.coeff 0) ∧
  Set.range X.red = {z | ∃ o ∈ integralClosure (Algebra.adjoin X.k {X.red X.Dt.y}) X.K, ∃ m : ℕ,
    z = (o : X.K) / X.yD ^ m} ∧
  (∀ de : X.LevelGaloisGroup, X.act de X.Dt.y = X.Dt.y ∧ (∀ a, X.act de (X.Dt.si a) = X.Dt.si (X.act de a)) ∧
    ∀ a, X.red (X.act de a) = de (X.red a)) ∧
  (X.h X.ist : X.A) = X.Dt.y ^ (X.p ^ X.b) ∧
  ∀ v : ValuationSubring X.K, v ≠ ⊤ → X.red X.Dt.y ∈ v →
    v.valuation (X.red ((X.D0.map (algebraMap X.Wk X.A)).eval X.Dt.y)) < 1 →
    Nat.card (IsLocalRing.ResidueField v) = X.q

def DeP : Set X.LevelGaloisGroup := {de | ∀ i, ∃ c : X.k, de (X.hb i) = algebraMap X.k X.K c * X.hb i}

def Cusp (v : ValuationSubring X.K) : Prop :=
  v ≠ ⊤ ∧ X.red X.Dt.y ∈ v ∧ v.valuation X.yD < 1 ∧ ∃ i, X.hb i ∉ v ∨ (X.hb i)⁻¹ ∉ v

def ThetaOperator₂ (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (a : X.A) : X.A :=
  (PsiSemilinearData.psi X.Dt)^[n0] ((∏ j, X.H j ^ (Function.update x0 X.ist i) j) * a)

def Good (n0 : ℕ) (x0 : Fin X.t → ℕ) : Prop :=
  (∀ i, x0 i < X.q ^ n0) ∧ X.p ^ X.b * X.q ^ X.κ ∣ X.q ^ n0 ∧
  (∀ de ∈ X.DeP, de (X.hpow x0) = X.hpow x0) ∧
  (∀ de ∉ X.DeP, ∀ z : X.K, de (X.hpow x0) / X.hpow x0 ≠ z ^ (X.q ^ n0 - 1)) ∧
  (∀ v : ValuationSubring X.K, X.Cusp v →
    ∀ u : X.K, v.valuation (X.hpow x0 ^ (X.q - 1) / u ^ (X.q ^ n0 - 1)) ≠ 1) ∧
  x0 X.ist < X.q ^ n0 - 1

def LevelThetaFixedPoints (n0 : ℕ) (x0 : Fin X.t → ℕ) : Set X.A := {et | X.ThetaOperator₂ n0 x0 (x0 X.ist) et = et}

def NN (n0 : ℕ) (x0 : Fin X.t → ℕ) : Set X.A :=
  X.LevelThetaFixedPoints n0 x0 ∩ (Submodule.span X.Wk {z | ∃ et ∈ X.LevelThetaFixedPoints n0 x0, ∃ u u' : List (Fin X.t → ℕ),
    (∀ d ∈ u, ∀ j, d j < X.q) ∧ u.Perm u' ∧
    z = PsiSemilinearData.PsiWordAction X.Dt X.H u et - PsiSemilinearData.PsiWordAction X.Dt X.H u' et} : Set X.A)

def galoisSumAction {n : ℕ} (i : X.DeP → Fin n → X.Wk) (a : X.A) : Fin n → X.A :=
  fun c => ∑ᶠ de : X.DeP, X.act de a * algebraMap X.Wk X.A (i de c)

def NzP (D : Polynomial X.Wk) : Prop := ∃ j, IsUnit (D.coeff j)

def EvalAtCoordinate (D : Polynomial X.Wk) : X.A := (D.map (algebraMap X.Wk X.A)).eval X.Dt.y

def LevelSubmoduleStatement : Prop :=
  ∀ X : FrobeniusLevelData, X.IsFrobeniusLevelData → ∀ n0 x0, X.Good n0 x0 → ∀ n : ℕ, 1 ≤ n →
  ∀ E' : Submodule X.Wk (Fin n → X.A), (∀ m ∈ E', ∀ c, m c ∈ X.LevelThetaFixedPoints n0 x0) →
    (∀ l : List ℕ, (∀ i ∈ l, i < X.q ^ n0) → ∀ m ∈ E',
      (fun c => X.ThetaOperator₂ n0 x0 (x0 X.ist) (l.foldr (fun i a => X.ThetaOperator₂ n0 x0 i a) (m c))) ∈ E') →
  ∃ Is : Set (X.DeP → Fin n → X.Wk),
    (∀ i ∈ Is, ∀ et ∈ X.NN n0 x0, X.galoisSumAction i et ∈ E') ∧
    ∀ m ∈ E', ∃ D : Polynomial X.Wk, X.NzP D ∧
      (fun c => X.EvalAtCoordinate D * m c) ∈ AddSubmonoid.closure {z | ∃ i ∈ Is, ∃ a, z = X.galoisSumAction i a}

def StableSubmoduleGeneration : Prop :=
  ∀ X : FrobeniusLevelData, X.IsFrobeniusLevelData → ∀ n0 x0, X.Good n0 x0 → ∀ n : ℕ, 1 ≤ n →
  ∀ M : Submodule X.Wk (Fin n → X.A), (∀ m ∈ M, (fun c => X.Dt.y * m c) ∈ M) →
    (∀ m ∈ M, (fun c => X.ThetaOperator₂ n0 x0 0 (m c)) ∈ M) →
    ∀ m ∈ M, ∃ D : Polynomial X.Wk, X.NzP D ∧
      (fun c => X.EvalAtCoordinate D * m c) ∈ AddSubmonoid.closure {z | ∃ i : X.DeP → Fin n → X.Wk,
        (∀ a, ∃ D' : Polynomial X.Wk, X.NzP D' ∧ (fun c => X.EvalAtCoordinate D' * X.galoisSumAction i a c) ∈ M) ∧
        ∃ a, z = X.galoisSumAction i a}

def FiniteThetaAbsorption : Prop :=
  ∀ X : FrobeniusLevelData, X.IsFrobeniusLevelData → ∀ n0 x0, X.Good n0 x0 → ∃ La : Finset X.A, ∀ D : Polynomial X.Wk, X.NzP D →
    X.NN n0 x0 ⊆ (Submodule.span X.Wk {z | ∃ (N j : ℕ) (l : X.A), l ∈ La ∧
      z = (X.ThetaOperator₂ n0 x0 0)^[N] (X.EvalAtCoordinate D * X.Dt.y ^ j * l)} : Set X.A)

end FrobeniusLevelData
end Hzk
end G
end PadicSections
