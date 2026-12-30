import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.CoverAndWildPlace
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.PrimitiveModuleWeilPairing
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.DiscParameters
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.AlgebraicClosureStatements

noncomputable section

namespace PadicSections
namespace H

open PadicSections.B

structure KummerCoverData where
  k : Type
  [fk : Field k]
  [nk : NumberField k]
  FZk : Type
  [fZk : Field FZk]
  FYk : Type
  [fYk : Field FYk]
  FY : Type
  [fY : Field FY]
  [aZk : Algebra k FZk]
  [aZY : Algebra FZk FYk]
  [aYk : Algebra k FYk]
  [aY : Algebra (AlgebraicClosure k) FY]
  [aYY : Algebra FYk FY]
  act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY
  δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY
  fk0 : FZk
  yk : FYk
  xs : ℕ → HPlace k FZk
  pts : ℕ → HPlace k FYk

attribute [instance] KummerCoverData.fk KummerCoverData.nk KummerCoverData.fZk KummerCoverData.fYk KummerCoverData.fY KummerCoverData.aZk KummerCoverData.aZY KummerCoverData.aYk KummerCoverData.aY KummerCoverData.aYY


def KummerCoverData.Glob (p q m : ℕ) (Y : KummerCoverData) : Prop :=
  NumberFieldCoverData p Y.k Y.FYk Y.FY Y.act Y.δ q m Y.pts ∧
  (∀ c : Y.k, algebraMap Y.FZk Y.FYk (algebraMap Y.k Y.FZk c) = algebraMap Y.k Y.FYk c) ∧
  Y.yk ^ (q ^ m) = algebraMap Y.FZk Y.FYk Y.fk0 ∧
  IntermediateField.adjoin Y.FZk {Y.yk} = ⊤ ∧ Module.finrank Y.FZk Y.FYk = q ^ m ∧
  (∃ ζk : Y.k, IsPrimitiveRoot ζk (q ^ m) ∧
    Y.δ.σ (algebraMap Y.FYk Y.FY Y.yk) =
      algebraMap Y.FYk Y.FY (algebraMap Y.k Y.FYk ζk * Y.yk)) ∧
  (∀ a : Y.FZk, Y.δ.σ (algebraMap Y.FYk Y.FY (algebraMap Y.FZk Y.FYk a)) =
      algebraMap Y.FYk Y.FY (algebraMap Y.FZk Y.FYk a)) ∧
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (i : ℕ) (a : Y.FZk),
    algebraMap Y.FZk Y.FYk a ∈ (Y.pts i).1 ↔ a ∈ (Y.xs (φ i)).1

def KummerCoverData.FixDim (p q m gZ : ℕ) [Fact p.Prime] (Y : KummerCoverData) : Prop :=
  2 ≤ gZ ∧ IsGenus Y.k Y.FZk (gZ : ℤ) ∧
    ∀ (g : ℕ) (φ : TateMod (AlgebraicClosure Y.k) Y.FY p ≃+ (Fin g × Bool → ℤ_[p]))
      (ρ : AbsGaloisGroup Y.k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
      (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup Y.k →* ℤ_[p]ˣ),
      CutTate p g Y.k Y.FY Y.act Y.δ φ ρ Dt χ → ∀ m', m' ≤ m →
        Module.finrank (PadicAlgCl p)
          (LinearMap.ker (Matrix.toLin' (PadicAlgClMatrix Dt) ^ (q ^ m') - 1)) = (2 * gZ - 2) * q ^ m' + 2

def KummerCoverData.IsCompatibleWithWildCurveFrame {q : ℕ} [Fact q.Prime] (m : ℕ) (C : PadicSections.Y.WildCurveFrame q) (fm : C.FZ) (Y : KummerCoverData) :
    Prop :=
  ∃ (e : AlgebraicClosure Y.k ≃+* C.E) (jZ : C.FZ →+* Y.FY) (r : AbsGaloisGroup Y.k → C.Γ),
    (∀ c : C.E, jZ (algebraMap C.E C.FZ c) = algebraMap (AlgebraicClosure Y.k) Y.FY (e.symm c)) ∧
    (∀ a : Y.FZk, ∃ b : C.FZ, jZ b = algebraMap Y.FYk Y.FY (algebraMap Y.FZk Y.FYk a)) ∧
    (∃ c : Y.k, c ≠ 0 ∧ algebraMap Y.FYk Y.FY (algebraMap Y.FZk Y.FYk Y.fk0) =
      algebraMap (AlgebraicClosure Y.k) Y.FY (algebraMap Y.k (AlgebraicClosure Y.k) c) * jZ fm) ∧
    (letI : Algebra C.FZ Y.FY := jZ.toAlgebra
     IntermediateField.adjoin C.FZ {algebraMap Y.FYk Y.FY Y.yk} = ⊤ ∧
       Module.finrank C.FZ Y.FY = q ^ m) ∧
    (∀ (γ : AbsGaloisGroup Y.k) (z : AlgebraicClosure Y.k), e (γ z) = C.sE (r γ) (e z)) ∧
    (∀ (γ : AbsGaloisGroup Y.k) (a : C.FZ), (Y.act γ).σ (jZ a) = jZ ((C.act (r γ)).σ a)) ∧
    (∀ a : C.FZ, Y.δ.σ (jZ a) = jZ a) ∧
    (∀ (i : ℕ) (a : Y.FZk) (b : C.FZ), jZ b = algebraMap Y.FYk Y.FY (algebraMap Y.FZk Y.FYk a) →
      (a ∈ (Y.xs i).1 ↔ b ∈ (C.xs i).1)) ∧
    ∀ γ' : C.Γ, (C.act γ').σ fm = fm → (∀ z : C.E, z ^ (q ^ m) = 1 → C.sE γ' z = z) →
      ∃ γ : AbsGaloisGroup Y.k, C.sE (r γ) = C.sE γ'

def KummerCoverData.Good (p q m gZ : ℕ) [Fact p.Prime] (Y : KummerCoverData) : Prop :=
  Y.Glob p q m ∧ Y.FixDim p q m gZ

def KummerCoverOfChevalleyWeil : Prop :=
  ChevalleyWeilKummer →
  ∀ (q : ℕ) [Fact q.Prime] (C : PadicSections.Y.WildCurveFrame q), C.IsAdmissibleFrame₂ → C.HasDiscParameters →
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → q ≠ p → ∀ (m : ℕ), 1 ≤ m → ∀ fm : C.FZ, fm ≠ 0 →
    (∃ S : Finset C.E, ∀ γ : C.Γ, (∀ c ∈ S, C.sE γ c = c) → (C.act γ).σ fm = fm) →
    (∀ b : C.FZ, b ^ q ≠ fm) → OrderDivisibleEverywhere (K := C.E) (q ^ m) fm →
    (∃ (Op : ValuationSubring C.E) (Fbp : Type) (_ : Field Fbp)
      (_ : Algebra (IsLocalRing.ResidueField Op) Fbp) (Gp : V.GoodRed C.E Op C.FZ Fbp),
      Op.valuation (p : C.E) < 1 ∧ Gp.NoDefect ∧
      ∃ S : Finset C.E, ∀ γ : C.Γ, (∀ c ∈ S, C.sE γ c = c) →
        (∀ c : C.E, c ∈ Op ↔ C.sE γ c ∈ Op) → ∀ f : C.FZ, f ∈ Gp.A ↔ (C.act γ).σ f ∈ Gp.A) →
    ∃ Y : KummerCoverData, Y.Good p q m C.G.genus.toNat ∧ Y.IsCompatibleWithWildCurveFrame m C fm

theorem KummerCoverData.cutY0 {p q m gZ : ℕ} [Fact p.Prime] {Y : KummerCoverData} (h : Y.Good p q m gZ) :
    NumberFieldCoverData p Y.k Y.FYk Y.FY Y.act Y.δ q m Y.pts :=
  h.1.1

end H
end PadicSections
