import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi

noncomputable section

namespace PadicSections
namespace G
namespace WittFunctionFieldModel

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ)

abbrev ConstructionWittRing : Type := TeichmullerWittSubring k om q

abbrev WittLevelRing (κ : ℕ) : Type := PowerQuotientRing (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ

def tk (a : k) : ConstructionWittRing om q :=
  if h : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om q then ⟨_, h⟩ else 0

def coefficientwiseWittLift (κ : ℕ) (P : k[X]) : (WittLevelRing om q κ)[X] :=
  P.sum (fun n c => monomial n (Ideal.Quotient.mk _ (tk om q c)))

def TeichmullerLiftedPoints (κ : ℕ) (Fs : Finset k) : Finset (WittLevelRing om q κ) :=
  Fs.image (fun a => Ideal.Quotient.mk _ (tk om q a))

abbrev A0k (κ : ℕ) (Fs : Finset k) : Type := A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)

def LevelPolynomialLift (κ : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k)) : (A0k om q κ Fs)[X] :=
  Fb.sum (fun n c => monomial n (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (coefficientwiseWittLift om q κ c)))

abbrev LevelAdjoinRootRing (κ : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k)) : Type :=
  AdjoinRoot (LevelPolynomialLift om q κ Fs Fb)

variable (κ : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k))

def yk : LevelAdjoinRootRing om q κ Fs Fb := AdjoinRoot.of _ (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs))

def levelAdjoinedRoot : LevelAdjoinRootRing om q κ Fs Fb := AdjoinRoot.root _

def Eik : LevelAdjoinRootRing om q κ Fs Fb :=
  AdjoinRoot.of _ (IsLocalization.Away.invSelf
    (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X]))

def hk (P : MvPolynomial (Fin 3) k) : LevelAdjoinRootRing om q κ Fs Fb :=
  ∑ s ∈ P.support, algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) (Ideal.Quotient.mk _ (tk om q (P.coeff s))) *
    (yk om q κ Fs Fb ^ s 0 * Eik om q κ Fs Fb ^ s 1 * levelAdjoinedRoot om q κ Fs Fb ^ s 2)

def LevelAlgebraFiltration (m : ℕ) : Submodule (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) :=
  Submodule.span (WittLevelRing om q κ) (Set.image2 (fun c (l : ℕ) => AdjoinRoot.of _ c * levelAdjoinedRoot om q κ Fs Fb ^ l)
    (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) m : Set (A0k om q κ Fs)) (Set.Iio Fb.natDegree))

def IsFrobeniusLift (si : LevelAdjoinRootRing om q κ Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb) : Prop :=
  (∀ c, si (algebraMap (WittLevelRing om q κ) _ c) = algebraMap (WittLevelRing om q κ) _ c) ∧
  si (yk om q κ Fs Fb) = yk om q κ Fs Fb ^ q ∧
  ∃ b, si (levelAdjoinedRoot om q κ Fs Fb) - levelAdjoinedRoot om q κ Fs Fb ^ q = (p : LevelAdjoinRootRing om q κ Fs Fb) * b

def RedSpec (r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb) : Prop :=
  (∀ c, r (algebraMap (WittLevelRing om q (κ + 1)) _ c) = algebraMap (WittLevelRing om q κ) _ (TruncatedWittModel.red _ _ κ c)) ∧
  r (yk om q (κ + 1) Fs Fb) = yk om q κ Fs Fb ∧ r (levelAdjoinedRoot om q (κ + 1) Fs Fb) = levelAdjoinedRoot om q κ Fs Fb

variable {q κ Fs Fb}

open Function in
def Facts (q : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k)) : Prop :=
  (∀ κ, ∃ si : LevelAdjoinRootRing om q κ Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb, IsFrobeniusLift om q κ Fs Fb si ∧
    Bijective (fun b : Fin q → LevelAdjoinRootRing om q κ Fs Fb => ∑ i, si (b i) * yk om q κ Fs Fb ^ (i : ℕ))) ∧
  ∀ κ, ∃ r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb, RedSpec om q κ Fs Fb r

variable [NeZero q]

def LevelFrobeniusLiftData (hf : Facts om q Fs Fb) (κ : ℕ) : PsiSemilinearData.Dat (LevelAdjoinRootRing om q κ Fs Fb) q :=
  ⟨Classical.choose (hf.1 κ), yk om q κ Fs Fb, (Classical.choose_spec (hf.1 κ)).2⟩

omit [NeZero q] in
theorem Dk_si_algebraMap (hf : Facts om q Fs Fb) (κ : ℕ) (c : WittLevelRing om q κ) :
    (LevelFrobeniusLiftData om hf κ).si (algebraMap (WittLevelRing om q κ) _ c) = algebraMap (WittLevelRing om q κ) _ c :=
  (Classical.choose_spec (hf.1 κ)).1.1 c

def PsiMultiplicationOperator (hf : Facts om q Fs Fb) (κ : ℕ) (H : LevelAdjoinRootRing om q κ Fs Fb) :
    Module.End (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) where
  toFun a := PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ) (H * a)
  map_add' a b := by
    rw [mul_add]
    exact (PadicSections.G.SemilinearSection.semi_holds _ q (LevelFrobeniusLiftData om hf κ) (H * a) (H * b) 0).1
  map_smul' c a := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    rw [mul_left_comm]
    conv_lhs => rw [← Dk_si_algebraMap om hf κ c]
    exact (PadicSections.G.SemilinearSection.semi_holds _ q (LevelFrobeniusLiftData om hf κ) (H * a) 0 _).2

def Psk (hf : Facts om q Fs Fb) (κ : ℕ) : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+ LevelAdjoinRootRing om q κ Fs Fb where
  toFun a := Classical.choose (hf.2 κ) (PsiSemilinearData.psi (LevelFrobeniusLiftData om hf (κ + 1)) a)
  map_zero' := by
    have h := (PadicSections.G.SemilinearSection.semi_holds _ q (LevelFrobeniusLiftData om hf (κ + 1)) 0 0 0).1
    rw [add_zero] at h
    have h0 : PsiSemilinearData.psi (LevelFrobeniusLiftData om hf (κ + 1)) 0 = 0 := by simpa using h
    rw [h0, map_zero]
  map_add' a b := by
    rw [(PadicSections.G.SemilinearSection.semi_holds _ q (LevelFrobeniusLiftData om hf (κ + 1)) a b 0).1, map_add]

end WittFunctionFieldModel
end G
end PadicSections
