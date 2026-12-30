import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

def ConstantPlacesFixed : Prop :=
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om] (F : Type) [Field F] [Algebra Om F] [Algebra K F]
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F),
      SetDat k K Om F s Q act eta xP cP →
    IsFunField Om F ∧ Function.Injective cP ∧
      (∀ σ P, HPlace.push (act σ) (cP P) = cP P) ∧
      (∀ σ, HPlace.push (act σ) eta = eta ∧ HPlace.push (act σ) xP = xP) ∧
      eta ≠ xP ∧ (∀ P, eta ≠ cP P ∧ xP ≠ cP P) ∧
      (∀ (f : K) (D : HDiv k K), f ≠ 0 → IsDivOf k K f D →
        IsDivOf Om F (algebraMap K F f) (conDiv cP D)) ∧
      (∀ (f : K) (D : HDiv k K) (z : k), IsValueOnDivisor f D z →
        IsValueOnDivisor (algebraMap K F f) (conDiv cP D) (algebraMap K Om (algebraMap k K z))) ∧
      (∀ D : HDiv k K, conDiv cP D ∈ Prin Om F → D ∈ Prin k K) ∧
      ∀ n : ℕ, 1 ≤ n → (n : k) ≠ 0 →
        (∀ y : PicardZero Om F, n • y = 0 → ∃ (D : DegreeZeroDivisors k K) (D' : DegreeZeroDivisors Om F),
          (D' : HDiv Om F) = conDiv cP (D : HDiv k K) ∧ (QuotientAddGroup.mk D' : PicardZero Om F) = y)

def TranslationDataOfWeilPairingConst : Prop :=
  PairingPerfectCharZeroOrAlgOverFinite → ConstantPlacesFixed → (ConstantPlacesFixed → DivisorExistence) → (ConstantPlacesFixed → AdditiveTranslationCocycle) → (ConstantPlacesFixed → WeilPairingKummerIdentity) →
    (ConstantPlacesFixed → HilbertNinetyTrivialization) → (ConstantPlacesFixed → KummerElementValuation) → WeilPairingTranslationData

theorem traceFormulaModPrimePower_of_gluing (hEnd : TraceFormulaFromWeilPairing) (hSG : TranslationDataOfWeilPairingConst) (h0 : UnramifiedCoverNorm.KummerPairing) (hC : ConstantPlacesFixed)
    (h3 : WeilPairingTraceIdentity) (hE : ConstantPlacesFixed → DivisorExistence) (h4a : ConstantPlacesFixed → AdditiveTranslationCocycle) (h4b : ConstantPlacesFixed → WeilPairingKummerIdentity)
    (h4c : ConstantPlacesFixed → HilbertNinetyTrivialization) (h5 : ConstantPlacesFixed → KummerElementValuation) (hP : WeilPairingExists₂.{0}) (hPf : PairingPerfectCharZeroOrAlgOverFinite)
    (hDP : DegreePullback) : FrobeniusTraceFormula.TraceFormulaModPrimePower :=
  hEnd h0 h3 (hSG hPf hC hE h4a h4b h4c h5) hP hDP

end FrobeniusTraceConstantExtension
end G
end PadicSections
