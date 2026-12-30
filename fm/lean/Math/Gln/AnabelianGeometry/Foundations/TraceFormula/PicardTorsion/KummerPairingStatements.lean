import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Statement
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Basic
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

variable {k K : Type} [Field k] [Field K] [Algebra k K]

open Classical in
def iV (s : ConstantPreservingAut₃ k K) (Q : ℕ) (P0 P1 V : HPlace k K) : ℤ :=
  (if HPlace.push s V = V then 1 else 0) - (if V = P1 then 1 else 0) -
    (Q : ℤ) * (if HPlace.push s V = P0 then 1 else 0)

def KummerPairingData (n : ℕ) (Om : Type) [Field Om] [Algebra K Om] (ζ : k)
    (kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K n →+ ZMod n)) (F' : Type) [Field F'] [Algebra k F']
    [Algebra K F'] (j : F' →ₐ[K] Om) (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')) : Prop :=
  IsPrimitiveRoot ζ n ∧ (∀ σ (x : Pic0Tors k K n), IsKummerValue n ζ σ (x : PicardZero k K) (kp σ x)) ∧
    (∀ σ τ, kp (σ * τ) = kp σ + kp τ) ∧ Function.Surjective kp ∧
    (∀ σ, kp σ = 0 ↔ ∀ x : F', σ (j x) = j x) ∧
    IsFunField k F' ∧ Module.finrank K F' = Nat.card (Pic0Tors k K n) ∧
    (∀ σ (x : F'), σ (j x) = j (rs σ x)) ∧ Function.Surjective rs

end FrobeniusTraceConstantExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

def WeilPairingTraceIdentity : Prop :=
  ∀ (k K F' : Type) [Field k] [IsAlgClosed k] [Field K] [Field F'] [Algebra k K] [Algebra k F']
    [Algebra K F'] [IsScalarTower k K F'], IsAlgebraicOverFiniteField k → IsFunField k K → UnramifiedGaloisCover₂ k K F' →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] (ζ : k)
      (kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K (l ^ c) →+ ZMod (l ^ c))) (j : F' →ₐ[K] Om)
      (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')), KummerPairingData (l ^ c) Om ζ kp F' j rs →
    ∀ (e : PicardZero k K → PicardZero k K → k), IsWeilPairingOfLevel (l ^ c) e →
    ∀ (M : Type) [AddCommGroup M] [Module (ZMod (l ^ c)) M] (eM : M ≃+ Pic0Tors k K (l ^ c))
      (φ : M →ₗ[ZMod (l ^ c)] M) (T : (F' ≃ₐ[K] F') → Pic0Tors k K (l ^ c)),
      (∀ σ τ, T (σ * τ) = T σ + T τ) →
      (∀ (x : Pic0Tors k K (l ^ c)) σ,
        e (x : PicardZero k K) (T (rs σ) : PicardZero k K) = ζ ^ (kp σ (eM (φ (eM.symm x)))).val) →
    ∀ (M' : HDiv k F') (h : (F' ≃ₐ[K] F') → F'), IsFam (k := k) M' h →
      (∀ σ τ, omega h (rs σ) (rs τ) =
        algebraMap k F' (ζ ^ (kp σ (T (rs τ)) - kp τ (T (rs σ))).val)) →
      ((l ^ c : ℕ) : ℤ) * HDiv.deg M' +
          (Module.finrank K F' : ℤ) * ((LinearMap.trace (ZMod (l ^ c)) M φ).val : ℤ) ≡ 0
        [ZMOD ((l ^ c : ℕ) : ℤ) * Module.finrank K F']

def WeilPairingTranslationData : Prop :=
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (hd : PlaceDegreeAutInvariant.{0}) (Q : ℕ) (s : ConstantPreservingAut₃ k K),
      (∃ d : ℕ, 1 ≤ d ∧ Q = ringChar k ^ d) →
      (∀ a : k, s.σ (algebraMap k K a) = algebraMap k K a ^ Q) →
      (∀ x : K, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (F' : Type) [Field F'] [Algebra k F'] [Algebra K F'] [IsScalarTower k K F'], UnramifiedGaloisCover₂ k K F' →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] (ζ : k)
      (kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K (l ^ c) →+ ZMod (l ^ c))) (j : F' →ₐ[K] Om)
      (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')), KummerPairingData (l ^ c) Om ζ kp F' j rs →
    ∀ (e : PicardZero k K → PicardZero k K → k), IsWeilPairingOfLevel (l ^ c) e →
    ∀ (M : Type) [AddCommGroup M] [Module (ZMod (l ^ c)) M] (eM : M ≃+ Pic0Tors k K (l ^ c))
      (φ : M →ₗ[ZMod (l ^ c)] M),
      (∀ x : M, φ (eM.symm (Pic0Tors.push hd s (l ^ c) (eM x))) = Q • x) →
    ∃ P0 P1 : HPlace k K, P0 ≠ P1 ∧
    ∃ (u : Om) (h : (Om ≃ₐ[K] Om) → Om) (T : (Om ≃ₐ[K] Om) → Pic0Tors k K (l ^ c)),
      u ≠ 0 ∧ (∀ σ, h σ ≠ 0) ∧ (∀ σ τ, T (σ * τ) = T σ + T τ) ∧
      (∀ σ, (∀ x : F', σ (j x) = j x) → T σ = 0) ∧
      (∀ σ τ, rs σ = rs τ → h σ = h τ) ∧
      (∃ m : ℕ, u ^ (ringChar k ^ m) ∈ Set.range j ∧
        ∀ σ, h σ ^ (ringChar k ^ m) ∈ Set.range j) ∧
      (∀ σ, σ u * h σ ^ (l ^ c) = u) ∧
      (∀ σ τ, h σ * σ (h τ) =
        algebraMap K Om (algebraMap k K (ζ ^ (kp σ (T τ) - kp τ (T σ)).val)) * (h τ * τ (h σ))) ∧
      (∀ (x : Pic0Tors k K (l ^ c)) σ,
        e (x : PicardZero k K) (T σ : PicardZero k K) = ζ ^ (kp σ (eM (φ (eM.symm x)))).val) ∧
      ∀ (O : ValuationSubring Om) (V : HPlace k K), O.comap (algebraMap K Om) = V.1 →
        ∀ t : K, IsUnif V t → ∃ (a : ℤ) (m : ℕ),
          O.valuation u ^ (ringChar k ^ m) =
            O.valuation (algebraMap K Om t) ^ ((ringChar k ^ m : ℕ) * iV s Q P0 P1 V + (l ^ c : ℕ) * a)

def TraceFormulaFromWeilPairing : Prop :=
  UnramifiedCoverNorm.KummerPairing → WeilPairingTraceIdentity → WeilPairingTranslationData → WeilPairingExists₂.{0} → DegreePullback → FrobeniusTraceFormula.TraceFormulaModPrimePower

end FrobeniusTraceConstantExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

def SetDat (k K Om F : Type) [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
    [Algebra k Om] [Field F] [Algebra Om F] [Algebra K F] (s : ConstantPreservingAut₃ k K) (Q : ℕ)
    (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F) :
    Prop :=
  IsBaseChangeFunctionField k K Om F ∧
    (∀ σ (a : K), (act σ).σ (algebraMap K F a) = algebraMap K F a) ∧
    (∀ σ (x : Om), (act σ).σ (algebraMap Om F x) = algebraMap Om F (σ x)) ∧
    (∀ σ τ (z : F), (act (σ * τ)).σ z = (act σ).σ ((act τ).σ z)) ∧
    (∀ a : K, eta.1.valuation (algebraMap K F a - algebraMap Om F (algebraMap K Om a)) < 1) ∧
    (∀ a : K, xP.1.valuation
      (algebraMap K F a - algebraMap Om F (algebraMap K Om (s.σ.symm a ^ Q))) < 1) ∧
    ∀ P : HPlace k K, (cP P).1.comap (algebraMap K F) = P.1

def conDiv {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Field F]
    [Algebra Om F] (cP : HPlace k K → HPlace Om F) : HDiv k K →+ HDiv Om F :=
  Finsupp.mapDomain.addMonoidHom cP

def UnitAt2 {Om F : Type} [Field Om] [Field F] [Algebra Om F] (eta P : HPlace Om F) (f : F) :
    Prop :=
  eta.1.valuation f = 1 ∧ P.1.valuation f = 1

def IsFrobeniusSemilinearFiniteOrbits {k K : Type} [Field k] [Field K] [Algebra k K] (Q : ℕ) (s : ConstantPreservingAut₃ k K) : Prop :=
  (∃ d : ℕ, 1 ≤ d ∧ Q = ringChar k ^ d) ∧
    (∀ a : k, s.σ (algebraMap k K a) = algebraMap k K a ^ Q) ∧
    ∀ x : K, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite

def TorsionEvaluationData {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
    [Field F] [Algebra Om F] [Algebra K F] (n : ℕ) (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F)
    (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F) (ev : F → Om) (P0 P1 : HPlace k K)
    (g : F) (E : HDiv Om F) (Tl : Pic0Tors k K n → DegreeZeroDivisors k K) (tl : Pic0Tors k K n → K) : Prop :=
  P0 ≠ P1 ∧
    (∀ f, UnitAt2 eta (cP P0) f →
      ev f ≠ 0 ∧ IsValueOnDivisor f (Finsupp.single eta 1 - Finsupp.single (cP P0) 1) (ev f)) ∧
    (∀ f f', UnitAt2 eta (cP P0) f → UnitAt2 eta (cP P0) f' → ev (f * f') = ev f * ev f') ∧
    (∀ σ f, UnitAt2 eta (cP P0) f → ev ((act σ).σ f) = σ (ev f)) ∧
    (∀ a : K, UnitAt2 eta (cP P0) (algebraMap K F a) → ∃ c : k, c ≠ 0 ∧
      ev (algebraMap K F a) = algebraMap K Om (algebraMap k K c) * algebraMap K Om a) ∧
    g ≠ 0 ∧ IsDivOf Om F g (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - n • E) ∧
    E eta = 0 ∧ E (cP P0) = 0 ∧
    (∀ x, DegreeZeroClass (Tl x) = (x : PicardZero k K) ∧ (Tl x : HDiv k K) P0 = 0 ∧ tl x ≠ 0 ∧
      IsDivOf k K (tl x) (n • (Tl x : HDiv k K))) ∧
    Tl 0 = 0 ∧ tl 0 = 1

def DivisorExistence : Prop :=
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s → ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om],
    ∃ (F : Type) (_ : Field F) (_ : Algebra Om F) (_ : Algebra K F)
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F)
      (ev : F → Om) (P0 P1 : HPlace k K) (g : F) (E : HDiv Om F)
      (Tl : Pic0Tors k K (l ^ c) → DegreeZeroDivisors k K) (tl : Pic0Tors k K (l ^ c) → K),
      SetDat k K Om F s Q act eta xP cP ∧ TorsionEvaluationData (l ^ c) act eta xP cP ev P0 P1 g E Tl tl

def AdditiveTranslationCocycle : Prop :=
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s → ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om] (F : Type) [Field F] [Algebra Om F] [Algebra K F]
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F)
      (ev : F → Om) (P0 P1 : HPlace k K) (g : F) (E : HDiv Om F)
      (Tl : Pic0Tors k K (l ^ c) → DegreeZeroDivisors k K) (tl : Pic0Tors k K (l ^ c) → K),
      SetDat k K Om F s Q act eta xP cP → TorsionEvaluationData (l ^ c) act eta xP cP ev P0 P1 g E Tl tl →
    ∃ (T : (Om ≃ₐ[K] Om) → Pic0Tors k K (l ^ c)) (v : (Om ≃ₐ[K] Om) → F),
      (∀ σ τ, T (σ * τ) = T σ + T τ) ∧ ∀ σ, v σ ≠ 0 ∧
        IsDivOf Om F (v σ) (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K))

end FrobeniusTraceConstantExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

def WeilPairingKummerIdentity : Prop :=
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (hd : PlaceDegreeAutInvariant.{0}) (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om] (F : Type) [Field F] [Algebra Om F] [Algebra K F]
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F)
      (ev : F → Om) (P0 P1 : HPlace k K) (g : F) (E : HDiv Om F)
      (Tl : Pic0Tors k K (l ^ c) → DegreeZeroDivisors k K) (tl : Pic0Tors k K (l ^ c) → K),
      SetDat k K Om F s Q act eta xP cP → TorsionEvaluationData (l ^ c) act eta xP cP ev P0 P1 g E Tl tl →
    ∀ (F' : Type) [Field F'] [Algebra k F'] [Algebra K F'] [IsScalarTower k K F'], UnramifiedGaloisCover₂ k K F' →
    ∀ (ζ : k) (kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K (l ^ c) →+ ZMod (l ^ c))) (j : F' →ₐ[K] Om)
      (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')), KummerPairingData (l ^ c) Om ζ kp F' j rs →
    ∀ (e : PicardZero k K → PicardZero k K → k), IsWeilPairingOfLevel (l ^ c) e →
    ∀ (M : Type) [AddCommGroup M] [Module (ZMod (l ^ c)) M] (eM : M ≃+ Pic0Tors k K (l ^ c))
      (φ : M →ₗ[ZMod (l ^ c)] M),
      (∀ x : M, φ (eM.symm (Pic0Tors.push hd s (l ^ c) (eM x))) = Q • x) →
    ∀ (T : (Om ≃ₐ[K] Om) → Pic0Tors k K (l ^ c)) (v : (Om ≃ₐ[K] Om) → F),
      (∀ σ τ, T (σ * τ) = T σ + T τ) → (∀ σ, v σ ≠ 0 ∧
        IsDivOf Om F (v σ) (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K))) →
      (∀ (x : Pic0Tors k K (l ^ c)) σ,
        e (x : PicardZero k K) (T σ : PicardZero k K) = ζ ^ (kp σ (eM (φ (eM.symm x)))).val)

def HilbertNinetyTrivialization : Prop :=
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om] (F : Type) [Field F] [Algebra Om F] [Algebra K F]
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F)
      (ev : F → Om) (P0 P1 : HPlace k K) (g : F) (E : HDiv Om F)
      (Tl : Pic0Tors k K (l ^ c) → DegreeZeroDivisors k K) (tl : Pic0Tors k K (l ^ c) → K),
      SetDat k K Om F s Q act eta xP cP → TorsionEvaluationData (l ^ c) act eta xP cP ev P0 P1 g E Tl tl →
    ∀ (F' : Type) [Field F'] [Algebra k F'] [Algebra K F'] [IsScalarTower k K F'], UnramifiedGaloisCover₂ k K F' →
    ∀ (ζ : k) (kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K (l ^ c) →+ ZMod (l ^ c))) (j : F' →ₐ[K] Om)
      (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')), KummerPairingData (l ^ c) Om ζ kp F' j rs →
    ∀ (T : (Om ≃ₐ[K] Om) → Pic0Tors k K (l ^ c)) (v : (Om ≃ₐ[K] Om) → F),
      (∀ σ τ, T (σ * τ) = T σ + T τ) → (∀ σ, v σ ≠ 0 ∧
        IsDivOf Om F (v σ) (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K))) →
      (∀ σ, (∀ x : F', σ (j x) = j x) → T σ = 0) →
    ∃ (b : Om) (h : (Om ≃ₐ[K] Om) → Om), (b ≠ 0 ∧ ∀ σ, (∀ x : F', σ (j x) = j x) → ev (v σ) * b = σ b) ∧
      (∀ σ, h σ ≠ 0) ∧ (∀ σ τ, rs σ = rs τ → h σ = h τ) ∧
      (∃ m : ℕ, (ev g * b ^ (l ^ c)) ^ (ringChar k ^ m) ∈ Set.range j ∧
        ∀ σ, h σ ^ (ringChar k ^ m) ∈ Set.range j) ∧
      (∀ σ, σ (ev g * b ^ (l ^ c)) * h σ ^ (l ^ c) = ev g * b ^ (l ^ c)) ∧
      ∀ σ τ, h σ * σ (h τ) =
        algebraMap K Om (algebraMap k K (ζ ^ (kp σ (T τ) - kp τ (T σ)).val)) * (h τ * τ (h σ))

def KummerElementValuation : Prop :=
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om] (F : Type) [Field F] [Algebra Om F] [Algebra K F]
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F)
      (ev : F → Om) (P0 P1 : HPlace k K) (g : F) (E : HDiv Om F)
      (Tl : Pic0Tors k K (l ^ c) → DegreeZeroDivisors k K) (tl : Pic0Tors k K (l ^ c) → K),
      SetDat k K Om F s Q act eta xP cP → TorsionEvaluationData (l ^ c) act eta xP cP ev P0 P1 g E Tl tl →
    ∀ (F' : Type) [Field F'] [Algebra k F'] [Algebra K F'] [IsScalarTower k K F'], UnramifiedGaloisCover₂ k K F' →
    ∀ (ζ : k) (kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K (l ^ c) →+ ZMod (l ^ c))) (j : F' →ₐ[K] Om)
      (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')), KummerPairingData (l ^ c) Om ζ kp F' j rs →
    ∀ (T : (Om ≃ₐ[K] Om) → Pic0Tors k K (l ^ c)) (v : (Om ≃ₐ[K] Om) → F),
      (∀ σ τ, T (σ * τ) = T σ + T τ) → (∀ σ, v σ ≠ 0 ∧
        IsDivOf Om F (v σ) (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K))) →
      (∀ σ, (∀ x : F', σ (j x) = j x) → T σ = 0) →
    ∀ b : Om, (b ≠ 0 ∧ ∀ σ, (∀ x : F', σ (j x) = j x) → ev (v σ) * b = σ b) →
      ∀ (O : ValuationSubring Om) (V : HPlace k K), O.comap (algebraMap K Om) = V.1 →
        ∀ t : K, IsUnif V t → ∃ (a : ℤ) (m : ℕ),
          O.valuation (ev g * b ^ (l ^ c)) ^ (ringChar k ^ m) =
            O.valuation (algebraMap K Om t) ^ ((ringChar k ^ m : ℕ) * iV s Q P0 P1 V + (l ^ c : ℕ) * a)

def ConstantsStatement : Prop :=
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
          (D' : HDiv Om F) = conDiv cP (D : HDiv k K) ∧ (QuotientAddGroup.mk D' : PicardZero Om F) = y) ∧
        ∀ y : PicardZero Om F, ∃ w : PicardZero Om F, n • w = y

def TranslationDataOfWeilPairing : Prop :=
  PairingPerfectCharZeroOrAlgOverFinite → DivisorExistence → ConstantsStatement → AdditiveTranslationCocycle → WeilPairingKummerIdentity → HilbertNinetyTrivialization → KummerElementValuation → WeilPairingTranslationData

theorem traceFormulaModPrimePower_of_hypotheses (hEnd : TraceFormulaFromWeilPairing) (hSG : TranslationDataOfWeilPairing) (h0 : UnramifiedCoverNorm.KummerPairing) (hE : DivisorExistence)
    (hC : ConstantsStatement) (h3 : WeilPairingTraceIdentity) (h4a : AdditiveTranslationCocycle) (h4b : WeilPairingKummerIdentity) (h4c : HilbertNinetyTrivialization) (h5 : KummerElementValuation)
    (hP : WeilPairingExists₂.{0}) (hPf : PairingPerfectCharZeroOrAlgOverFinite) (hDP : DegreePullback) : FrobeniusTraceFormula.TraceFormulaModPrimePower :=
  hEnd h0 h3 (hSG hPf hE hC h4a h4b h4c h5) hP hDP

end FrobeniusTraceConstantExtension
end G
end PadicSections
