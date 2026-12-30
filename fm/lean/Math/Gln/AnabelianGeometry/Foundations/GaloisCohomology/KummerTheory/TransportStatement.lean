import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerCharacterTransport

open HE LFunctionModPrime KummerReductionSourceData

def ClosureIsomorphismTransport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk K Om : Type) [Field kk] [Field K] [Algebra kk K] [Field Om]
    [Algebra K Om] (φ : Om ≃ₐ[K] AlgebraicClosure K) (om : TeichmullerMapData kk p) (Q l : ℕ)
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (ep : Om → AlgebraicClosure kk) (y : Om)
    (ga : Om ≃ₐ[K] Om),
    (∀ (S' : Set (ValuationSubring K)) (ka : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → ZMod l),
      (fun g => ka (φ.autCongr g)) ∈ ContinuousModLCharacterSet om io ep y S' ↔
        ka ∈ ContinuousModLCharacterSet om io (fun x => ep (φ.symm x)) (φ y) S') ∧
    (∀ ka : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → ZMod l,
      TwistedConjugationOperator om io ep y ga (fun g => ka (φ.autCongr g)) =
        fun g => TwistedConjugationOperator om io (fun x => ep (φ.symm x)) (φ y) (φ.autCongr ga) ka (φ.autCongr g)) ∧
    (∀ b : K, CompatibleKummerGaloisData p kk K Om Q b ep y ga →
      CompatibleKummerGaloisData p kk K (AlgebraicClosure K) Q b (fun x => ep (φ.symm x)) (φ y) (φ.autCongr ga))

end KummerCharacterTransport
end G
end PadicSections
