import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.Statement

noncomputable section

namespace PadicSections
namespace G

def RootsFieldUnitsOrderDvdAtFrobenius : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (K : Type) [Field K] (D : HE.Datum K) [CharP D.Om p] (e1 : D.Om → HE.RatFuncZModClosure p), HE.IsConstantFieldEmbedding p D e1 →
  ∀ (m b n : ℕ) (x : HE.RatFuncZModGaloisGroup p) (W : ValuationSubring (HE.RatFuncZModClosure p)), x ∈ HE.LevelConstantsFixingSubgroup p l D e1 m b →
    HE.Fr p x W n → HE.Qb l D b - 1 ∣ p ^ n - 1

def KummerValueAtFrobenius : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : HE.RatFuncZModGaloisGroup p) (W : ValuationSubring (HE.RatFuncZModClosure p)) (n q : ℕ), HE.Fr p x W n →
  ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, W.valuation (HE.cX p - c) < 1 →
  ∀ A B : Polynomial (HE.RatFuncZModClosure p), (∀ k, A.coeff k ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    (∀ k, B.coeff k ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    A.eval c ≠ 0 → B.eval c ≠ 0 → 1 ≤ q → q ∣ p ^ n - 1 →
  ∀ w : HE.RatFuncZModClosure p, w ≠ 0 → w ^ q = A.eval (HE.cX p) / B.eval (HE.cX p) → (x w / w) ^ q = 1 →
    x w / w = (A.eval c / B.eval c) ^ ((p ^ n - 1) / q)

def KummerIdentityAtOnePartnerPair : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (K : Type) [Field K] [CharP (HE.Cl K) p] (D : HE.Datum K) [CharP D.Om p] (e1 : D.Om → HE.RatFuncZModClosure p),
    HE.IsConstantFieldEmbedding p D e1 → HE.EvAx p D →
  ∀ (t : D.Om) (m b i0 : ℕ) (u : ValuationSubring (HE.Cl K)), (∀ i ≤ i0, HE.EvaluationClauseAt p D i u) →
  t ∈ D.R i0 → ∀ P Q : Polynomial D.Om,
    (∀ n, P.coeff n ∈ HE.LevelConstants p l D m b ∧ Q.coeff n ∈ HE.LevelConstants p l D m b ∧
      P.coeff n ∈ D.R i0 ∧ Q.coeff n ∈ D.R i0) →
    (P.eval t)⁻¹ ∈ D.R i0 → (Q.eval t)⁻¹ ∈ D.R i0 → P.eval t ≠ 0 → Q.eval t ≠ 0 →
    (∀ z ∈ HE.rootsField D.Om l b, z ∈ D.R i0) →
  ∀ (g' : HE.GK K) (n : ℕ) (x' : HE.RatFuncZModGaloisGroup p), x' ∈ HE.LevelConstantsFixingSubgroup p l D e1 m b →
    HE.CPartner p D e1 t (HE.LevelConstants p l D m b) g' u n x' →
  ∀ w : HE.RatFuncZModClosure p, w ≠ 0 →
    w ^ (HE.Qb l D b - 1) = (HE.cMapE1 p D e1 P).eval (HE.cX p) / (HE.cMapE1 p D e1 Q).eval (HE.cX p) →
  ∀ z ∈ HE.rootsField D.Om l b, e1 z = x' w / w →
    D.ev i0 u z = (D.ev i0 u (P.eval t / Q.eval t)) ^ ((p ^ n - 1) / (HE.Qb l D b - 1))

end G
end PadicSections

end
