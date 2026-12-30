import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.DominantRestriction
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution
def PlacesAndPointsDictionary : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (K : Type) [Field K] [Algebra ka K] [Algebra A K] [IsScalarTower ka A K] [IsFractionRing A K] (a : A), Base ka kb l → Nice ka A a → B.IsFunField ka K →
  ∃ (S : Finset (P ka K)) (i : FractionFieldGaloisGroup A ≃ₜ* GK K), S.Nonempty ∧ (∀ V : P ka K, V ∉ S ↔ (∀ x : A, algebraMap A K x ∈ V.1) ∧ V.1.valuation (algebraMap A K a) = 1) ∧ (∃ g : FractionFieldGaloisGroup A, Deg ka g 1) ∧
    ∀ (R : LadicGaloisSystem l A) (σ : Gal K l R.d), (∀ g, σ.ρ (i g) = R.ρ g) → (R.Unr kb ka a ↔ ∀ V ∉ S, σ.Unr V) ∧ ∀ C : Sat ka K (LadicAlgebraicClosure₂ l), (∀ V ∉ S, σ.HasFrobeniusRootsAt V (C V)) →
      (∀ io, R.Pure kb ka a io 0 ↔ ∀ V ∉ S, ∀ x ∈ C V, ‖io x‖ = 1) ∧ ∀ n, 1 ≤ n → C.sn (B2.sS S) n = ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, R.tr n z
def HasTamePolesAtMissingPlaces (ka : Type) {A : Type} [Field ka] [CommRing A] [IsDomain A] [Algebra ka A] (f : A) : Prop := B.IsFunField ka (FractionRing A) ∧ ∀ (V : P ka (FractionRing A)) t, B.IsUnif V t →
  (∀ x : A, algebraMap A _ x ∈ V.1) ∨ ∃ m : ℕ, (m : ka) ≠ 0 ∧ V.1.valuation (algebraMap A _ f * t ^ m) = 1
def NonemptyPlaceSetProperty : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (S : Finset (P ka K)), B.IsFunField ka K → S.Nonempty →
  ∃ (A : Subalgebra ka K) (f : A), (∀ x, x ∈ A ↔ ∀ V ∉ S, x ∈ V.1) ∧ (∀ V ∈ S, ∃ x ∈ A, x ∉ V.1) ∧ IsFractionRing A K ∧ Nice ka A 1 ∧ HasTamePolesAtMissingPlaces ka f
section
variable (ka : Type) {kb A : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] [CommRing A] [IsDomain A] [Algebra ka A]
def TraceFourierTransform (R : LadicGaloisSystem l A) (f : A) (ψ : AddChar kb (LadicAlgebraicClosure₂ l)) (n : ℕ) (t : kb) : LadicAlgebraicClosure₂ l := ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb (1 : A) n, R.tr n z * ψ (∑ i ∈ Finset.range n, (t * z f) ^ Nat.card ka ^ i)
end
def ForAllTraceFunctionData (H : (ka kb : Type) → [Field ka] → [Field kb] → [Algebra ka kb] → (l : ℕ) → [Fact l.Prime] → (LadicAlgebraicClosure₂ l →+* ℂ) → ℝ → (ℕ → kb → LadicAlgebraicClosure₂ l) → Prop) : Prop :=
  ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (R : LadicGaloisSystem l A) (f : A) (ψ : AddChar kb (LadicAlgebraicClosure₂ l)) (io : LadicAlgebraicClosure₂ l →+* ℂ), Base ka kb l → Nice ka A 1 → HasTamePolesAtMissingPlaces ka f → R.IsNormalizedPureSystem ka kb 1 → (∃ c : ka, ψ (algebraMap ka kb c) ≠ 1) →
    H ka kb l io (Nat.card ka) (TraceFourierTransform ka R f ψ)
def F2 := ForAllTraceFunctionData fun ka kb _ _ _ _ _ _ _ F => IsGenericallySystemCombination ka ⊥ fun n (t : Unit → kb) => F n (t ())
def F3 := ForAllTraceFunctionData fun ka kb _ _ _ l _ io q F => ∃ (C : ℝ) (X : Multiset (LadicAlgebraicClosure₂ l)), (∀ b ∈ X, ‖io b‖ = q) ∧ ∀ n, 1 ≤ n → (∀ t, t ^ Nat.card ka ^ n = t → F n (t ^ Nat.card ka) = F n t) ∧
  ∑ᶠ (t : kb) (_ : t ^ Nat.card ka ^ n = t), ‖io (F n t)‖ ^ 2 ≤ C * q ^ (2 * n) ∧ ∑ᶠ (t : kb) (_ : t ^ Nat.card ka ^ n = t), F n t = psm X n
def F5 := ForAllTraceFunctionData fun ka kb _ _ _ l _ io q F => ∃ T : Finset kb, ∀ (e : ℕ) (t : kb), 1 ≤ e → t ^ Nat.card ka ^ e = t → ∃ B B' : Multiset (LadicAlgebraicClosure₂ l), 0 ∉ B ∧ (∀ b ∈ B, ‖io b‖ < q ^ e) ∧
  (∀ b ∈ B', ‖io b‖ = q ^ e) ∧ (∀ j, 1 ≤ j → F (e * j) t = psm B' j - psm B j) ∧ (t ∉ T → B' = 0 ∧ B.map io = B.map fun b => (q : ℂ) ^ e / star (io b))
def F4 : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (d N : ℕ) (R : Fin N → LadicGaloisSystem l A) (c ga : Fin N → LadicAlgebraicClosure₂ l) (io : LadicAlgebraicClosure₂ l →+* ℂ) (C ρ : ℝ), Base ka kb l → Nice ka A a → Algebra.trdeg ka A = d →
  (∀ i, (R i).IsNormalizedPureSystem ka kb a) → 0 ≤ ρ → (∀ n, 1 ≤ n → ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, ‖io (∑ i, c i * ga i ^ n * (R i).tr n z)‖ ^ 2 ≤ C * (ρ ^ 2 * (Nat.card ka : ℝ) ^ d) ^ n) →
  ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, ∑ i with ρ < ‖io (ga i)‖, c i * ga i ^ n * (R i).tr n z = 0
def Of2f : Prop := (Pts → PlacesAndPointsDictionary) ∧ (Pts → Pull → Lin → Nrm → TeichmullerTraceCharacters → RPush → F2) ∧ (Pts → F3) ∧ (Pts → Lin → Mean → F4) ∧ (Pts → Rst → LocalSystemEquidistribution.Lat → PlacesAndPointsDictionary → U0 → K0 → ProductFormulaTraceTheory.LFunctionRationality → LFunctionRootPoleBounds → CompleteLFunctionSymmetry → F5) ∧
  (LC → U0 → Pts → PlacesAndPointsDictionary → NonemptyPlaceSetProperty → F2 → F3 → F4 → F5 → PureRootsAfterFieldExtension)
end PadicSections.G.PurityGeneralLinear
