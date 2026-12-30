import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PlacesAndPoints
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution
def IrreducibleSystemPureWeightZero : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (R : LadicGaloisSystem l A), Base ka kb l → Nice ka A a → R.Simple → R.HasFiniteDeterminant → R.Unr kb ka a →
  ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, (R.ev n z).card = R.d ∧ ∀ x ∈ R.ev n z, (∀ io : LadicAlgebraicClosure₂ l →+* ℂ, ‖io x‖ = 1) ∧ IsAlgebraic ℚ x
def P1 : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (R : LadicGaloisSystem l A), Base ka kb l → Nice ka A a → Algebra.trdeg ka A ≤ 1 → R.Simple → R.HasFiniteDeterminant → R.Unr kb ka a → R.IsNormalizedPureSystem ka kb a
def P2 : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (R : LadicGaloisSystem l A), Base ka kb l → Nice ka A a → R.Simple → R.HasFiniteDeterminant → R.Unr kb ka a → ∃ a', a ∣ a' ∧ a' ≠ 0 ∧ R.IsNormalizedPureSystem ka kb a'
def P3 : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a a' : A) (z : A →ₐ[ka] kb), Base ka kb l → Algebra.FiniteType ka A → a' ≠ 0 → z a ≠ 0 →
  ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra ka D) (f : A →ₐ[ka] D) (y : D →ₐ[ka] kb), Nice ka D (f a) ∧ Algebra.trdeg ka D ≤ 1 ∧ f a' ≠ 0 ∧ y.comp f = z
def WeightZeroImplications₂ : Prop := (LC → PlacesAndPointsDictionary → Rst → Pts → P1) ∧ (Pts → Rst → Lin → Fib → Res → PushforwardRelDimOne → WeightZeroRankOne → Nrm → Det → P1 → P2) ∧ (Pts → Pull → Lin → Nrm → P1 → P2 → P3 → IrreducibleSystemPureWeightZero)
end PadicSections.G.PurityGeneralLinear
