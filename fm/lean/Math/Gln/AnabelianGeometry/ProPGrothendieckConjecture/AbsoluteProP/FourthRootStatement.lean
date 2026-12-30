import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Statement

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial Filter Topology
def qf {K : Type} [Field K] (c x : K) : K[X] := (C x * X + 1) ^ 4 - C c * X ^ 4
def IsFullFourthRootPoint (p : ℕ) {K : Type} [Field K] (c x : K) : Prop := Irreducible ((X ^ 4 - C c).map (algebraMap K (CyclotomicField p K))) ∧
  ∀ r : Fin 4 → (X ^ 4 - C c).SplittingField, r.Injective → (∀ i, r i ^ 4 = algebraMap K _ c) → ∀ (m : Fin 4 → ℕ) y, p ∣ ∑ i, m i → ∏ i, (algebraMap K _ x - r i) ^ m i = y ^ p → ∀ i, p ∣ m i
def FourthRootGroupLocallyConstant : Prop := ForAllPadicFields fun p _ K _ _ => ∀ c x : K, IsFullFourthRootPoint p c x → ∀ᶠ x' in 𝓝 x, HasIsomorphicProPGroups p (qf c x) (qf c x')
def UncountablyManyCurvesOneGroup : Prop := ForAllPadicFields fun p _ K _ _ => ∃ Z : Set K[X], ¬ Z.Countable ∧ (∀ f ∈ Z, Irreducible f ∧ 3 ≤ f.natDegree) ∧ Z.Pairwise fun f g => HasIsomorphicProPGroups p f g ∧ IsEmpty (Localization.Away f ≃+* Localization.Away g)
def FourthRootExamplesExist : Prop := ForAllPadicFields fun p _ K _ _ => p % 4 = 3 → ∃ c : K, IsFullFourthRootPoint p c 1 ∧ T2Space (GeometricProPGroup p (qf c 1)) ∧ IsHyperbolicCurveProPGroup p (QuotientGroup.mk' _ : _ →* GeometricProPGroup p (qf c 1))
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
