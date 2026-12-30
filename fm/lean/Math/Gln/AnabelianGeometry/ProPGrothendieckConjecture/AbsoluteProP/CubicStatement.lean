import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Statement

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial Filter Topology
def cb {K : Type} [Field K] (c : K × K × K) : K[X] := X ^ 3 + C c.1 * X ^ 2 + C c.2.1 * X + C c.2.2
def cr {F : Type} [Field F] (a : Fin 3 → F) : F := (a 2 - a 0) / (a 1 - a 0)
def IsFullCubic (p : ℕ) {K : Type} [Field K] (f : K[X]) : Prop := Irreducible (f.map (algebraMap K (CyclotomicField p K))) ∧
  ∀ a : Fin 3 → f.SplittingField, f.map (algebraMap K _) = ∏ i, (X - C (a i)) → ∀ (i j : ℕ) y, cr a ^ i * (1 - cr a) ^ j = y ^ p → p ∣ i ∧ p ∣ j
def CubicGroupLocallyConstant : Prop := ForAllPadicFields fun p _ K _ _ => p ≠ 3 → ∀ c : K × K × K, IsFullCubic p (cb c) → ∀ᶠ c' in 𝓝 c, HasIsomorphicProPGroups p (cb c) (cb c')
def UncountableCubicComplements : Prop := ForAllPadicFields fun p _ K _ _ => p ≠ 3 → ∃ Z : Set K[X], ¬ Z.Countable ∧ (∀ f ∈ Z, Irreducible f ∧ f.natDegree = 3) ∧ Z.Pairwise fun f g => HasIsomorphicProPGroups p f g ∧ IsEmpty (Localization.Away f ≃+* Localization.Away g)
def CubicExamplesExist : Prop := ForAllPadicFields fun p _ K _ _ => p ≠ 3 → ∃ c : K × K × K, IsFullCubic p (cb c) ∧ T2Space (GeometricProPGroup p (cb c)) ∧ IsHyperbolicCurveProPGroup p (QuotientGroup.mk' _ : _ →* GeometricProPGroup p (cb c))
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
