import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps


noncomputable section

namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)

def MarkedGroupConstantExtensionAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω Ω' F P : Type) [Field Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F]
  [Group P] [TopologicalSpace P] [Pf P] (ι : Ω →+* PadicAlgCl p) (J : Ω' →+* F) (M : IntermediateField Ω Ω') (M' : IntermediateField (PadicAlgCl p) F) C (h : Ge M →* P) 𝓘, 2 ≤ p →
  (∀ c, J (algebraMap Ω Ω' c) = algebraMap _ F (ι c)) → IsHyperbolicCurveProGroup p {p} 𝓘 M C h → Cv M' ∅ → M' = adjoin _ (J '' M) → ∃ (r : Ge M' →* Ge M) (C' : _), (∀ u z, J ((r u).1 z) = u.1 (J z)) ∧ IsHyperbolicCurveProGroup p {p} 𝓘 M' C' (h.comp r)

end ProPGrothendieck.AbsoluteGenusZero
