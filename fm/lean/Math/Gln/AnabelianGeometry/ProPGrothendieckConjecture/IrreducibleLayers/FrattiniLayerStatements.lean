import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements

noncomputable section
namespace ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def BB : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b →
  ((∃ O : Subgroup Q, IsOpenCharacteristicSubgroup O ∧ LiesInFrattiniSubgroup p O ∧ ActsIrreduciblyOnLayer p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} O) ↔ SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ∧ (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0)
def R4 : Prop := ForallCompactLayerPair fun p _ Q _ _ G _ O _ _ _ _ => DetectsOrderPTranslations p (cs G) O → ¬ R2 p (cs G) O → ∀ c ∈ Subgroup.normalizer (G : Set (MulAut Q)), Continuous c → ∃ n ≠ 0, ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ ⇑(c ^ n) = l
def OfV : Prop := (T3 → SurfaceRankInPowerSeriesRing → R4) ∧ (T2 → R4 → CofinalIrreducibilityCriterion → IrreducibleLayersCriterion → BB)
end ProPGrothendieck.IR
