import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open Filter
open ProPGrothendieck.CurveTowers.A.H (PlaceCondition)
def CuspidalLeadsInCharP : Prop := ForAllMarkedCharPTowers fun p X r _ S => ∀ (g : ℕ) ω, Nat.card {l : X.F →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ^ g → X.IsFixedBySubgroup₆ ⊤ ω → (∀ W s, X.IsParameterAtPlace W s → PlaceCondition X ⊤ ![S 0] W → W.valuation (ω / X.d s) = 1) →
  ∃ U : OpenNormalSubgroup X.F, ∀ e, ¬ p ∣ e → ∃ᶠ x in atTop, p ^ x ≡ 1 [MOD e] ∧ ∀ k ≠ 0, ∃ c a, ∀ n : ℤ, n = p ^ a * (p ^ x * (2 * g - 2) + (p ^ x - 1) * r) →
    Tr X U.toSubgroup S 0 x (PowersOfMeans X U.toSubgroup S 0 x) 0 0 a n ∧ Tr X U.toSubgroup S 0 x (GluedLevelSet X U.toSubgroup S 0 x k) k c a n ∧ Tr X U.toSubgroup S 0 x (PowersOfMeans X U.toSubgroup S 0 x) 0 0 a (-p ^ (x + a))
end ProPGrothendieck.CurveTowers.W.X
namespace ProPGrothendieck.CurveTowers.W
open Filter ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open AbsoluteGrothendieck.L0 (Qb)
def LeadingTermsAtGenericPoint : Prop := ForAllRetractedTowers fun p _ _ T v D x ζ γ r S V t => ∀ L W s, L = fx (Qb p) T.af ⊤ → CurveTowers.T.L.IsDiscParameter₂ v D L W s → PlaceLiesInResidueDisc L x W.W (V 0) → ∀ e, ¬ p ∣ e → ∃ᶠ a in atTop, p ^ a ≡ 1 [MOD e] ∧ ∀ n ≠ 0, ∀ c > 1, ∃ (ξ : Fin 3 → T.KK) (C j : ℕ),
  (∀ i, ξ i ∈ LeadsOfSize T v D ζ (CuspidalMarkPowerSubgroup S a ⊔ t.range) (v (ξ i)) ∧ HasPowerOrderAt T v D L W s (ξ i) (a + C) (if i = 2 then -p ^ (a + C) else p ^ C * (p ^ a * (2 * γ - 2) + (p ^ a - 1) * r))) ∧ v (ξ 0) = 1 ∧ v (ξ 2) = 1 ∧ v (ξ 1) ≤ c ∧ v (ξ 1) ^ ((p - 1) * p ^ j) = p ^ ((p - 1) * n - 1)
def OfY : Prop := (S.P1 → S.P2 → X.X1 → X.X2 → X.X3 → X.X5 → X.X6 → X.X7 → X.X8 → X.CuspidalLeadsInCharP) ∧ (CuspidalFrameLemma → LeadingTermsFormGroups → P0 → X.CuspidalLeadsInCharP → MeansOfUnequalSizes → M2 → ClassesWithTwoPoles₂ → LeadingTermsAtGenericPoint) ∧
  (CuspidalFrameLemma → B.InertialCentralizerLemma → FreeLayersLemma → K1 → D0 → LeadingTermsAtGenericPoint → C1 → PassageToBoundary → DK → CuspidalCircleLeadLemma → CuspidalLeadingTermExists fun p g => ∃ u, 2 * g = p ^ u + 1)
end ProPGrothendieck.CurveTowers.W
