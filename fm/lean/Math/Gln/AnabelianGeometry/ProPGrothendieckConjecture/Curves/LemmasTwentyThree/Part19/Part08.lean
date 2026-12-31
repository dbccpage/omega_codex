import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm)
open AbsoluteGrothendieck.L0 (Qb)
def clD {Q R : Type} [Group Q] [Sub R] (d : Q) (w : Q → R) (x : Q) : R := w (d⁻¹ * x * d) - w x
def CLg : Prop := ForAllSurfaceGroupSubgroups fun p _ Y _ _ S t B => ∀ (τ : (⊤ : Subgroup Y.Q) →* _) (s : B →* _) a j, a ≠ 0 → 2 ≤ j → j ≤ p → Ba S t B → HasUnitResiduesAt S ∅ τ → ClassKillsSubgroup t.range τ → Function.Surjective τ → HasUnitResiduesAt S ∅ s → ClassKillsSubgroup t.range s → Function.Surjective s → NormCongruentModulo τ s p →
  ∃ (U : OpenNormalSubgroup Y.Q) (d : B) (J : _) (w ε : Y.Q → ℤ_[p]) (e : CurveTowers.T.B.CharacterLevelSubgroup₂ s a →* _) (l : ↥(CurveTowers.T.B.CharacterLevelSubgroup₂ s a ⊓ U.toSubgroup) →* _) (E : U.toSubgroup →* _), t.ker ≤ U.toSubgroup ∧ t d = 1 ∧ s d = ofAdd 1 ∧ J.card = j ∧
    CuspidalDiscAuxiliaryCondition S (CurveTowers.T.B.CharacterLevelSubgroup₂ s a) J ∧ HasUnitResiduesAt S J e ∧ ClassKillsSubgroup t.range e ∧ CurveTowers.T.B.IsClassKillingSubgroup ⊥ (CurveTowers.T.B.CharacterLevelSubgroup₂ s a) w ∧ (∀ x, (e x).toAdd = (clD d.1)^[j - 2] w x - (clD d.1)^[j - 2] w (t x)) ∧ Continuous l ∧ (∀ x, (l x).toAdd = ε x.1 ∧ (p : ℤ_[p]) ∣ w x.1 - clD d.1 ε x.1) ∧
    Continuous E ∧ NormCongruentModulo E l p ∧ ∀ q (x : U.toSubgroup), x = cu S 0 q → IsUnit (E x).toAdd
def CLo : Prop := ForAllBasesWithClass fun p _ Y T v D ζ _ _ S _ W x τ => ∀ (U : OpenNormalSubgroup Y.Q) (E : U.toSubgroup →* Multiplicative ℤ_[p]) y m, DistinguishedElements T v ⊆ U → (∀ q (d : U.toSubgroup), d = cu S 0 q → IsUnit (E d).toAdd) → Km T ζ E 1 y →
  m ∈ fx (Qb p) T.af ⊤ → IsLeadApproximation T v D ζ τ m 1 → W.valuation (m / D x) = 1 ∧ ∀ n < p, W.valuation ((fun a => D a / m)^[n] (p * D y / y / m) * x ^ (n + 1)) = 1
end ProPGrothendieck.CurveTowers.W
