import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.E
open ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (I : Subgroup Q)
def ConjugatesIndependentOn (P O : Subgroup Q) [O.Normal] (l : O →* Multiplicative ℤ_[p]) : Prop := ∀ g ∈ P, ∃ x : O, x.1 ∈ I ∧ ∀ f ∈ P, (p : ℤ_[p]) ∣ (l (MulAut.conjNormal f x)).toAdd ↔ f * g⁻¹ ∉ O
variable (p) in
def HasEnoughLayers (R : Subgroup Q → Prop) : Prop := ∀ U : OpenSubgroup Q, ∃ (P : Subgroup Q) (O : OpenNormalSubgroup Q) (l₀ : O.toSubgroup →* Multiplicative ℤ_[p]), O.toSubgroup ≤ U ∧ Continuous l₀ ∧ ConjugatesIndependentOn ⊤ P O.toSubgroup l₀ ∧
  ∀ (l : O.toSubgroup →* Multiplicative ℤ_[p]) (m : ℕ), Continuous l → (∀ y, (p : ℤ_[p]) ∣ (l y).toAdd - (l₀ y).toAdd) → ∃ S : OpenSubgroup Q, R S ∧ S ≤ P ∧ 5 ≤ S.toSubgroup.index ∧ ∀ y : O.toSubgroup, y.1 ∈ S → (p : ℤ_[p]) ^ m ∣ (l y).toAdd
end
def ForAllLayerPairs (R : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), OpenSubgroup Y.Q → OpenNormalSubgroup Y.Q → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (P : OpenSubgroup Y.Q) (O : OpenNormalSubgroup Y.Q), O.toSubgroup ≤ P → R p Y P O
def NormOfFewConditions : Prop := ForAllLayerPairs fun p _ _ P O => ∃ s : Finset P.toSubgroup, s.card ≤ O.toSubgroup.relIndex P ∧ ∀ e : P.toSubgroup →* Multiplicative ℤ_[p], Continuous e → (∀ d ∈ s, (p : ℤ_[p]) ∣ (e d).toAdd) →
  ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ ∀ (y : O.toSubgroup) (d : P.toSubgroup), d.1 = y → (p : ℤ_[p]) ∣ (∏ᶠ q : P.toSubgroup ⧸ O.toSubgroup.subgroupOf P, l (MulAut.conjNormal q.out.1 y)).toAdd - (e d).toAdd
def R1 : Prop := ForAllLayerPairs fun p _ Y P O => ∀ (J : Subgroup Y.Q) (n : ℕ) (e : Fin n → P.toSubgroup →* Multiplicative ℤ_[p]), 3 * O.toSubgroup.relIndex P < n → (∀ i, Continuous (e i)) →
  (∀ a : Fin n → ℤ_[p], (∀ d : P.toSubgroup, d.1 ∈ J → (p : ℤ_[p]) ∣ ∑ i, a i * (e i d).toAdd) → ∀ i, (p : ℤ_[p]) ∣ a i) → ∃ l : _ →* Multiplicative ℤ_[p], Continuous l ∧ ConjugatesIndependentOn J P O.toSubgroup l
def R2 : Prop := ForAllLayerPairs fun p _ Y P O => ∀ (J : Subgroup Y.Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]) (m : ℕ), Continuous l → ConjugatesIndependentOn J P O.toSubgroup l → ∃ S ≤ P, (∀ u ∈ P, ∃ d ∈ J, u * d⁻¹ ∈ S) ∧ ∀ y : O.toSubgroup, y.1 ∈ S → (p : ℤ_[p]) ^ m ∣ (l y).toAdd
def L2 : Prop := ForAllActionsAgreeingOnCompact fun p _ Y _ _ _ ρ ρ' _ => ∀ R : Subgroup Y.Q → Prop, HasEnoughLayers p R → (∀ S : OpenSubgroup Y.Q, R S → 5 ≤ S.toSubgroup.index → ActionPairRelation (p := p) S.toSubgroup 1 ρ ρ') → ∀ U : OpenSubgroup Y.Q, ∃ O ≤ U, ContainsCharacterBall (p := p) (ActionPairRelation O.toSubgroup · ρ ρ')
def CompleteConclusion : Prop := AV fun p _ _ _ _ _ Q _ _ _ _ _ _ _ _ _ _ _ ι h j π => ∀ R : Subgroup Q → Prop, HasEnoughLayers p R → (∀ S : OpenSubgroup Q, R S → ∃ O ≤ S, ContainsCharacterBall p (ActAlikeOnCohomology ι h j π O.toSubgroup)) → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π
def OfE : Prop := (NormOfFewConditions → R1) ∧ (L1 → L2 → LayerAuxiliaryLemma → E2 → E3 → CompleteConclusion)
end ProPGrothendieck.CurveTowers.X.E
