import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] (W W' : ResidueDisc₂ F)
def Lo : Prop := W'.W = W.W ∧ W.A ≤ W'.A ∧ ∀ a ∈ W'.A, ∃ c ∈ W'.A, IsIntegral W.A c ∧ W.valuation c = 1 ∧ IsIntegral W.A (a * c)
end
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) (N : Subfield X.T.KK) (U O : Subgroup X.P) (W : ResidueDisc₂ X.T.KK)
def FixesPointOverDisc (d : X.P) : Prop := d ∈ U ∧ ∀ a ∈ fx (Qb p) X.T.af O, IsIntegral W.A a → W.valuation (X.T.af d a - a) < 1
def Kb : Prop := ∃ B : Finset X.T.KK, ∀ σ : X.T.KK ≃ₐ[N] X.T.KK, (∀ a ∈ B, σ a = a) → σ '' W.A = W.A ∧ ∀ a ∈ fx (Qb p) X.T.af U, X.v (σ a) = X.v a
end
def D1 : Prop := T1.ForallSurfaceTower fun p _ X => ∀ N (W : ResidueDisc₂ X.T.KK) L, ∀ s ∈ W.A, X.IsModelOverPadicField N → L = fx (Qb p) X.T.af ⊤ → G.IsSpecialFibrePoint₂ p X.v W.W → G.IsParameterAt L W.W s → W.A = G.ModelLocalRing L X.x W.W → IsSmoothWithCoordinate X.v X.D L s ∧ IsDiscParameter₂ X.v X.D L W s ∧ Kb X N ⊤ W ∧
  ∀ σ : RingAut X.T.KK, (∀ a ∈ N, σ a = a) → (∀ a ∈ L, X.v a ≤ 1 → X.v (σ a - a) < 1) → σ '' W.A = W.A
def ForallDiscData (R : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), (_ _ : OpenSubgroup X.P) → ResidueDisc₂ X.T.KK → X.T.KK → Prop) : Prop := T1.ForallSurfaceTower fun p _ X => ∀ (U O : OpenSubgroup X.P) W s, O ≤ U → (O.toSubgroup.subgroupOf U).Normal → IsDiscParameter₂ X.v X.D (fx _ X.T.af U) W s → R p X U O W s
def DiscDivisorsPrincipal : Prop := ForallDiscData fun p _ X U _ W _ => ∀ y ≠ 0, ∀ n ≠ 0, y ^ n ∈ fx (Qb p) X.T.af U → ∃ g ∈ fx (Qb p) X.T.af U, (g * y) ^ n ∈ W.A ∧ W.valuation ((g * y) ^ n - 1) < 1
def DiscLiftsToPointField : Prop := ForallDiscData fun p _ X U O W s => ∃ (U' : OpenSubgroup X.P) (W' : _), (∀ d, d ∈ U' ↔ FixesPointOverDisc X U O W d) ∧ Lo W W' ∧ IsDiscParameter₂ X.v X.D (fx _ X.T.af U') W' s ∧ (∀ N, X.IsModelOverPadicField N → Kb X N U W → Kb X N U' W') ∧
  ∃ η ∈ W'.A, ∃ f : Polynomial W.A, IntermediateField.adjoin _ (insert η (fx (Qb p) X.T.af U)) = fx (Qb p) X.T.af U' ∧ f.Monic ∧ f.aeval η = 0 ∧ W.valuation (f.derivative.aeval η) = 1
def SL : Prop := CurveTowers.F.ForAllDerivationFields fun p _ _ _ _ v D L => ∀ s η (f : Polynomial L), IsSmoothWithCoordinate v D L s → f.Monic → (∀ i, v (f.coeff i) ≤ 1) → f.aeval η = 0 → v (f.derivative.aeval η) = 1 → IsSmoothWithCoordinate v D (IntermediateField.adjoin (Qb p) (insert η L)) s
def SolubleTameCoveringsSplit : Prop := ForallDiscData fun p _ X U O W _ => ¬ p ∣ O.toSubgroup.relIndex U → (∃ n, derivedSeries U.toSubgroup n ≤ O.toSubgroup.subgroupOf U) → ∀ d, FixesPointOverDisc X U O W d → d ∈ O
def RadicialStep : Prop := ForallDiscData fun p _ X U O W s => ∀ y, IsSmoothWithCoordinate X.v X.D (fx _ X.T.af U) s → y ^ p ∈ fx (Qb p) X.T.af U → (∀ d ∈ U, d ∈ O ↔ X.T.af d y = y) → W.valuation (p * X.D y / y / X.D s) = 1 → ∃ W' t, Lo W W' ∧ IsDiscParameter₂ X.v X.D (fx _ X.T.af O) W' t
def DiscUnderAllSteps : Prop := T1.ForallSurfaceTower fun p _ X => ∀ (ζ : ℕ → Qb p) N W₀ s (V H : OpenSubgroup X.P) (A : Type) [Finite A] (O : A → OpenNormalSubgroup X.P) (τ : A → X.P →* Multiplicative ℤ_[p]) (m : A → X.T.KK),
  (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → X.IsModelOverPadicField N → IsSmoothWithCoordinate X.v X.D (fx _ X.T.af ⊤) s → IsDiscParameter₂ X.v X.D (fx _ X.T.af ⊤) W₀ s → Kb X N ⊤ W₀ → V.toSubgroup.Normal → ¬ p ∣ V.toSubgroup.index → (∃ n, derivedSeries X.P n ≤ V) →
  H.toSubgroup = V.toSubgroup ⊓ ⨅ i, (O i).toSubgroup → (∀ i, (O i).toSubgroup ≤ LevelSubgroupAt (τ i) 1 ∧ ¬ p ∣ (O i).toSubgroup.relIndex (LevelSubgroupAt (τ i) 1) ∧ (∃ n, derivedSeries X.P n ≤ (O i).toSubgroup) ∧
    B.ClassHasFormWithBound X X.v X.D ζ ⊤ (Multiplicative.toAdd ∘ τ i) (m i) 1 ∧ X.v (X.D s) = 1 ∧ W₀.valuation (m i / X.D s) = 1) → ∃ U W, U ≤ V ∧ B.DiscLayerCondition X X.v X.D N U H.toSubgroup W s ∧ Lo W₀ W
def DiscImplications : Prop := (CurvesPositiveChar.D0 → Z.TowerLayersStatement → D1) ∧ (Z.TowerLayersStatement → DiscDivisorsPrincipal ∧ DiscLiftsToPointField ∧ (DiscDivisorsPrincipal → RadicialStep ∧ (DiscLiftsToPointField → SolubleTameCoveringsSplit)) ∧ (DiscLiftsToPointField → SL → SolubleTameCoveringsSplit → RadicialStep → DiscUnderAllSteps))
end ProPGrothendieck.MotivicMarkedExtensions.T1.D
