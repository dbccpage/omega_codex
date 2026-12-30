import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover (Qb p) Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (N : Subfield T.KK) (W : CurveTowers.T.L.ResidueDisc₂ T.KK) (y : T.KK)
def lg : T.KK := p * D y / y
def FormRatioIsCoordinate (z : T.KK) : Prop := W.valuation (D (lg T D z / lg T D y)) = 1
def CurveOrLayerAlternative : Prop := (∃ z, z ^ p ∈ fx (Qb p) T.af ⊤ ∧ FormRatioIsCoordinate T D W y z) ∨ ∃ (V : OpenSubgroup Q) (σ : Q) (R : Set T.KK), V.toSubgroup.index = p ∧ σ ∉ V ∧ (∀ d, (∀ a, v a ≤ 1 → v (T.af d a - a) < 1) → d ∈ V) ∧
  R = {z | z ≠ 0 ∧ z ^ p ∈ fx (Qb p) T.af V ∧ T.af σ z / (z * y) ∈ fx (Qb p) T.af V} ∧ R.Nonempty ∧ ∀ z ∈ R, FormRatioIsCoordinate T D W y z
def HasClassFieldIndexCoprime (n : ℕ) : Prop := ∃ e : ℕ, e.Coprime n ∧ ∀ τ : T.KK ≃ₐ[N] T.KK, (∀ c : Qb p, R.PadicElementCondition c ∨ c ^ p = 1 → τ (algebraMap _ _ c) = algebraMap _ _ c) → ∀ z, z ^ p ∈ fx (Qb p) T.af ⊤ → (τ ^ e) z / z ∈ fx (Qb p) T.af ⊤
def IsUnramifiedKeepingDisc (s : T.KK) : Prop := V.IsUnramifiedSubfield p v N ∧ s ∈ N ∧ ∀ τ : T.KK ≃ₐ[N] T.KK, τ '' W.A = W.A ∧ ∀ a ∈ fx (Qb p) T.af ⊤, v (τ a) = v a
def HasTwoLogarithmicForms (s : T.KK) (n : ℕ) : Prop := ∃ y y₀, y ^ p ∈ fx (Qb p) T.af ⊤ ∧ y₀ ^ p ∈ fx (Qb p) T.af ⊤ ∧ W.valuation (lg T D y) = 1 ∧ W.valuation (lg T D y₀) = W.valuation s ^ n ∧ CurveOrLayerAlternative T v D W y
def HasLogFormOfOrderOnDisc (s : T.KK) (n : ℕ) : Prop := ¬ p ∣ n ∧ HasClassFieldIndexCoprime T N n ∧ F.IsSmoothWithCoordinate v D (fx _ T.af ⊤) s ∧ ∃ W, CurveTowers.T.L.IsDiscParameter₂ v D (fx _ T.af ⊤) W s ∧ IsUnramifiedKeepingDisc T v N W s ∧ HasTwoLogarithmicForms T v D W s n
end
def ForAllCurvesKeepingValuation (R : ℕ → (_ _ _ _ : Prop) → Prop) : Prop := G.ForAllValuedTowersWithCoordinate fun p _ Y T v D s => ∀ (K κ E : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  N ι (j : Y.Q →* E) (π : E →* (κ ≃ₐ[K] κ)), Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → M.IsNormalFormOfCurve T N → M.Lc T N ι j π →
    R p (HasLogFormOfOrderOnDisc T v D N s (2 * Y.g - 2)) (M.CyclicLayersMotivic j π) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π) (∀ d a, v (T.af d a) = v a)
def CompleteCurveLogFormOneZero : Prop := ForAllCurvesKeepingValuation fun _ f m c _ => f → (c ↔ m)
def CurveMembersProperty : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllCurvesKeepingValuation fun p f _ c _ => p = q → f → ¬ c
def ExampleWithLoops : Prop := ¬ ForAllCurvesKeepingValuation fun _ f _ c i => f → c → i
end ProPGrothendieck.CurveTowers.X
