import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements

namespace AbsoluteGrothendieck.InnerNilpotentPart
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def pv {G : Type} (l : G →₀ ℂ_[p]) (φ : G → ℂ_[p]) : ℂ_[p] := l.sum fun v a => a * φ v
def adjointDualOperator {G : Type} [Group G] (l : G →₀ ℂ_[p]) : Module.End ℂ_[p] (G → ℂ_[p]) where
  toFun f := fun y => l.sum fun v a => a * (f (v * y) - f (y * v))
  map_add' f g := by
    funext y
    simp only [Finsupp.sum, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  map_smul' a f := by
    funext y
    simp only [Finsupp.sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
def HomsKillingCusps (V : Subgroup F) : Set (V → ℂ_[p]) := {φ | isContinuousHomToCp p V φ ∧ KillsInterCuspSubgroup V φ}
def IsInnerNilpotentPart (T : Module.End ℂ_[p] (F → ℂ_[p])) (V : Subgroup F) (l : V →₀ ℂ_[p]) : Prop :=
  (∀ κ ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V 1, pv p l κ = 0) ∧
    ∀ f ∈ Pol p V 3, FactorsThroughCuspQuotient f → ∀ v : V, PP (T - adjointDualOperator p (l.mapDomain Subtype.val)) 3 f v = 0
end

def UniformSymmetricWeights (B : ClosedSurfaceGroupGalois.L0.Base p) : Prop := ∃ s : ℤ → ℕ, SenWeightsSurfaceGroups.Unif p B.ρ s ∧ ∀ k : ℤ, s k = s (1 - k)

def O3 {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])) : Prop :=
    ∃ l : (V : Subgroup c.F) → (V →₀ ℂ_[p]),
      (∀ V : Subgroup c.F, V.Normal → IsOpen (V : Set c.F) → (ClosedNormalSubgroupData.N : Subgroup c.F) ≤ V → IsInnerNilpotentPart p c.ρ T V (l V) ∧
        ∀ l' : V →₀ ℂ_[p], IsInnerNilpotentPart p c.ρ T V l' → ∀ φ ∈ HomsKillingCusps p V, pv p l' φ = pv p (l V) φ) ∧
      ∀ (V V' : Subgroup c.F) (h : V' ≤ V), V.Normal → V'.Normal → IsOpen (V' : Set c.F) →
        (ClosedNormalSubgroupData.N : Subgroup c.F) ≤ V' → ∀ φ ∈ HomsKillingCusps p V, pv p (l V') (fun v : V' => φ ⟨v, h v.2⟩) = pv p (l V) φ
def DepthThreeInnerOfUniform : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])),
    UniformSymmetricWeights p B → IsSen p (ac p c.ρ) T → O3 p c T
def DepthThreeInnerOfInertiaCondition : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])),
    NoStableMaximalProcyclicClass p B.ρ → IsSen p (ac p c.ρ) T → O3 p c T
def ClosedGroupPolynomialsFinite : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (V : Subgroup B.F), IsOpen (V : Set B.F) → ∀ j : ℕ,
    ∀ f ∈ Pol p V j, f ∈ Fn p (ac p B.ρ)
def DepthThreeInnerClosedGroup : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (T : Module.End ℂ_[p] (B.F → ℂ_[p])), UniformSymmetricWeights p B → IsSen p (ac p B.ρ) T →
    ∀ V : Subgroup B.F, V.Normal → IsOpen (V : Set B.F) → ∃ l : B.F →₀ ℂ_[p], (∀ y ∈ l.support, y ∈ V) ∧
      (∀ κ ∈ SenOperatorTraceBound.HomsOfWeight₂ p B.ρ V 1, ∀ κ' : B.F → ℂ_[p], (∀ v : V, κ' v = κ v) → pv p l κ' = 0) ∧
      ∀ f ∈ Pol p V 3, ∀ w ∈ V, PP (T - adjointDualOperator p l) 3 f w = 0
end
end AbsoluteGrothendieck.InnerNilpotentPart
