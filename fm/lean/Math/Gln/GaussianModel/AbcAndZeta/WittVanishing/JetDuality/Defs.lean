import Gln.ForMathlib.ValuedLattice.RealFiltration.Basic
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Block
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet WittVector RealFiltration MetricLattice Finset
open scoped NNReal

noncomputable section

theorem RealFiltration.step_fold_inf {L τ : Type*} [CompleteMetricLattice L] (T : Finset τ)
    (x : RealFiltration L) (f : τ → RealFiltration L) (a : ℝ) :
    step (T.fold (· ⊓ ·) x f) a = x.step a ⊓ T.inf fun t => (f t).step a := by
  induction T using cons_induction <;> simp [step_inf, inf_left_comm, *]

namespace WittVanishing

structure DistributionFiltrations {ι : Type} (dep : ι → ℕ) (X L : Type*)
    [CompleteMetricLattice L] where
  x : X → WittIndex dep → RealFiltration L
  y : (WittIndex dep → ℝ≥0) → RealFiltration L
  (A B : WittIndex dep → ℝ)
  q : ℝ

namespace DistributionFiltrations

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {X L : Type*}
  [CompleteMetricLattice L] (P : DistributionFiltrations dep X L) (z : X)
      (T : Finset (WittIndex dep))
  (ω : WittIndex dep → ℝ≥0) (θ γ : ℝ)

def weightGE : RealFiltration L := (P.y ω).translate (-(∑ β, ω β * P.B β + γ) / P.q)

def ambient : RealFiltration L :=
  univ.fold (· ⊓ ·) 0 fun β => P.weightGE (Pi.single β (Fintype.card (WittIndex dep))) 0

def distributionsAt : RealFiltration L :=
  T.fold (· ⊓ ·) P.ambient fun β => (P.x z β).translate ((θ - P.A β) / P.q)

variable {P z T θ}

theorem le_distributionsAt_iff {U} : U ≤ P.distributionsAt z T θ ↔
    U ≤ P.ambient ∧ ∀ β ∈ T, U ≤ (P.x z β).translate ((θ - P.A β) / P.q) :=
  fold_op_rel_iff_and le_inf_iff

theorem distributionsAt_anti : Antitone (P.distributionsAt z · θ) := fun _ _ subset =>
  le_distributionsAt_iff.2
    ((le_distributionsAt_iff.1 le_rfl).imp_right fun le β mem => le β (subset mem))

end DistributionFiltrations

structure JetDuality (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (N μ δ : ℝ) {L : Type*} [CompleteMetricLattice L]
    (P : DistributionFiltrations dep (ι → ℤ_[p]) L) (z : ι → ℤ_[p]) (v : ℝ) where
  ambient_le : ∀ {ω}, ω ≤ 1 → P.ambient ≤ P.weightGE ω 0
  distributionsAt_le : ∀ {G : Type} {w : G → ι → ℤ_[p]} {y T θ θ₀ J},
    (∀ F ∈ normalizedWeightLE p _ dep 1 (N * δ),
      (∀ g, F ∈ vanishingOrderGE (ofPadicInt p _ ∘ w g) (normalizedWeight p) (θ * δ)) →
      padicEval (AlgebraicClosure (ZMod p)) dep y F = 0) → P.weightGE 1 N ≤ J →
    (∀ g, P.distributionsAt (w g) T (θ₀ + θ + 1) ≤ J) → P.distributionsAt y T θ₀ ≤ J
  annihilator : RealFiltration L →
    Submodule (AlgebraicClosure (ZMod p)) (JetRing (AlgebraicClosure (ZMod p)) dep)
  annihilator_anti : Antitone annihilator
  annihilator_sup : ∀ U U', annihilator (U ⊔ U') = annihilator U ⊓ annihilator U'
  le_annihilator_distributionsAt : ∀ w {T : Finset (WittIndex dep)} θ,
    IsLowerSet (T : Set (WittIndex dep)) →
    vanishingOrderGE (ofPadicInt p _ ∘ w) ((T : Set (WittIndex dep)).indicator (normalizedWeight p))
      ((T.card * θ + 2 * μ) * δ) ⊓
      normalizedWeightLE p _ dep 1 ((N - μ) * δ) ≤ annihilator (P.distributionsAt w T θ)
  le_annihilator_weightGE : ∀ {ω : ι → ℝ≥0}, ω ≤ 1 → ∀ γ,
    normalizedWeightLE p _ dep (ω ·) ((γ - μ) * δ) ⊓
      normalizedWeightLE p _ dep 1 ((N - μ) * δ) ≤ annihilator (P.weightGE (ω ·.1) γ)
  le_relVal : ∀ {U F} T, padicEval _ dep z F ≠ 0 → F ∈ annihilator U →
    v ≤ relVal (P.distributionsAt z T 0) U

end WittVanishing
