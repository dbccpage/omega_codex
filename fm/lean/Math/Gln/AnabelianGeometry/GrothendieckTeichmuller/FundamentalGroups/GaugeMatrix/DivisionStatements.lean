import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Hypotheses

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

def DivisionPairsMatrixRelation : Prop := ∀ (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K), Odd L → x.1.1 = x'.1.1 →
  x.1.2 = (L : ℝ) • x'.1.2 → ∀ q ∈ e.DivisionRelation L x x', profinitePathMap (fg .inl) q.1 = profinitePathMap (fg .inl) q.2 ∧
    ∀ i, aff ((L : ProfiniteIntegerRing₂) • 1) 0 * e.om x i q.1 = e.om x' i q.2 * aff ((L : ProfiniteIntegerRing₂) • 1) 0

def GaugePreservesDivisionDomain : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (L : ℕ) (x x' : X K) c, Odd L → x.1.1 = x'.1.1 →
  x.1.2 = (L : ℝ) • x'.1.2 → f.E x c → ∀ y ∈ Prod.fst '' f.DivisionRelation L x x', tr B c c y ∈ Prod.fst '' f.DivisionRelation L x x'

def GaugePreservesDivisionKernel : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (L : ℕ) (x x' : X K) c, Odd L → x.1.1 = x'.1.1 →
  x.1.2 = (L : ℝ) • x'.1.2 → f.E x c → ∀ a, (a, 1) ∈ f.DivisionRelation L x x' → (tr B c c a, 1) ∈ f.DivisionRelation L x x'

def InducedMapTwistConjugatePower : Prop := ∀ m B (f : FixedUniformizationData m B) (K : Type) [Finite K] (L : ℕ) (x x' : X K) c, Odd L → x.1.1 = x'.1.1 →
  x.1.2 = (L : ℝ) • x'.1.2 → f.E x c → ∀ (u : K) (w : Option (Fin 3 ⊕ K)) (g : G (MM K)), IsPairTwist (.inr u) w (f.Wm K x') g →
    ∃ a b, (a, g) ∈ f.DivisionRelation L x x' ∧ (tr B c c a, b) ∈ f.DivisionRelation L x x' ∧ ∃ c0 ∈ ProfiniteFundamentalGroup (f.Wm K x'), b = c0 * lp g m * c0⁻¹

end PadicSections.GrothendieckTeichmullerTheory.R
