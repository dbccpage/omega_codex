import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PadicBinomialModP (i : ℕ) (y : ℤ_[p]) : ZMod p := PadicInt.toZMod (Ring.choose y i)

def DistributionReductionModP : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (ν : Dist p X) (R0 : ℝ),
    Rat p ν → BddInd p ν R0 → ν ≠ 0 →
    ∃ (c : ℚ_[p]) (nub : LocallyConstant X (ZMod p) →+ ZMod p), c ≠ 0 ∧ nub ≠ 0 ∧
      (∃ f S, IsInd p f S ∧ ‖c‖ * ‖ν f‖ = 1) ∧
      ∀ f : LocallyConstant X ℤ_[p], ∃ z : ℤ_[p],
        algebraMap ℚ_[p] ℂ_[p] c * ν (f.map fun t : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] (t : ℚ_[p])) =
          algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]) ∧ nub (f.map PadicInt.toZMod) = PadicInt.toZMod z

def PadicBinomialModPNatCast : Prop := ∀ i a : ℕ, PadicBinomialModP p i (a : ℤ_[p]) = (a.choose i : ZMod p)

def PadicBinomialModPLevel : Prop :=
  ∀ N i : ℕ, i < p ^ N → ∀ y y' : ℤ_[p], ‖y - y'‖ ≤ InvPrimePow₂ p N → PadicBinomialModP p i y = PadicBinomialModP p i y'

def PadicBinomialModPSpan : Prop :=
  ∀ (N : ℕ) (g : ℤ_[p] → ZMod p), (∀ y y' : ℤ_[p], ‖y - y'‖ ≤ InvPrimePow₂ p N → g y = g y') →
    ∃ c : ℕ → ZMod p, ∀ y, g y = ∑ i ∈ Finset.range (p ^ N), c i * PadicBinomialModP p i y

def PadicBinomialModPAdd : Prop :=
  ∀ (n k : ℕ) (y z : ℤ_[p]), PadicBinomialModP p k (y + (p : ℤ_[p]) ^ n * z) =
    ∑ j ∈ Finset.range (k / p ^ n + 1), PadicBinomialModP p (k - p ^ n * j) y * PadicBinomialModP p j z

def MergeTwoCoordinatesModP : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X]
    (nub : LocallyConstant (X × ℤ_[p] × ℤ_[p]) (ZMod p) →+ ZMod p),
    (∀ (n : ℕ) (g : LocallyConstant (X × ℤ_[p]) (ZMod p)),
      nub (g.comap ⟨fun w => (w.1, w.2.1 + (p : ℤ_[p]) ^ n * w.2.2), by fun_prop⟩) = 0) →
    nub = 0

end
end AbsoluteGrothendieck.SecondMomentDistributions
