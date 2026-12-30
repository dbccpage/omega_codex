import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CycleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.ColumnOperator

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine MvPowerSeries
open AbsoluteGrothendieck.L0 (form shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ}
def md (L : LeafModule₂ p CC m h R f) (u : Fin R → PS m CC) : LeafModule₂ p CC m h R f :=
  { L with T := fun r l => L.T r l - u r * L.d l }
def IsSemisimpleOnCycleJets (L : LeafModule₂ p CC m h R f) : Prop := ∀ j : ℕ, ∃ l : List ℤ, l.Nodup ∧ ∀ v : Fin R → PS m CC,
  ∑ r : Fin R, v r * L.d r = 0 → l.foldr (fun (a : ℤ) x => k1_A L x - (a : CC) • x) v ∈ k1_S L j
def IsSemisimpleOnAllJets (L : LeafModule₂ p CC m h R f) : Prop := ∀ j : ℕ, ∃ l : List ℤ, l.Nodup ∧ ∀ v : Fin R → PS m CC,
  l.foldr (fun (a : ℤ) x => k1_A L x - (a : CC) • x) v ∈ k1_S L j
def IsLeafEigenComplex (L : LeafModule₂ p CC m h R f) : Prop :=
  (∀ r : Fin R, ∑ l : Fin R, L.T l r * L.d l = WeightedEulerOperator L.w (L.d r)) ∧ (∀ k : Fin f, ∑ r : Fin R, L.ρ k r * L.d r = 0) ∧
  (∀ k : Fin f, ∃ μ : PS m CC, ∀ r : Fin R, WeightedEulerOperator L.w (L.ρ k r) + ∑ l : Fin R, L.T r l * L.ρ k l = μ * L.ρ k r) ∧
  ∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → PS m CC, ∀ l : Fin f,
    ∑ i : Fin R, u i * L.ρ l i = if l = k then L.d r else 0
end
variable (p)

def ExistsSemisimpleCorrection : Prop := ∀ (m h R f : ℕ) (L : LeafModule₂ p ℂ_[p] m h R f), IsLeafEigenComplex L → IsSemisimpleOnCycleJets L →
    ((∃ r : Fin R, IsUnit (L.d r)) ∨ (2 ≤ m ∧ (∀ r : Fin R, constantCoeff (L.d r) = 0) ∧
      ∀ i : Fin (m + 1), ∃ e : Fin R → PS m ℂ_[p], ∑ r : Fin R, e r * L.d r = X i)) →
    ∃ u : Fin R → PS m ℂ_[p], ∑ r : Fin R, u r * L.d r = 0 ∧ IsSemisimpleOnAllJets (md L u)

def IsMaximalLeafBasis (M : Dat p) {m : ℕ} (b : Fin (m + 1) → Fin M.h → ℂ_[p]) (w : Fin (m + 1) → ℤ) : Prop :=
  w 0 = 1 ∧ LinearIndependent ℂ_[p] b ∧ (∀ i : Fin (m + 1), w i ≠ 0 ∧ WtF p M.act (w i) (b i)) ∧
    ∀ (k : ℤ) (c : Fin M.h → ℂ_[p]), k ≠ 0 → WtF p M.act k c → c ∈ Submodule.span ℂ_[p] (Set.range b)
def lfb (M : Dat p) {m : ℕ} (b : Fin (m + 1) → Fin M.h → ℂ_[p]) (w : Fin (m + 1) → ℤ) (ζ : Fin M.h → ℂ_[p]) :
    LeafModule₂ p ℂ_[p] m M.h M.R M.f := M.lfF (shift p ζ) (RingHom.id _) (fun i a => form (b i) a) w

def EigenbasesOnLinesAndPlanes : Prop := ExistsSemisimpleCorrection p → ∀ (M : Dat p) (m : ℕ) (b : Fin (m + 1) → Fin M.h → ℂ_[p]) (w : Fin (m + 1) → ℤ),
    Fib p M → IsMaximalLeafBasis p M b w → 2 ≤ m →
    (∀ ζ : Fin M.h → ℂ_[p], (∃ k : ℕ, ∀ i : Fin M.h, ζ i ^ p ^ k = 1) → IsSemisimpleOnCycleJets (lfb p M b w ζ)) →
    M.L1 ∧ ∀ c : ℕ, 1 ≤ c →
      M.L2 c (Module.finrank ℂ_[p] (Module.End.eigenspace (Matrix.toLin' M.N) (-(c : ℂ_[p]))) - 1)
def MaximalLeafCycleJetsSemisimple : Prop := ∀ (X : Ctx p) (M : Mod X) (m : ℕ) (b : Fin (m + 1) → Fin M.h → ℂ_[p]) (w : Fin (m + 1) → ℤ),
    J1 p X.ρ → IsMaximalLeafBasis p M.toDat b w →
    ∀ ζ : Fin M.h → ℂ_[p], (∃ k : ℕ, ∀ i : Fin M.h, ζ i ^ p ^ k = 1) → IsSemisimpleOnCycleJets (lfb p M.toDat b w ζ)

end
end AbsoluteGrothendieck.UniformWeights
