import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.Statement
namespace AbsoluteGrothendieck.ConfigurationProductFibres
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section

def Sys {e m : ℕ} (g : Fin e → Fin m → Fin m → ℝ) (c : ℝ) : Prop :=
  (∀ s, Depth (g s)) ∧ 0 < c ∧ ∀ i j, i ≠ j → ∑ s, g s i j = c
def hh (n : ℕ) : ℝ := 1 + Real.log (((n : ℝ) - 2) / 2) / 4
def IsLaminarWeightedFamily {e : ℕ} {Y ι : Type} [Fintype Y] [Fintype ι] (col : ι → Fin e) (I : ι → Finset Y)
    (a : ι → ℝ) (lam : Y → ℝ) : Prop :=
  (∀ k, 0 ≤ a k) ∧ (∀ y, 0 ≤ lam y) ∧ (∃ y, 0 < lam y) ∧
  (∀ k, 2 ≤ (I k).card ∧ 2 * (I k).card ≤ Fintype.card Y) ∧
  (∀ k k', col k = col k' → Disjoint (I k) (I k') ∨ I k ⊆ I k' ∨ I k' ⊆ I k) ∧
  ∀ z z' : Y → ℝ, ∑ y, z y = 0 → ∑ y, z' y = 0 →
    ∑ k, a k * ((∑ y ∈ I k, z y) * ∑ y ∈ I k, z' y) = ∑ y, lam y * (z y * z' y)

def DepthSystemSmallColourBound : Prop := ∀ (e m : ℕ) (g : Fin e → Fin m → Fin m → ℝ) (c : ℝ), Sys g c → 2 ≤ m →
  3 ≤ e ∧ (e = 3 → m ≤ 4)
def DepthSystemRestriction : Prop := ∀ (e m m' : ℕ) (g : Fin e → Fin m → Fin m → ℝ) (c : ℝ), Sys g c → 3 ≤ m' → m' ≤ m →
  ∃ (g' : Fin e → Fin m' → Fin m' → ℝ) (c' : ℝ), Sys g' c'
def DepthSystemClusterDecomposition : Prop := ∀ (e m : ℕ) (g : Fin e → Fin m → Fin m → ℝ) (c : ℝ), Sys g c → 2 ≤ m →
  ∃ (ι : Type) (_ : Fintype ι) (col : ι → Fin e) (I : ι → Finset (Option (Fin m))) (a : ι → ℝ)
    (lam : Option (Fin m) → ℝ), IsLaminarWeightedFamily col I a lam
def ChainTestVectorExists : Prop := ∀ (Y : Type) [Fintype Y] (C : Finset (Finset Y)), 4 ≤ Fintype.card Y →
  (∀ I ∈ C, 2 ≤ I.card ∧ 2 * I.card ≤ Fintype.card Y) → (∀ I ∈ C, ∀ J ∈ C, I ⊆ J ∨ J ⊆ I) →
  ∃ z : Y → ℝ, ∑ y, z y = 0 ∧ ∑ y, z y ^ 2 ≤ hh (Fintype.card Y) ∧
    ∀ I ∈ C, (∑ y ∈ I, z y) ^ 2 = I.card * (1 - (I.card : ℝ) / Fintype.card Y)
def WeightedClusterFamilyBound : Prop := ChainTestVectorExists → ∀ (e : ℕ) (Y ι : Type) [Fintype Y] [Fintype ι] (col : ι → Fin e)
    (I : ι → Finset Y) (a : ι → ℝ) (lam : Y → ℝ), 4 ≤ Fintype.card Y → IsLaminarWeightedFamily col I a lam →
    ((Fintype.card Y : ℝ) - 1) ^ 2 ≤ (Fintype.card Y : ℝ) * (2 * e ^ 2 + e) * hh (Fintype.card Y)

variable (p : ℕ) [Fact p.Prime]
def LM_Cut : Prop := ∀ (h : ℕ) (f g : MvPowerSeries (Fin h) ℚ_[p]), MvPowerSeries.constantCoeff f = 1 →
  MvPowerSeries.constantCoeff g = 1 → formalLogarithm p (f * g) = formalLogarithm p f + formalLogarithm p g
def FormalLogarithmLowestTerm : Prop := ∀ (h j : ℕ) (u : MvPowerSeries (Fin h) ℚ_[p]), 1 ≤ j → (j : ℕ∞) ≤ u.order →
  ((j + 1 : ℕ) : ℕ∞) ≤ (formalLogarithm p (1 + u) - u).order ∧
    ((j + 1 : ℕ) : ℕ∞) ≤ (frob p u - (p : ℚ_[p]) ^ j • u).order
def FormalLogarithmIntegrality : Prop := LM_Cut p → ∀ (h : ℕ) (f : MvPowerSeries (Fin h) ℤ_[p]),
  MvPowerSeries.constantCoeff f = 1 → ∃ μ : MvPowerSeries (Fin h) ℤ_[p],
    (p : ℚ_[p]) • μ.map PadicInt.Coe.ringHom =
      (p : ℚ_[p]) • formalLogarithm p (f.map PadicInt.Coe.ringHom) - formalLogarithm p (frob p (f.map PadicInt.Coe.ringHom))

def NonProcyclicIndependentCharacters : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (N : Subgroup F),
    ProP p F → SurfSys p ⊤ g a b → IsClosed (N : Set F) → (¬ ∃ c : F, N ≤ Cyc c) →
    ∃ (U : Subgroup F) (L L' : F → ℤ_[p]) (x y : F), IsOpen (U : Set F) ∧ N ≤ U ∧ IsHom p U L ∧
      IsHom p U L' ∧ x ∈ N ∧ y ∈ N ∧ L x * L' y ≠ L y * L' x
def InfinitelyManyProcyclicClasses : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (N U : Subgroup F)
    (L L' : F → ℤ_[p]) (x y : F), ProP p F → SurfSys p ⊤ g a b → IsClosed (N : Set F) →
    IsOpen (U : Set F) → N ≤ U → IsHom p U L → IsHom p U L' → x ∈ N → y ∈ N → L x * L' y ≠ L y * L' x →
    ∀ k : ℕ, ∃ c : Fin k → F, (∀ i, MaxCyc (c i)) ∧ (∀ i j, i ≠ j → ¬ ConjCyc (c i) (c j)) ∧
      ∀ i, ∃ M : ℕ, 0 < M ∧ c i ^ M ∈ N
def OrthogonalityTransferNormalOpen : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (W U : Subgroup F), ProP p F → IsOpen (W : Set F) →
    IsOpen (U : Set F) → U.Normal → U ≤ W → ∀ (g g' : ℕ) (a b : Fin g → W) (a' b' : Fin g' → U),
    SurfSys p W g a b → SurfSys p U g' a' b' → ∀ y y' : F, y ∈ U → y' ∈ U →
    (∀ s : F, Orth p a' b' y (s⁻¹ * y' * s) ∧ Orth p a' b' (s⁻¹ * y' * s) y ∧
      Orth p a' b' y' (s⁻¹ * y * s) ∧ Orth p a' b' (s⁻¹ * y * s) y') → Orth p a b y y'
end
end AbsoluteGrothendieck.ConfigurationProductFibres
