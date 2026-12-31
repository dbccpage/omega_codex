import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement
namespace AbsoluteGrothendieck.ConfigurationProductFibres
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section

def Big (e n : ℕ) : Prop := (e ≤ 2 ∧ 4 ≤ n) ∨ (e = 3 ∧ 6 ≤ n) ∨ ∃ n0 : ℕ, 4 ≤ n0 ∧ n0 ≤ n ∧
  (n0 : ℝ) * (2 * e ^ 2 + e) * (1 + Real.log (((n0 : ℝ) - 2) / 2) / 4) < ((n0 : ℝ) - 1) ^ 2
def Depth {m : ℕ} (g : Fin m → Fin m → ℝ) : Prop :=
  (∀ i j, g i j = g j i) ∧ (∀ i j, i ≠ j → 0 ≤ g i j) ∧ (∃ i j, i ≠ j ∧ g i j = 0) ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → min (g i j) (g j k) ≤ g i k
def DepthSumLemma : Prop := ∀ (e m : ℕ) (g : Fin e → Fin m → Fin m → ℝ) (c : ℝ), (∀ s, Depth (g s)) → 0 < c →
  2 ≤ m → (∀ i j, i ≠ j → ∑ s, g s i j = c) → ¬ Big e (m + 1)
def ConfigurationProductFiniteFibres : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (e m : ℕ) (d : Fin (m + 2) → Fin (m + 2) → Ω),
  Big e (m + 3) → {x : Fin e → Fin (m + 2) → Ω | (∀ s, x s 0 = 0 ∧ x s 1 = 1 ∧ Function.Injective (x s)) ∧
    ∀ i j, i < j → ∏ s, (x s j - x s i) = d i j}.Finite

variable (p : ℕ) [Fact p.Prime]
def OrthogonalClosedSubgroupProcyclic : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (N : Subgroup F),
    ProP p F → SurfSys p ⊤ g a b → IsClosed (N : Set F) →
    (∀ W : Subgroup F, IsOpen (W : Set F) → ∃ U : Subgroup F, U.Normal ∧ IsOpen (U : Set F) ∧ U ≤ W ∧
      ∀ (g' : ℕ) (a' b' : Fin g' → U), SurfSys p U g' a' b' → ∀ (s s' y y' : F), y ∈ U → y' ∈ U →
        s⁻¹ * y * s ∈ N → s'⁻¹ * y' * s' ∈ N → Orth p a' b' y y') → ∃ c : F, N ≤ Cyc c

def formalLogarithm {h : ℕ} (f : MvPowerSeries (Fin h) ℚ_[p]) : MvPowerSeries (Fin h) ℚ_[p] :=
  (PowerSeries.mk fun k => if k = 0 then (0 : ℚ_[p]) else (-1) ^ (k + 1) / k).subst (f - 1)
def frob {h : ℕ} (f : MvPowerSeries (Fin h) ℚ_[p]) : MvPowerSeries (Fin h) ℚ_[p] :=
  MvPowerSeries.subst (fun i => (1 + MvPowerSeries.X i : MvPowerSeries (Fin h) ℚ_[p]) ^ p - 1) f
def FrobeniusLogBijective : Prop := ∀ h : ℕ,
  (∀ f : MvPowerSeries (Fin h) ℤ_[p], MvPowerSeries.constantCoeff f = 1 →
    ∃ μ : MvPowerSeries (Fin h) ℤ_[p], 2 ≤ μ.order ∧
      (p : ℚ_[p]) • μ.map PadicInt.Coe.ringHom =
        (p : ℚ_[p]) • formalLogarithm p (f.map PadicInt.Coe.ringHom) - formalLogarithm p (frob p (f.map PadicInt.Coe.ringHom))) ∧
  ∀ μ : MvPowerSeries (Fin h) ℤ_[p], 2 ≤ μ.order → ∃! f : MvPowerSeries (Fin h) ℤ_[p],
    2 ≤ (f - 1).order ∧ (p : ℚ_[p]) • μ.map PadicInt.Coe.ringHom =
      (p : ℚ_[p]) • formalLogarithm p (f.map PadicInt.Coe.ringHom) - formalLogarithm p (frob p (f.map PadicInt.Coe.ringHom))
end
end AbsoluteGrothendieck.ConfigurationProductFibres
