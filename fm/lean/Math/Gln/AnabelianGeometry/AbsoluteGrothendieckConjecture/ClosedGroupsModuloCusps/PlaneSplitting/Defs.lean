import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DominationStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HolomorphicFunctions HLe PLe WtF Dat)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br GenericAtAllScales pr)
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg Src)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Fam {CC : Type} [NontriviallyNormedField CC] {h R : ℕ} (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (r : Fin 2 → ℝ)
    (T : Matrix (Fin R) (Fin R) (PS 1 CC)) (d ρ : Fin R → PS 1 CC) (η : Fin R → Fin R → Fin R → PS 1 CC)
    (XX : Finset CC) : Prop :=
  ∃ (N : ℕ) (w : Fin N → Fin R → PS 1 CC) (xs : Fin N → CC),
    (∀ j, xs j ∈ XX ∧ (∀ i, w j i ∈ CharacterSumFunctions β Set.univ r) ∧ ∑ i, d i * w j i = 0 ∧
      wg ρ (fun i => WeightedEulerOperator ![1, 0] (w j i) + (T *ᵥ w j) i -
        (1 + MvPowerSeries.C (xs j) * MvPowerSeries.X 0) * w j i) = 0) ∧
    ∀ r0 l0 : Fin R, ∃ f : Fin N → PS 1 CC, (∀ j, f j ∈ CharacterSumFunctions β Set.univ r) ∧
      wg ρ ((MvPowerSeries.X 0 : PS 1 CC) • η r0 l0 - ∑ j, f j • w j) = 0

def Diag_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h k k' q : ℕ) (β : Fin 2 → (Fin h → ℤ_[p]) → CC)
    (r : Fin 2 → ℝ) (A : Matrix (Fin k) (Fin k) (PS 1 CC)) (L : Matrix (Fin k') (Fin k) (PS 1 CC))
    (v : Fin k → PS 1 CC) (w : Fin q → Fin k → PS 1 CC) (x : Fin q → CC) (a : Fin q → PS 1 CC),
    LeafAlmostInvariantDescent.Lin io β → Gen β r → Dom p β r → (∀ i j, A i j ∈ CharacterSumFunctions β Set.univ r) → (∀ i j, L i j ∈ CharacterSumFunctions β Set.univ r) →
    (∀ i, v i ∈ CharacterSumFunctions β Set.univ r) →
    (∀ j, a j ∈ HolomorphicFunctions β r ∧ (∀ i, w j i ∈ HolomorphicFunctions β r) ∧ L *ᵥ w j = 0 ∧
      ∀ i, WeightedEulerOperator ![1, 0] (w j i) + (A *ᵥ w j) i = MvPowerSeries.C (x j) * MvPowerSeries.X 0 * w j i) →
    v = ∑ j, a j • w j →
    ∃ (q' : ℕ) (w' : Fin q' → Fin k → PS 1 CC) (x' : Fin q' → CC) (a' : Fin q' → PS 1 CC),
      (∀ j, a' j ∈ CharacterSumFunctions β Set.univ r ∧ (∀ i, w' j i ∈ CharacterSumFunctions β Set.univ r) ∧ L *ᵥ w' j = 0 ∧
        ∀ i, WeightedEulerOperator ![1, 0] (w' j i) + (A *ᵥ w' j) i = MvPowerSeries.C (x' j) * MvPowerSeries.X 0 * w' j i) ∧
      v = ∑ j, a' j • w' j

section
variable {p} {X : Up.L0.Ctx p} {M : Up.L0.Mod X} {z : Up.L0.Pt M} (s : Src z)
def bt : Fin 2 → (Fin M.h → ℤ_[p]) → s.G.CC := ![s.β, s.γ]
def restrictToPlane (f : padicComplexPowerSeries p M.h) : PS 1 s.G.CC := onL s.G.io (bt s) f
def Mid (c : Fin M.R → padicIntMvPowerSeries p M.h) (r : Fin 2 → ℝ) : Prop :=
  ∀ x : s.G.CC, ∃ XX : Finset s.G.CC, (∀ y ∈ XX, ∀ y' ∈ XX, Eqv s.β y y' → y = y') ∧
    (∀ y ∈ XX, Eqv s.β x y → y = x) ∧ ∀ n : ℕ,
    Fam p (bt s) (pr p n r) (M.T.map (restrictToPlane s) + Matrix.diagonal fun _ => restrictToPlane s (OpenSubgroupModule.lg p M.lam))
      (fun i => br (bt s) (s.δ i) - 1) (fun i => restrictToPlane s (zA p (c i)))
      (fun r0 l0 i => restrictToPlane s (zA p (kos p s.δ r0 l0 i))) XX
end

def PlaneEigenvectorFamiliesExist (Q : Prop → Prop) : Prop := ∀ (X : Up.L0.Ctx p) (M : Up.L0.Mod X) (z : Up.L0.Pt M) (s : Src z) (H : Subgroup s.Γ),
    s.IsPlaneBase H → s.OnP → ∀ (g : ℕ) (α β : Fin g → M.V) (y : Fin 1 → M.V) (cu : Fin M.R → ConstantClassPlane.IteratedPowerSeries s.G.CC),
    AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y → cu = (fun r : Fin M.R => s.iwasawaToPlane (M.D (y 0) r)) →
    ConstantClassPlane.ThP s.T cu = cu → (s.γ = 0 ∨ ∑ r : Fin M.R, s.β (s.δ r) * ConstantClassPlane.co (cu r) 0 1 ≠ 0) → Q (s.γ = 0) →
    ∀ r : Fin 2 → ℝ, GenericAtAllScales (bt s) r → Dom p (bt s) r → Mid s (M.D (y 0)) r
def DegeneratePlaneFamiliesExist : Prop := PlaneEigenvectorFamiliesExist p id
def NondegeneratePlaneFamiliesExist : Prop := PlaneEigenvectorFamiliesExist p Not
def Fin_Cut : Prop := Dat_Cut p → Bd_Cut p → DegeneratePlaneFamiliesExist p → NondegeneratePlaneFamiliesExist p → Up.ConstantClassPlane.PlaneSplittingModCuspVector p

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
