import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HLe PLe WtF Dat)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Dom {CC : Type} [NontriviallyNormedField CC] {h : ℕ} (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (r : Fin 2 → ℝ) : Prop :=
  ∀ a, r 1 * ‖β 1 a‖ ≤ r 0 * ‖β 0 a‖

def Seq (M : Dat p) (lam : Fin M.h → ℂ_[p]) {CC : Type} [NontriviallyNormedField CC] (io : ℂ_[p] →+* CC)
    (β : Fin 2 → (Fin M.h → ℤ_[p]) → CC) (r0 l0 : Fin M.R) (zz : ℕ → Fin M.R → LeafSeriesFractionField 1 CC) : Prop :=
  (∀ i, zz 0 i = ik (MvPowerSeries.X 0 * onL io β (zA p (kos p M.δ r0 l0 i)))) ∧
  ∀ j i, sK 1 CC * zz (j + 1) i = EulerDerivationFractionField ![1, 0] (zz j i) +
    ∑ l, ik (onL io β (M.T i l)) * zz j l + ik (onL io β (OpenSubgroupModule.lg p lam)) * zz j i - zz j i

def SkewMatrixWedgeFactorization : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h R : ℕ) (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (r : Fin 2 → ℝ)
    (δ : Fin R → Fin h → ℤ_[p]) (ρ : Fin R → PS 1 CC) (ε : Fin R → Fin R → PS 1 CC), LeafAlmostInvariantDescent.Lin io β →
    LinearIndependent CC β → Gen β r → Dom p β r → (∀ a, ∃ c : Fin R → ℤ_[p], a = ∑ i, c i • δ i) →
    (∀ i, ρ i ∈ CharacterSumFunctions β Set.univ r) → ∑ i, (br β (δ i) - 1) * ρ i = 0 →
    (∀ k, ∃ u : Fin R → PS 1 CC, (∀ i, u i ∈ CharacterSumFunctions β Set.univ r) ∧ ∑ i, u i * ρ i = br β (δ k) - 1) →
    (∀ i, MvPowerSeries.constantCoeff (ρ i) = 0) →
    ∑ i, β 0 (δ i) * MvPowerSeries.coeff (Finsupp.single 1 1) (ρ i) ≠ 0 →
    (∀ i j, ε i j ∈ CharacterSumFunctions β Set.univ r ∧ ε i j = - ε j i) →
    (∀ i j k, ε i j * ρ k + ε j k * ρ i + ε k i * ρ j = 0) → (∀ j, ∑ i, (br β (δ i) - 1) * ε i j = 0) →
    ∃ w : Fin R → PS 1 CC, (∀ i, w i ∈ CharacterSumFunctions β Set.univ r) ∧ ∑ i, (br β (δ i) - 1) * w i = 0 ∧
      ∀ i j, ε i j = w i * ρ j - w j * ρ i

def Pole_Cut : Prop := ∀ (h R n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin 1 → Fin R → padicIntMvPowerSeries p h) lam (H : IsCuspSplittingData p n act N U T δ ρ lam)
    (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    (io : ℂ_[p] →+* CC) (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (r : Fin 2 → ℝ), H.dat.Tan io β ![1, 0] → Gen β r →
    Dom p β r → ∀ (r0 l0 : Fin R) (zz : ℕ → Fin R → LeafSeriesFractionField 1 CC), Seq p H.dat lam io β r0 l0 zz →
    ∀ (j : ℕ) (i i' : Fin R), ∃ g ∈ CharacterSumFunctions β Set.univ r,
      zz j i * ik (onL io β (zA p (ρ 0 i'))) - zz j i' * ik (onL io β (zA p (ρ 0 i))) = ik g
def Pole_Of : Prop := Gen_Cut p → Pole_Cut p

def PlaneSmallPolynomialBound : Prop := ∀ (h R n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin 1 → Fin R → padicIntMvPowerSeries p h) lam (H : IsCuspSplittingData p n act N U T δ ρ lam) (g e : ℕ) (G : GaussField₂ p g)
    (c : Fin g → Fin h → ℂ_[p]) (b : Fin e → Fin h → ℂ_[p]) (υ : Fin e → G.CC)
    (β : Fin 2 → (Fin h → ℤ_[p]) → G.CC), c ≠ 0 → (∀ k, WtF p act 1 (c k)) → (∀ l, WtF p act 0 (b l)) →
    LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b) →
    (∀ a, β 0 a = ∑ k, G.θ k * G.io (form (c k) a)) → (∀ a, β 1 a = ∑ l, υ l * G.io (form (b l) a)) → β 1 ≠ 0 →
    (∃ c0 : ℝ, 0 < c0 ∧ ∀ a, c0 * ‖a‖ ≤ ‖β 0 a‖) →
    ∀ μ r0 : ℝ, 0 < μ → ∃ (Γ : Finset G.CC) (r : Fin 2 → ℝ), (∀ i, r0 ≤ r i) ∧ Gen β r ∧ Dom p β r ∧
      ∀ (r0 l0 : Fin R) (zz : ℕ → Fin R → LeafSeriesFractionField 1 G.CC) (ε : ℕ → Fin R → Fin R → PS 1 G.CC),
        Seq p H.dat lam G.io β r0 l0 zz →
        (∀ j i i', ε j i i' ∈ CharacterSumFunctions β Set.univ r ∧ zz j i * ik (onL G.io β (zA p (ρ 0 i'))) -
          zz j i' * ik (onL G.io β (zA p (ρ 0 i))) = ik (ε j i i')) →
        ∃ K : ℝ, ∀ (P : Polynomial G.CC) (B : ℝ), 0 ≤ B → PLe Γ μ P B → ∀ i i',
          HLe β r (P.sum fun j a => MvPowerSeries.C a * ε j i i') (K * B)
def PlaneSmallPolynomialImplication : Prop := L1_Cut p → S_Cut p → RowsToColumnsTransfer p → PlaneSmallPolynomialBound p

end
end AbsoluteGrothendieck.ClosedSurfaceClasses
