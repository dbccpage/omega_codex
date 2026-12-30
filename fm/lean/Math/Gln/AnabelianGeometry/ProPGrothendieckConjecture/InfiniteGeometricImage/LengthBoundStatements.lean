import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements

noncomputable section
namespace ProPGrothendieck.SO.H
open Filter Topology Matrix ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (G : Subgroup X.E) (Θ : Fam p X.E)
def BoundedByLength : Prop := ∃ (C : ℝ) (A : ℕ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : X.E →* Matrix ι ι ℚ_[p]) N, Continuous ρ → SurfaceGroupOuterActions.C.Up ρ N → ∀ i j, ‖Θ ι ρ i j‖ ≤ C * N ^ A
def OrbitsOfAllRanks : Prop := ∀ d : X.Q, d ≠ 1 → ∀ j, ∃ (O : Subgroup X.Q) (k : ℕ), IsOpenCharacteristicSubgroup O ∧ d ^ p ^ k ∈ O ∧ IR.HasOrbitOfRank G O (d ^ p ^ k) j
def Tr (R : Subgroup X.Q → (X.Q → ℕ → ℂ_[p]) → Prop) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, SurfaceGroupOuterActions.TransformsBy ρ φ → SurfaceGroupOuterActions.IsHomBasisExtendedByZero O φ → IsOpenCharacteristicSubgroup O → R O fun q j => (bc (ρ (X.j q)) * Θ ι ρ ^ j).trace
end
def H1 : Prop := SurfaceGroupOuterActions.ForAllFrattiniTrivialActions fun p _ X => ∀ e : X.E, Tendsto (fun k : ℕ => e ^ p ^ k) atTop (𝓝 1) → ∃ w Θ, SurfaceGroupOuterActions.IsNaturalTensorDerivation X.χ w Θ ∧ SurfaceGroupOuterActions.IsInducedOperator Θ (SurfaceGroupOuterActions.ActionLogarithm e) ∧ BoundedByLength Θ
def H2 : Prop := SurfaceGroupOuterActions.ForAllFrattiniTrivialActions fun _ _ X => ∀ (G : Subgroup X.E) w Θ, X.j.range ≤ G → SurfaceGroupOuterActions.IsNaturalTensorDerivation X.χ w Θ → BoundedByLength Θ → OrbitsOfAllRanks G → (Tr Θ fun _ t => ∀ u ∈ G, ∀ q, t (X.κ u q) = t q) → Tr Θ fun O t => ∀ q ∉ O, ∀ j ≥ 1, t q j = (-w) ^ j
def H3 : Prop := SurfaceGroupOuterActions.ForAllFrattiniTrivialActions fun p _ X => ∀ G : Subgroup X.E, IsClosed (G : Set X.E) → ¬ OrbitsOfAllRanks G → ∃ O d, IsOpenCharacteristicSubgroup O ∧ HoldsForPowersOnAllLayers p (HomologyTrivialStabilizer p (G.map X.κ) O) d
def H4 : Prop := ForallSurfaceGroups fun p _ Y => ∀ (G : Subgroup (MulAut Y.Q)) O, IsCompactOverInner G → IsOpenCharacteristicSubgroup O → (In Y).relIndex (HomologyTrivialStabilizer p G O) ≠ 0 → ∃ U ≤ O, IsOpenCharacteristicSubgroup U ∧ HomologyTrivialStabilizer p G U ≤ U.map MulAut.conj
def H5 : Prop := SurfaceGroupOuterActions.ForAllFrattiniTrivialActions fun p _ X => ∀ (e : X.E) Θ (w : ℂ_[p]) (U : Subgroup X.Q), SurfaceGroupOuterActions.IsInducedOperator Θ (SurfaceGroupOuterActions.ActionLogarithm e) → IsOpen (U : Set X.Q) → (Tr Θ fun O t => ∀ q ∉ O, ∀ j ≥ 1, t q j = w ^ j) →
  ∀ j, ∀ t ∈ FiniteOrderCharacters₂ p U, P.tj (.single (X.κ e) 1) w j t = P.tj (.single (X.κ e) 1) w j (1 : U →* _)
def OfH : Prop := NormalSubgroupNodeGivesNode → H1 → H2 → H3 → H4 → H5 → P.ConstantMomentsOrInnerKernel
end ProPGrothendieck.SO.H
