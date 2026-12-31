import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.GaugeStatement
namespace AbsoluteGrothendieck.SenOperatorTraceBound
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]
section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
def dif {A : Type} [AddCommGroup A] : List F → (F → A) → A
  | [], h => h 1
  | v :: l, h => dif l fun y => h (v * y) - h y
def IsJetFunctional (V : Subgroup F) (j : ℕ) (f : F → ℂ_[p]) : Prop := Continuous f ∧ f 1 = 0 ∧
  (∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, ∀ y, f (w * (u * v) * y) - f (w * (u * v)) = f (w * (v * u) * y) - f (w * (v * u))) ∧
  ∀ l : List F, (∀ v ∈ l, v ∈ V) → l.length = j → ∀ y, dif l (fun z => f (z * y) - f z) = 0
def HasCyclotomicWeightOn (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (f : F → ℂ_[p]) : Prop := ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ y,
  f (ρ σ y) = cyclotomicCharPow p σ k * ((σ : padicInertiaSubgroup p) • f y)
def Spd (S : Set (F → ℂ_[p])) : Prop := ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
  ∀ f ∈ S, f ∈ Submodule.span ℂ_[p] {f' | f' ∈ S ∧ ∃ k, HasCyclotomicWeightOn p ρ H k f'}
def HomsOfWeight₂ (V : Subgroup F) (k : ℤ) : Set (V → ℂ_[p]) :=
  {φ | ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ isCyclotomicEigenHom p ρ V H k φ}
def KillsWeightOneIdeal (V : Subgroup F) (f : F → ℂ_[p]) : Prop :=
  ∀ y, (fun v : V => f (v * y) - f v) ∈ Algebra.adjoin ℂ_[p] (HomsOfWeight₂ p ρ V 0)
def KillsWeightOneIdealSq (V : Subgroup F) (f : F → ℂ_[p]) : Prop := ∀ y, (fun v : V => f (v * y) - f v) ∈ Submodule.span ℂ_[p]
  {h | ∃ u ∈ Algebra.adjoin ℂ_[p] (HomsOfWeight₂ p ρ V 0), h = u ∨ ∃ ψ ∈ HomsOfWeight₂ p ρ V 1, h = u * ψ}
end
def BoundStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R0 : ℕ)
    (b0 : Fin R0 → (⊤ : Subgroup F)) (V : Subgroup F) (j : ℕ), IsFreeProPContinuousAction p H0 F ρ b0 → V.Normal → IsOpen (V : Set F) →
    ∃ c : ℝ, ∀ (k : ℕ) (N : Subgroup F) [N.Normal] [Fintype (F ⧸ N)] [DecidableEq (F ⧸ N)],
      (∀ v, v ∈ N ↔ v ∈ V ∧ ∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v) →
      ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup N)) (μ : N → List (Fin R) → ℤ_[p]) (ν : F → (F ⧸ N) × W0 R j → ℤ_[p]),
      IsFreeProPBasis p ⊤ R b → IsMagnusSeries₂ p b μ →
      (∀ (v : N) (q q' : F ⧸ N) w, ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0) →
      ∀ (H : Subgroup (padicInertiaSubgroup p)) B Θ, IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
        (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ y i, ν (ρ σ y) i = ∑ i', B (σ : padicInertiaSubgroup p) i i' * ν y i') →
        isContinuousPadicRep p H B → isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ → ∀ i i', ‖Θ i i'‖ ≤ (p : ℝ) ^ ((k : ℝ) + c)
def SenOperatorBoundFirst : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c, AtCusp p ρ (x c) → ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j,
    Spd p ρ {f | IsJetFunctional p V j f ∧ KillsWeightOneIdeal p ρ V f}
def DepthFourStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c, AtCusp p ρ (x c) →
    Spd p ρ {f | Continuous f ∧ f 1 = 0 ∧ ∀ l : List F, l.length = 4 → dif l f = 0}
def SenOperatorBoundSecond : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c, AtCusp p ρ (x c) → ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j,
    Spd p ρ {f | IsJetFunctional p V j f ∧ KillsWeightOneIdealSq p ρ V f}
def GoodnessStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c, AtCusp p ρ (x c) → ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j,
    Spd p ρ {f | IsJetFunctional p V j f}
end
end AbsoluteGrothendieck.SenOperatorTraceBound
