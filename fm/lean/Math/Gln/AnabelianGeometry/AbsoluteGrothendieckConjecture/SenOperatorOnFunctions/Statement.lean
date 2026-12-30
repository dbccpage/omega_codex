import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Statement
namespace AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def twistedDifference {G A : Type} [Group G] [CommRing A] (ψ : G → A) : List G → (G → A) → A
  | [], h => h 1
  | v :: l, h => twistedDifference ψ l fun y => h (v * y) - ψ v * h y
def IsTwistedJetFunctional {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) (j : ℕ)
    (f : F → ℂ_[p]) : Prop := Continuous f ∧ f 1 = 0 ∧
  (∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, ∀ y,
    f (w * (u * v) * y) - f (w * (u * v)) = f (w * (v * u) * y) - f (w * (v * u))) ∧
  ∀ l : List V, l.length = j → ∀ y, twistedDifference (fun v : V => (ψ v : ℂ_[p])) l (fun z : V => f (z * y) - f z) = 0
def HodgeTateJetsOfOpenSubgroup : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ →
      (∀ j : ℕ, Spd p ρ {f | IsTwistedJetFunctional p V ψ j f}) ∧
      ∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (f : F → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → f ≠ 0 →
        IsTwistedJetFunctional p V ψ 1 f → HasCyclotomicWeightOn p ρ H k f → k = 0 ∨ k = 1
end
end AbsoluteGrothendieck.SenOperatorOnFunctions
