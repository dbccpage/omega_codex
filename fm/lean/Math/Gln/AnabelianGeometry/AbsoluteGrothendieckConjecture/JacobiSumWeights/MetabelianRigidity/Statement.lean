import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.Statement
import Gln.AnabelianGeometry.TameKummerData.MarkedActionsRankTwo
import Gln.AnabelianGeometry.TameKummerData.MarkedActions.MetabelianRelation

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev cyclotomicCharRestrict (H0 : Subgroup (padicInertiaSubgroup p)) : H0 →* ℤ_[p]ˣ := (inertiaCyclotomicChar p).comp H0.subtype

abbrev padicIntPowerSeriesTwo : Type := MvPowerSeries (Fin 2) ℤ_[p]

def cyclotomicInfiniteImage : Prop :=
  ∀ H0 : Subgroup (padicInertiaSubgroup p), IsOpen (H0 : Set (padicInertiaSubgroup p)) →
    TameKummerData.S6ChiInf (cyclotomicCharRestrict p H0) ∧ TameKummerData.aGrp (cyclotomicCharRestrict p H0) ⊤

def isMagnusModelIso {F : Type} [Group F] [TopologicalSpace F] (x y : F)
    (Φ : F → TameKummerData.NoncommPadicPowerSeries p (Fin 2)) : Prop :=
  (∀ u, Φ u ∈ TameKummerData.NoncommPadicPowerSeries.F p (Fin 2)) ∧ (∀ g ∈ TameKummerData.NoncommPadicPowerSeries.F p (Fin 2), ∃ u, Φ u = g) ∧
  Function.Injective Φ ∧ Φ 1 = (TameKummerData.NoncommPadicPowerSeries.one : TameKummerData.NoncommPadicPowerSeries p (Fin 2)) ∧
  (∀ u v, Φ (u * v) = TameKummerData.NoncommPadicPowerSeries.mul (Φ u) (Φ v)) ∧ (∀ u, Φ u⁻¹ = TameKummerData.NoncommPadicPowerSeries.inv (Φ u)) ∧
  Φ x = TameKummerData.NoncommPadicPowerSeries.gen (0 : Fin 2) ∧ Φ y = TameKummerData.NoncommPadicPowerSeries.gen (1 : Fin 2) ∧
  Φ (x * y)⁻¹ = (TameKummerData.twoFiniteCusps.xoo p : TameKummerData.NoncommPadicPowerSeries p (Fin 2)) ∧
  (∀ w : List (Fin 2), Continuous fun u => Φ u w) ∧
  ∀ A : F →* F, Continuous A → ∀ u,
    Φ (A u) = TameKummerData.NoncommPadicPowerSeries.subst (fun c : Fin 2 => Φ (A (![x, y] c))) (Φ u)

def freeProPMagnusModel : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (x y : F), isFreeProPOnPair p F x y →
      ∃ Φ : F → TameKummerData.NoncommPadicPowerSeries p (Fin 2), isMagnusModelIso p x y Φ

def isNormalisedAction {G : Type} [Group G] (chi : G →* ℤ_[p]ˣ) (ρJ : G → TameKummerData.twoFiniteCusps.End' p) : Prop :=
  ∀ σ : G, ∃ a ∈ TameKummerData.NoncommPadicPowerSeries.F p (Fin 2),
    ρJ σ (TameKummerData.NoncommPadicPowerSeries.gen (1 : Fin 2)) =
      TameKummerData.NoncommPadicPowerSeries.conj a (TameKummerData.NoncommPadicPowerSeries.padicIntPow (TameKummerData.NoncommPadicPowerSeries.gen (1 : Fin 2)) (chi σ : ℤ_[p])) ∧
    a [0] = 0

def normalisationTransport : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F)
    (Φ : F → TameKummerData.NoncommPadicPowerSeries p (Fin 2)),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → isMagnusModelIso p x y Φ →
    ∃ (γ : H0 → F) (ρJ : H0 → TameKummerData.twoFiniteCusps.End' p), TameKummerData.twoFiniteCusps.Marked (cyclotomicCharRestrict p H0) ⊤ ρJ ∧
      isNormalisedAction p (cyclotomicCharRestrict p H0) ρJ ∧ ∀ σ u, ρJ σ (Φ u) = Φ (γ σ * ρ σ u * (γ σ)⁻¹)

def normalisedActionsAgreeModSq : Prop :=
  ∀ (G : Type) [Group G] (chi : G →* ℤ_[p]ˣ) (ρJ ρJ' : G → TameKummerData.twoFiniteCusps.End' p),
    TameKummerData.twoFiniteCusps.Marked chi ⊤ ρJ → TameKummerData.twoFiniteCusps.Marked chi ⊤ ρJ' → isNormalisedAction p chi ρJ → isNormalisedAction p chi ρJ' →
      TameKummerData.S6Close TameKummerData.twoFiniteCusps ⊤ ρJ ρJ'

def scalarCocycleSenFiniteness : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F)
    (ρ ρ' : H0 →* MulAut F) (ζ : ℕ → ℂ_[p]) (h : ℤ_[p]ˣ) (Φ : F → TameKummerData.NoncommPadicPowerSeries p (Fin 2))
    (γ γ' : H0 → F) (ρJ ρJ' : H0 → TameKummerData.twoFiniteCusps.End' p) (D : TameKummerData.G5Data (padicIntPowerSeriesTwo p))
    (μ : H0 → padicIntPowerSeriesTwo p),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → isMarkedHodgeTateFreeProPAction p H0 F x y ρ' → isCompatiblePrimitiveRootSystem₂ p ζ →
    hasJacobiSumWeights p ρ x y ζ h → hasJacobiSumWeights p ρ' x y ζ h → isMagnusModelIso p x y Φ →
    (D.T0 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 0 → (D.T1 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 1 →
    TameKummerData.twoFiniteCusps.Marked (cyclotomicCharRestrict p H0) ⊤ ρJ → TameKummerData.twoFiniteCusps.Marked (cyclotomicCharRestrict p H0) ⊤ ρJ' →
    (∀ σ u, ρJ σ (Φ u) = Φ (γ σ * ρ σ u * (γ σ)⁻¹)) →
    (∀ σ u, ρJ' σ (Φ u) = Φ (γ' σ * ρ' σ u * (γ' σ)⁻¹)) →
    TameKummerData.S6Close TameKummerData.twoFiniteCusps ⊤ ρJ ρJ' → (∀ σ, TameKummerData.aMuIs D ρJ ρJ' σ (μ σ)) →
    ∀ m : ℕ, ∃ S : Finset (TameKummerData.PadicBivariateSeries p), ∀ s : H0,
      ‖(((cyclotomicCharRestrict p H0 s : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) →
      ∃ t ∈ S, TameKummerData.InJ p m (MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (μ s) - t)

def magnusSubstitutionAutomorphism : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (Φ : F → TameKummerData.NoncommPadicPowerSeries p (Fin 2))
    (D : TameKummerData.G5Data (padicIntPowerSeriesTwo p)),
    isFreeProPOnPair p F x y → isMagnusModelIso p x y Φ →
    (D.T0 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 0 → (D.T1 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 1 →
    ∀ hh : Fin 2 → TameKummerData.NoncommPadicPowerSeries p (Fin 2), (∀ c, hh c ∈ TameKummerData.NoncommPadicPowerSeries.gam p (Fin 2) 2) →
      TameKummerData.eqModSecondDerivedSubgroup D (TameKummerData.twoFiniteCusps.aut hh (TameKummerData.twoFiniteCusps.xoo p)) (TameKummerData.twoFiniteCusps.xoo p) →
      ∃ α : (F ⧸ secondDerivedClosure F) ≃* (F ⧸ secondDerivedClosure F), Continuous α ∧ Continuous α.symm ∧
        ∀ u v : F, TameKummerData.eqModSecondDerivedSubgroup D (TameKummerData.twoFiniteCusps.aut hh (Φ u)) (Φ v) →
          α (u : F ⧸ secondDerivedClosure F) = (v : F ⧸ secondDerivedClosure F)

def MagnusCrowellImageEqModSecondDerived : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (Φ : F → TameKummerData.NoncommPadicPowerSeries p (Fin 2))
    (D : TameKummerData.G5Data (padicIntPowerSeriesTwo p)),
    isFreeProPOnPair p F x y → isMagnusModelIso p x y Φ →
    (D.T0 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 0 → (D.T1 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 1 →
    ∀ u v : F, TameKummerData.eqModSecondDerivedSubgroup D (Φ u) (Φ v) ↔ (u : F ⧸ secondDerivedClosure F) = (v : F ⧸ secondDerivedClosure F)

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
