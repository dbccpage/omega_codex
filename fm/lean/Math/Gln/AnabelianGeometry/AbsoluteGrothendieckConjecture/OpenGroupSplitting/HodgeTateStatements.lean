import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def WeightFunctionSpan {X : Type} (a : padicInertiaSubgroup p → X → X) (H : Subgroup (padicInertiaSubgroup p)) (K : Set ℤ) :
    Submodule ℂ_[p] (X → ℂ_[p]) :=
  Submodule.span ℂ_[p] {f | ∃ k ∈ K, AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p a H k f}
def IsContinuousMatrixCocycle {h N : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h)) : Prop :=
  U 1 = 1 ∧ (∀ σ ∈ act.G, ∀ τ ∈ act.G, U (σ * τ) = U σ * (U τ).map (openActionSubst p act σ)) ∧
  ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ act.G →
    ∀ i j, U σ i j - (1 : Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k
open Classical in
def acW {F : Type} [Group F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F) (W : Subgroup F)
    (σ : padicInertiaSubgroup p) (y : W) : W :=
  if h : ∃ h0 : σ ∈ H0, ρ ⟨σ, h0⟩ (y : F) ∈ W then ⟨ρ ⟨σ, h.choose⟩ (y : F), h.choose_spec⟩ else y
def JetWeightSet (j : ℕ) : Set ℤ := {k | 0 ≤ k ∧ (j = 1 → k ≤ 1)}

def StableSubspaceWeightBasis : Prop := ∀ (X : Type) (a : padicInertiaSubgroup p → X → X) (H : Subgroup (padicInertiaSubgroup p)) (K : Set ℤ)
    (E : Submodule ℂ_[p] (X → ℂ_[p])), FiniteDimensional ℂ_[p] E → E ≤ WeightFunctionSpan p a H K →
    (∀ σ ∈ H, ∀ f ∈ E, (fun y : X => σ⁻¹ • f (a σ y)) ∈ E) →
    ∃ (m : ℕ) (f : Fin m → X → ℂ_[p]) (k : Fin m → ℤ), (∀ i, k i ∈ K ∧ AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p a H (k i) (f i)) ∧
      LinearIndependent ℂ_[p] f ∧ Submodule.span ℂ_[p] (Set.range f) = E
def WeightVectorsOfFunctionals : Prop := ∀ (X I : Type) [Fintype I] (a : padicInertiaSubgroup p → X → X) (H : Subgroup (padicInertiaSubgroup p)) (K : Set ℤ)
    (ν : X → I → ℂ_[p]), Submodule.span ℂ_[p] (Set.range ν) = ⊤ →
    (∀ l : I → ℂ_[p], (fun y : X => ∑ i, l i * ν y i) ∈ WeightFunctionSpan p a H K) →
    (∀ σ ∈ H, ∀ l : I → ℂ_[p], ∃ l' : I → ℂ_[p], ∀ y : X, σ⁻¹ • ∑ i, l i * ν (a σ y) i = ∑ i, l' i * ν y i) →
    ∃ (N M : ℕ) (c : Fin N → Fin M → ℂ_[p]) (y : Fin N → Fin M → X) (k : Fin N → ℤ), (∀ l, k l ∈ K) ∧
      (∀ σ ∈ H, ∀ l, ∑ q, (σ • c l q) • ν (a σ (y l q)) = cyclotomicCharPow p σ (k l) • ∑ q, c l q • ν (y l q)) ∧
      Submodule.span ℂ_[p] (Set.range fun l => ∑ q, c l q • ν (y l q)) = ⊤
def StabilityStep : Prop := ∀ (h N n j m : ℕ) (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h))
    (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])), Coord p h n j π → ∀ σ : padicInertiaSubgroup p,
    ∃ B : Matrix (Fin N × Fin m) (Fin N × Fin m) ℤ_[p], ∀ x, pc p π (auxiliaryActionDatum p act U σ x) = B *ᵥ pc p π x
def MatrixStep : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    isJointlyContinuousAction p H0 F ρ → ∀ (V : Subgroup F) (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]),
    Pair p ρ V act ab →
    (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ v ∈ V,
      th p (ab (ρ σ v)) = openActionSubst p act (σ : padicInertiaSubgroup p) (th p (ab v))) ∧
    (∀ σ ∈ act.G, ∀ τ ∈ act.G, ∀ f, openActionSubst p act (σ * τ) f = openActionSubst p act σ (openActionSubst p act τ f)) ∧
    ∀ n : ℕ, ∃ Hz : Subgroup (padicInertiaSubgroup p), IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧ Hz ≤ act.G ∧
      ∀ σ ∈ Hz, isOneModPow p n (inertiaCyclotomicCharVal p σ) ∧
        ∀ i j, (p : ℤ_[p]) ^ n ∣ openActionMatrixEntry p act σ i j - if i = j then 1 else 0
def FoxDerivationExists : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    ProP p F → isJointlyContinuousAction p H0 F ρ → ∀ V W : Subgroup F, IsOpen (V : Set F) →
    ∀ (R m : ℕ) (b : Fin R → V) (q : Fin m → F), Bas p V W b q →
    ∀ (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]), Pair p ρ V act ab → actionPreservesSubgroup p ρ act.G W →
    ∃ (D : F → Fin (R + m) → padicIntMvPowerSeries p h)
      (U : padicInertiaSubgroup p → Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)),
      IsFoxDerivationMatrix p ρ V W act ab b q D U ∧ IsContinuousMatrixCocycle p act U
def SpanningStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (V W : Subgroup F) (R m : ℕ) (b : Fin R → V) (q : Fin m → F), Bas p V W b q →
    ∀ (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]), Pair p ρ V act ab →
    ∀ (D : F → Fin (R + m) → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)),
    IsFoxDerivationMatrix p ρ V W act ab b q D U → ∀ (n j m' : ℕ) (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m' → ℤ_[p])),
    Coord p h n j π → Submodule.span ℂ_[p] (Set.range fun y : W => complexPadicCoordinates p π (D (y : F))) = ⊤
def SenDerivativeProperty : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c0 : Fin n, AtCusp p ρ (x c0) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ (j : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (f : F → ℂ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → f ≠ 0 → AbsoluteGrothendieck.SenOperatorOnFunctions.IsTwistedJetFunctional p V 1 j f → HasCyclotomicWeightOn p ρ H k f → 0 ≤ k
def JetFunctionalsSpannedByWeights : Prop := SenDerivativeProperty p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c0 : Fin n, AtCusp p ρ (x c0) →
    ∀ V W : Subgroup F, IsOpen (V : Set F) →
    ∀ (R m : ℕ) (b : Fin R → V) (q : Fin m → F), Bas p V W b q →
    ∀ (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]), Pair p ρ V act ab → actionPreservesSubgroup p ρ act.G W →
    ∀ (D : F → Fin (R + m) → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)),
    IsFoxDerivationMatrix p ρ V W act ab b q D U → ∀ (n' j m' : ℕ) (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m' → ℤ_[p])),
    Coord p h n' j π → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
      ∀ l : Fin (R + m) × Fin m' → ℂ_[p],
        (fun y : W => ∑ i, l i * complexPadicCoordinates p π (D (y : F)) i) ∈ WeightFunctionSpan p (acW p ρ W) H (JetWeightSet j)
def TateTwistNoInvariants : Prop := p ≠ 2 → ∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (z : ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    k ≠ 0 → (∀ σ ∈ H, cyclotomicCharPow p σ k * (σ • z) = z) → z = 0
def WeightOneOccursOfTateVanishing : Prop := TateTwistNoInvariants p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c0 : Fin n, AtCusp p ρ (x c0) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ φ ∈ HomsOfWeight₂ p ρ V 1, φ ≠ 0
def BasicProperties₂ : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c0 : Fin n, AtCusp p ρ (x c0) →
    ∀ V W : Subgroup F, IsOpen (V : Set F) → V ≤ W →
    ∃ (R m : ℕ) (b : Fin R → V) (q : Fin m → F), Bas p V W b q
def CleanQuotientHodgeTateData : Prop := StableSubspaceWeightBasis p → TateTwistNoInvariants p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → OnlyWeightsZeroOne p ρ → ∀ V W : Subgroup F, IsOpen (V : Set F) → V ≤ W →
    ∀ (R : ℕ) (b : Fin R → V), IsFreeProPBasis p V R b → (∃ φ ∈ HomsOfWeight₂ p ρ V 1, φ ≠ 0) →
    ∃ (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e)) (ab : F → Fin (d + 1 + e) → ℤ_[p])
      (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
      Pair p ρ V act ab ∧ actionPreservesSubgroup p ρ act.G W ∧ Full p ρ V ab ∧ openActionHodgeTateData p d e act c up
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup
