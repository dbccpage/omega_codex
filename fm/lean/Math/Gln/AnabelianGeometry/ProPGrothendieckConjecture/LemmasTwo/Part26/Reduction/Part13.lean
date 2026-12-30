import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part23

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) (ζ : Qb p) (U V : Subgroup X.P) (l : ℕ)
def IsClassMovedBy (c : X.P → X.P) (E E' : V → ℤ_[p]) : Prop := ∀ d d' : V, d'.1 = c d → E' d = E d'
def ClassesAlongLine (H : Subgroup X.P) : Set (V → ℤ_[p]) := {E | ∃ (i : V ≤ H), ∃ F, (∀ s ∈ U, s ∉ H → F ∈ NormZeroClasses X H s l) ∧ E = F ∘ Subgroup.inclusion i}
def IsLineSubgroup (H : Subgroup X.P) : Prop := V ≤ H ∧ H ≤ U ∧ H.relIndex U = l
def NoNewExactForm (H : Subgroup X.P) : Prop := IsLineSubgroup X U V l H ∧ ∀ s ∈ U, s ∉ H → ∀ G ∈ fx (Qb p) X.T.af H, X.v G ≤ 1 → ReducesToRegularForm X.v X.D (fx _ X.T.af H) (X.D G) → X.v (∑ j ∈ Finset.range l, X.T.af (s ^ j) (X.D G)) < 1 → X.v (X.D G) < 1
def ClassSubmoduleOfSubgroups (𝓗 : Set (Subgroup X.P)) : Submodule ℤ_[p] (V → ℤ_[p]) := Submodule.span _ (⋃ H ∈ 𝓗, ClassesAlongLine X U V l H)
variable (T : Submodule ℤ_[p] (V → ℤ_[p]))
def Up : Prop := T ≤ HomClassModule p ∧ ∀ E, ((p : ℤ_[p]) • E ∈ T → E ∈ T) ∧ (E ∈ T → (∀ E' ∈ HomClassModule p, (∀ g ∈ U, IsClassMovedBy X V (g * · * g⁻¹) E' E') → CupProductVanishes E E') ∧
  ((∀ g ∈ U, ∀ d d' : V, d'.1 = g * d * g⁻¹ → (p : ℤ_[p]) ∣ E d' - E d) → ∀ d, (p : ℤ_[p]) ∣ E d) ∧ ∀ g (a b : Fin g → V), IsProPSurfaceGroup p a b → (∀ E' ∈ T, (p : ℤ_[p]) ∣ ∑ i, (E (a i) * E' (b i) - E (b i) * E' (a i))) → ∀ d, (p : ℤ_[p]) ∣ E d)
def IsOrdinaryPart : Prop := ∀ Z : Submodule ℤ_[p] (V → ℤ_[p]), (∀ E, E ∈ Z ↔ E ∈ T ∧ ∀ d, d.1 ∈ X.TowerInertiaSet X.v → E d = 0) → Module.finrank ℤ_[p] T ≤ 2 * Module.finrank ℤ_[p] Z ∧ ∀ E ∈ T, (∀ g E', IsClassMovedBy X V (g * · * g⁻¹) E E' → E' ∈ T) ∧
  (∀ N θ c E', IsTameInertialActing X ζ N θ c → IsClassMovedBy X V c E E' → E' ∈ T) ∧ ∀ ξ, IsFormOfClassModP X ζ V E ξ → X.v ξ < 1 → ∃ z ∈ Z, ∀ d, (p : ℤ_[p]) ∣ E d - z d
end
def FormsModP : Prop := ForallTowerResidueData fun p _ X _ _ ρ ζ V => ∀ H : Subgroup X.P, V.toSubgroup ≤ H → ∀ E ∈ HomClassModule (P := H) p, (∃ ξ, IsFormOfClassModP X ζ H E ξ) ∧ ∀ ξ, IsFormOfClassModP X ζ H E ξ → ξ ∈ fx (Qb p) X.T.af H ∧ X.v ξ ≤ 1 ∧ ((∀ d, d.1 ∈ X.TowerInertiaSet X.v → (p : ℤ_[p]) ∣ E d) → X.v ξ < 1) ∧
  (∀ E' ξ' ξ'', IsFormOfClassModP X ζ H E' ξ' → IsFormOfClassModP X ζ H (E - E') ξ'' → X.v (ξ - ξ' - ξ'') < 1) ∧ (∀ g E', g ∈ Subgroup.normalizer (H : Set X.P) → IsClassMovedBy X H (g⁻¹ * · * g) E E' → IsFormOfClassModP X ζ H E' (X.T.af g ξ)) ∧
  (∀ N θ c E' ξ', IsTameInertialActing X ζ N θ c → IsClassMovedBy X H c E E' → (∀ d, c d ∈ H ↔ d ∈ H) ∧ (IsFormOfClassModP X ζ H E' ξ' → X.v (ξ - ξ') < 1)) ∧ HoldsOnReduction X ρ H fun _ d r K => r ξ ∈ CurvesPositiveChar.RegularLogarithmicForms d K
def AV (R : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (k : Type) [Field k], (Qb p → k) → Qb p → (_ _ : Subgroup X.P) → ℕ → Prop) : Prop :=
  ForallTowerResidueData fun p _ X k _ ρ ζ U => U.toSubgroup ≠ ⊤ → ∀ᶠ l : ℕ in atTop, l.Prime → R p X k ρ ζ U.toSubgroup (Lw U.toSubgroup l) l
def V1 : Prop := AV fun p _ X _ _ _ _ U V l => ∀ 𝓗 : Set (Subgroup X.P), (∀ H ∈ 𝓗, IsLineSubgroup X U V l H) → Up X U V (ClassSubmoduleOfSubgroups X U V l 𝓗) ∧ 𝓗.Finite ∧ (iSupIndep fun H : 𝓗 => ClassSubmoduleOfSubgroups X U V l {H.1}) ∧
  ∀ S : Submodule ℤ_[p] (V → ℤ_[p]), (∀ g ∈ U, ∃ g', g' * g⁻¹ ∈ V ∧ ∀ E ∈ S, ∀ E', IsClassMovedBy X V (g' * · * g'⁻¹) E E' → E' ∈ S) → S ⊓ ClassSubmoduleOfSubgroups X U V l 𝓗 = ⨆ H ∈ 𝓗, S ⊓ ClassSubmoduleOfSubgroups X U V l {H}
def V2 : Prop := AV fun _ _ X _ _ _ ζ U V l => IsOrdinaryPart X ζ V (ClassSubmoduleOfSubgroups X U V l {H | NoNewExactForm X U V l H})
def V3 : Prop := AV fun _ _ X k _ ρ ζ U V l => HoldsOnReduction X ρ V fun _ _ r K => CurvesPositiveChar.SubspaceEmbedsCurve K (Submodule.span k (r '' LatticeFormSet X ζ V (ClassSubmoduleOfSubgroups X U V l {H | NoNewExactForm X U V l H})))
def V0 : Prop := AV fun p _ X k _ ρ _ U V l => ∀ H, IsLineSubgroup X U V l H → ∀ s ∈ U, s ∉ H → HoldsOnReduction X ρ H fun Y _ r K => ∃ γ : Y.F ≃ₐ[k] Y.F, (∀ a ∈ fx (Qb p) X.T.af H, X.v a ≤ 1 → γ (r a) = r (X.T.af s a)) ∧
  l * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm k (CurvesPositiveChar.TraceZeroRegularForms K γ l) = (l - 1) * (H.index * (X.g - 1))
def V4 : Prop := ForallTowerWithNormalLayer fun p _ X ζ V => ∀ K N₁ (U : OpenNormalSubgroup X.P) (h : V.toSubgroup ≤ U.toSubgroup) Λ₀ T, ResidueConstantsCondition X K → IsLogarithmicClassLattice X ζ K N₁ U.toSubgroup Λ₀ → Up X U.toSubgroup V.toSubgroup T → IsOrdinaryPart X ζ V.toSubgroup T →
  ∃ Λ, IsLogarithmicClassLattice X ζ K N₁ V.toSubgroup Λ ∧ (∀ E ∈ Λ₀, E ∘ Subgroup.inclusion h ∈ Λ) ∧ ∀ E ∈ T, ∃ E' ∈ Λ, ∀ d, d.1 ∈ X.TowerInertiaSet X.v → E d = (E' d : ℤ_[p])
def OfN : Prop := Z.TowerLayersStatement → LayerLevelsStatement → LayersOverTameLayer → InertiaProPTameLayersGood → ClassesAndPairing → V1 ∧ (CurvesPositiveChar.N1 → FormsModP) ∧ V0 ∧ (FormsModP → (O3 → V0 → (V1 → V2) ∧ (LevelReducesToLevel → CurvesPositiveChar.NewOrdinaryPartEmbeds → CurvesPositiveChar.OrdinaryRootCyclicCovering → V3)) ∧ (B.ST → StableComplementExists → IZ → RestrictionOfForms → V4) ∧ (V1 → V2 → V3 → V4 → NextLayerLatticeEmbeds))
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
