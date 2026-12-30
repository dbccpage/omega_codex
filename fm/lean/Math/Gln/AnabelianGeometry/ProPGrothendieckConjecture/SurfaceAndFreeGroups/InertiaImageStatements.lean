import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceAndFreeGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceAndFreeGroups.CocycleLayerStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupCocycleLayers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A A' : Cu X Q) (O : Subgroup Q)
def InertiaImages : Set Q := {u | ∃ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V ∧ ∃ s ∈ A.LayerAutomorphismSet O, s • V = V ∧ A.π s = u}
def IsUnramifiedHomomorphism (l : Q → ℂ_[p]) : Prop := NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ ∀ u ∈ InertiaImages A O, l u = 0
def SpansUnramifiedClassForms (S : Submodule (Qb p) X.Ω) : Prop := ∀ l, IsUnramifiedHomomorphism A O l → ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (G : Fin n → X.Ω), ∀ V : A.P, (∀ k, G k ∈ S ∧ G k ∈ V.1) ∧ A.bz 1 l V = ∑ k, a k * X.ev V (G k)
def UnramifiedFormSpace : Submodule (Qb p) X.Ω := sInf {S | SpansUnramifiedClassForms A O S}
def FixesFormRatios (θ : X.Au) : Prop := θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ ∀ f ∈ UnramifiedFormSpace A O, ∀ g ∈ UnramifiedFormSpace A O, θ (f / g) = f / g
def FormRatiosGenerateField : Prop := 6 ≤ Module.finrank (Qb p) (UnramifiedFormSpace A O) ∧ ∀ θ, FixesFormRatios A O θ → θ ∈ A.LayerAutomorphismSet O
def IsExtensionOfAction : Prop := A.J ≤ A'.J ∧ ∀ s ∈ A.J, A'.π s = A.π s
def RatiosGenerateTower : Prop := ∀ θ, (∀ N : OpenNormalSubgroup Q, FixesFormRatios A N.toSubgroup θ) → θ ∈ A'.LayerAutomorphismSet ⊥
def NearIdentityElementsAct : Prop := HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ
def HasClassWithNonzeroForm : Prop := ∃ (N : OpenSubgroup Q) (l : Q → ℂ_[p]), NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l ∧ A.bz 1 l ≠ 0
def IsCompletedLayer {Y : ClosedProPSurfaceGroup p} (A₁ : Cu X Y.Q) : Prop := Nonempty (NodalCurveWithGroup p Y.Q Y.g) ∧ A₁.t = A.t ∧ A₁.B = A.B ∧ A₁.J = A.LayerAutomorphismSet O ∧ A₁.IsProPGroupOfCurve₂ ∧ ∀ V, ¬ A₁.IsCuspPlace V
end
def ForallTopologicalGroupsOfType (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q], p ≠ 2 → IsSurfaceOrFreeGroup p Q → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → T p Q
def ForallPlaceDataOntoGroup (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q], Cu X Q → Prop) : Prop := ForallTopologicalGroupsOfType fun p _ Q _ _ => ∀ X (A : Cu X Q), (∀ q, ∃ s ∈ A.J, A.π s = q) → T p X Q A
def ForallCompletedLayers (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q], Cu X Q → Subgroup Q → ∀ Y : ClosedProPSurfaceGroup p, Cu X Y.Q → Prop) : Prop :=
  ForallPlaceDataOntoGroup fun p _ X Q _ _ A => ∀ (O : OpenNormalSubgroup Q) Y A₁, IsCompletedLayer A O.toSubgroup A₁ → T p X Q A O.toSubgroup Y A₁
def TorsionFreeNonabelianGroupStatement : Prop := ForallTopologicalGroupsOfType fun p _ Q _ _ => (∀ d : Q, IsOfFinOrder d → d = 1) ∧ (∃ a b : Q, a * b ≠ b * a) ∧ ∃ (Y : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y.Q Y.g) (ι : Q →* Y.Q) (ρ : Y.Q →* Q), Continuous ι ∧ Continuous ρ ∧ ∀ a, ρ (ι a) = a
def FewCusps : Prop := ForallTopologicalGroupsOfType fun p _ Q _ _ => ∀ n (y : Fin n → Q), ∃ N : OpenSubgroup Q, ∀ O : OpenNormalSubgroup Q, O.toOpenSubgroup ≤ N → ∀ (ψ : Q → ℂ_[p]) (R : Set Q), NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ 0 →
  R = {v | v ∈ O ∧ ∃ (i : _) (u : Q) (k : ℕ), v = u * y i ^ k * u⁻¹} → (∀ v ∈ R, ψ v = 1) → ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c ∧ (∀ v ∈ R, c v = 0) ∧ ¬ CharacterCochainCondition O.toSubgroup ψ c
def FiniteInertiaGenerators₂ : Prop := ForallPlaceDataOntoGroup fun _ _ _ Q _ _ A => ∃ (n : ℕ) (y : Fin n → Q), (∀ i, y i ≠ 1 ∧ ∀ u (k : ℕ), u * y i ^ k * u⁻¹ ∈ InertiaImages A ⊤) ∧ ∀ v ∈ InertiaImages A ⊤, v = 1 ∨ ∃ i u, v ∈ closure (Set.range fun k : ℕ => u * y i ^ k * u⁻¹)
def FormSpaceFiniteDimensional₂ : Prop := ForallPlaceDataOntoGroup fun p _ _ Q _ _ A => ∀ O : OpenSubgroup Q, SpansUnramifiedClassForms A O.toSubgroup (UnramifiedFormSpace A O.toSubgroup) ∧ FiniteDimensional (Qb p) (UnramifiedFormSpace A O.toSubgroup) ∧ (∀ f ∈ UnramifiedFormSpace A O.toSubgroup, f ∈ A.LayerFunctionSet O.toSubgroup) ∧
  ∀ N : OpenNormalSubgroup Q, (∀ s ∈ A.J, ∀ f ∈ UnramifiedFormSpace A N.toSubgroup, s f ∈ UnramifiedFormSpace A N.toSubgroup) ∧ (N.toOpenSubgroup ≤ O → ∀ f, f ∈ UnramifiedFormSpace A O.toSubgroup ↔ f ∈ UnramifiedFormSpace A N.toSubgroup ∧ f ∈ A.LayerFunctionSet O.toSubgroup)
def FaithfulOnForms : Prop := ForallPlaceDataOntoGroup fun _ _ _ Q _ _ A => HasClassWithNonzeroForm A → ∀ s ∈ A.J, (∀ N : OpenNormalSubgroup Q, ∀ f ∈ UnramifiedFormSpace A N.toSubgroup, s f = f) → A.π s = 1
def CurveOfRatios : Prop := ForallPlaceDataOntoGroup fun _ _ _ _ _ _ A => HasClassWithNonzeroForm A → ∃ A', IsExtensionOfAction A A' ∧ RatiosGenerateTower A A'
def ExtensionOfActionPreservesProperties : Prop := ForallPlaceDataOntoGroup fun _ _ X Q _ _ A => ∀ A', IsExtensionOfAction A A' → (NearIdentityElementsAct A → NearIdentityElementsAct A') ∧ ∃ w ≠ (0 : X.Ω), ∀ (O : OpenSubgroup Q) f, f ∈ UnramifiedFormSpace A O.toSubgroup ↔ w * f ∈ UnramifiedFormSpace A' O.toSubgroup
def ExistsLayerWithGeneratingRatios : Prop := ForallPlaceDataOntoGroup fun _ _ _ Q _ _ A => RatiosGenerateTower A A → ∀ N : OpenSubgroup Q, ∃ O : OpenNormalSubgroup Q, O.toOpenSubgroup ≤ N ∧ FormRatiosGenerateField A O.toSubgroup
def ExistsSurfaceGroupForLayer : Prop := ForallPlaceDataOntoGroup fun p _ X Q _ _ A => ∀ O : OpenNormalSubgroup Q, FormRatiosGenerateField A O.toSubgroup → ∃ (Y : ClosedProPSurfaceGroup p) (A₁ : Cu X Y.Q), IsCompletedLayer A O.toSubgroup A₁
def CocyclesTransferBothWays : Prop := ForallCompletedLayers fun p _ _ Q _ _ A O Y A₁ => (∀ ψ c : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → (∀ u ∈ InertiaImages A O, ψ u = 1 ∧ c u = 0) → ∃ ψ' c', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ' c' ∧ ∀ s ∈ A₁.J, ψ' (A₁.π s) = ψ (A.π s) ∧ c' (A₁.π s) = c (A.π s)) ∧
  ∀ ψ' c' : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ' c' → (∀ s ∈ A.LayerAutomorphismSet ⊥, ψ' (A₁.π s) = 1 ∧ c' (A₁.π s) = 0) → ∃ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ ∀ s ∈ A₁.J, ψ' (A₁.π s) = ψ (A.π s) ∧ c' (A₁.π s) = c (A.π s)
def ExistsIndependentGeneratingForms : Prop := ForallCompletedLayers fun p _ X _ _ _ A O Y A₁ => NearIdentityElementsAct A → FormRatiosGenerateField A O → (∃ (n : ℕ) (l : Fin n → Y.Q → ℂ_[p]) (G : _), FormsIndependentAndGenerating A₁ l G ∧ ∀ k, ∀ u ∈ A₁.π '' A.LayerAutomorphismSet ⊥, l k u = 0) ∧
  HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ κ, A₁.IsCompatibleAutomorphismPair s κ → ∀ u, κ u ∈ A₁.π '' A.LayerAutomorphismSet ⊥ ↔ u ∈ A₁.π '' A.LayerAutomorphismSet ⊥
def InertiaImageConclusion : Prop := ForallPlaceDataOntoGroup fun p _ X Q _ _ A => (∀ N : OpenSubgroup Q, ∃ (O : OpenNormalSubgroup Q) (Y : ClosedProPSurfaceGroup p) (A₁ : Cu X Y.Q), O.toOpenSubgroup ≤ N ∧ IsCompletedLayer A O.toSubgroup A₁ ∧
  ∀ u ∈ A₁.π '' A.LayerAutomorphismSet ⊥, ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 m → m u = 0) → A.IsProPGroupOfCurve₂
def Q0 : Prop := ForallPlaceDataOntoGroup fun _ _ _ _ _ _ A => NearIdentityElementsAct A → HasClassWithNonzeroForm A → ∃ A', IsExtensionOfAction A A' ∧ A'.IsProPGroupOfCurve₂
def OfT : Prop := TorsionFreeNonabelianGroupStatement → FewCusps ∧ (FiniteInertiaGenerators₂ → InertiaImageConclusion) ∧ (FormSpaceFiniteDimensional₂ → ExtensionOfActionPreservesProperties ∧ ExistsLayerWithGeneratingRatios ∧ ExistsSurfaceGroupForLayer ∧ (FiniteInertiaGenerators₂ → FaithfulOnForms) ∧ (FaithfulOnForms → CurveOfRatios) ∧ (CocyclesTransferBothWays → ExistsIndependentGeneratingForms)) ∧ (FewCusps → FiniteInertiaGenerators₂ → CurveOfRatios → ExtensionOfActionPreservesProperties → ExistsLayerWithGeneratingRatios → ExistsSurfaceGroupForLayer → CocyclesTransferBothWays → ExistsIndependentGeneratingForms → InertiaImageConclusion → StableSetKilledByHomomorphisms → Q0)
end ProPGrothendieck.SurfaceGroupCocycleLayers
