import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Slices

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable (p : ℕ) [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {h : ℕ} (x : Fin h ⊕ Fin h → V) (δ : Fin h ⊕ Fin h → V →₀ ℤ)
def IsRelatorDerivative : Prop := (∀ (S : Type) [Fintype S] (ρ : V → Matrix S S ℂ_[p]) w, VirtuallySolubleAction.IsContinuousMatrixAction ρ → ((∃ b ∈ MatrixCocycles₃ ρ, b ∘ x = w) ↔ ∑ j, ((δ j).sum fun u n => n • ρ u) *ᵥ w j = 0)) ∧
  ∀ (R : Type) [CommRing R] (θ : V →* R) w, ∑ j, ((δ j).sum fun u n => n • θ u) * w j = SurfaceGroupOuterActions.mu (θ ∘ x - 1) w
variable {p}
def pi (χ : Pt p V) (g c : V → ℂ_[p]) : ℂ_[p] := ∑ j, ((δ j).sum fun u n => n • (χ u * g u)) * c (x j)
end
structure RelatorLayer {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (U : Subgroup Y.Q) where
  h : ℕ
  x : Fin h ⊕ Fin h → U
  χ : U →* SurfacePowerSeriesRing p h
  δ : Fin h ⊕ Fin h → U →₀ ℤ
  uv : IsUniversalSurfaceCharacter x χ
  fd : IsRelatorDerivative p x δ
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (G : Subgroup (MulAut Y.Q)) {U : Subgroup Y.Q} (L : RelatorLayer U) (τ : Finset (Subgroup Y.Q × U))
def IsVertexCommutatorSet : Prop := ∀ t ∈ τ, IsVertexSubgroup G t.1 ∧ t.2.1 ∈ t.1 ∧ t.2 ∈ commutator U
def NontrivialOnVertices (ψ : Pt p U) : Prop := ∀ t ∈ τ, ¬ t.1.subgroupOf U ≤ ψ.ker
def IsAlgebraicValued {J : Type} (c : J → ℂ_[p]) : Prop := ∀ j, c j ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p])
def IsVertexBoundary (ψ : Pt p U) (g : U → ℂ_[p]) (s : Subgroup Y.Q → ℂ_[p]) : Prop := g ∈ ContinuousTwistedCocycles ψ ∧ ∀ t ∈ τ, ∀ a : U, a.1 ∈ t.1 → g a = s t.1 * (ψ a - 1)
def IsDualToCycle (ψ : Pt p U) (g : U → ℂ_[p]) (y : Subgroup Y.Q × U → ℂ_[p]) : Prop := ∀ χ, χ * ψ = 1 → ∀ c ∈ ContinuousTwistedCocycles χ, ∑ t ∈ τ, y t * c t.2 = pi L.x L.δ χ g c
def IsDualBoundaryFamily (g : U → Br p U) (y : Subgroup Y.Q × U → Br p U) (s : Subgroup Y.Q → Br p U) : Prop := (∀ Ψ : ContinuousCharacterPoint p U, IsVertexBoundary τ Ψ.1 (vl Ψ ∘ g) (vl Ψ ∘ s) ∧ IsDualToCycle L τ Ψ.1 (vl Ψ ∘ g) (vl Ψ ∘ y)) ∧
  HoldsOffThinSet fun ψ => ∀ c, vl ⟨ψ, c⟩ ∘ g ∈ VertexKilledPerp G U ψ ⊓ pp (VertexKilledPerp G U) ψ ∧ vl ⟨ψ, c⟩ ∘ g ∉ TwistedCoboundaries ψ
def LiftedCyclesKillCocycles {I : Type} [Fintype I] (ψ : I → Pt p U) (g : I → U → ℂ_[p]) (y : I → Subgroup Y.Q × U → ℂ_[p]) (s : I → Subgroup Y.Q → ℂ_[p]) : Prop := ∀ ω b, ω * ∏ i, ψ i = 1 → IsTensorCocycle ψ g ω b →
  ∑ i, ∑ t ∈ τ, y i t * ∑ J ∈ (Finset.univ.erase i).powerset, (∏ j ∈ Finset.univ.erase i \ J, s j t.1) * b t.2 J = 0
def CoveringValuesExtend (U₀ : Subgroup Y.Q) : Prop := ∀ U ≤ U₀, ∀ O (h : IsOpenAbelianQuotient O U) (L : RelatorLayer O) τ', IsVertexCommutatorSet G τ' → ∃ τ ⊇ τ', IsVertexCommutatorSet G τ ∧ HoldsOffThinSet fun ψ : Pt p U => ∀ Ψ : ContinuousCharacterPoint p O, Ψ.1 = ψ.comp (Subgroup.inclusion h.2.1) → Ψ.1 ∈ FiniteOrderCharacters₂ p O → NontrivialOnVertices τ Ψ.1 ∧
  ∀ g ∈ VertexKilledPerp G U ψ ⊓ pp (VertexKilledPerp G U) ψ, g ∉ TwistedCoboundaries ψ → IsAlgebraicValued g → (∃ y, IsAlgebraicValued y ∧ IsDualToCycle L τ Ψ.1 (g ∘ Subgroup.inclusion h.2.1) y) ∧ ∀ y, IsAlgebraicValued y → IsDualToCycle L τ Ψ.1 (g ∘ Subgroup.inclusion h.2.1) y →
    ∃ g' y' s', IsDualBoundaryFamily G L τ g' y' s' ∧ vl Ψ ∘ g' = g ∘ Subgroup.inclusion h.2.1 ∧ ∀ t ∈ τ, vl Ψ (y' t) = y t
end
def RelatorLayerExists : Prop := ForallSurfaceGroups fun _ _ Y => ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → Nonempty (RelatorLayer U)
def PairingAndRestriction : Prop := ForallSurfaceGroups fun p _ Y => ∀ (U : Subgroup Y.Q) (L : RelatorLayer U), (∀ ψ χ : Pt p U, Continuous ψ → χ * ψ = 1 → ∀ g ∈ ContinuousTwistedCocycles ψ, (∀ c ∈ ContinuousTwistedCocycles χ, pi L.x L.δ χ g c = 0 ↔ ∃ b, IsCupProductPrimitive₂ ψ χ g c b) ∧ (g ∉ TwistedCoboundaries ψ → ∃ c ∈ ContinuousTwistedCocycles χ, pi L.x L.δ χ g c ≠ 0)) ∧
  ∀ O (h : IsOpenAbelianQuotient O U) (L' : RelatorLayer O), ∃ n : ℂ_[p], IsAlgebraicValued ![n] ∧ n ≠ 0 ∧ ∀ (ψ : Pt p U) (τ : Finset _) y, Continuous ψ → ∀ g ∈ ContinuousTwistedCocycles ψ, (∀ t ∈ τ, t.2 ∈ commutator U) → IsDualToCycle L τ ψ g y → ∀ χ : Pt p O, χ * ψ.comp (Subgroup.inclusion h.2.1) = 1 → ∀ c ∈ ContinuousTwistedCocycles χ,
    n * ∑ᶠ q : U ⧸ O.subgroupOf U, ∑ t ∈ τ, ψ q.out * y t * Function.extend (Subgroup.inclusion h.2.1) c 0 (q.out * t.2 * q.out⁻¹) = pi L'.x L'.δ χ (g ∘ Subgroup.inclusion h.2.1) c
def ExistsExtensionSubgroup : Prop := U.ForallNodeGroupLayers fun _ _ _ G U => ∃ U' ≤ U, Lo G U' ∧ CoveringValuesExtend G U'
def RelatorConnectingClass : Prop := U.ForallNodeGroupLayers fun p _ _ G U₀ => CoveringValuesExtend G U₀ → ∀ U ≤ U₀, ∀ (L : RelatorLayer U) τ (I : Type) [Fintype I] (g : I → _) (y : I → _) (s : I → _) (ψ : I → ContinuousCharacterPoint p U), IsVertexCommutatorSet G τ → (∀ i, IsDualBoundaryFamily G L τ (g i) (y i) (s i)) →
  LiftedCyclesKillCocycles τ (ψ ·) (fun i => vl (ψ i) ∘ g i) (fun i => vl (ψ i) ∘ y i) fun i => vl (ψ i) ∘ s i
def CocycleLineStatement : Prop := ForallSurfaceGroups fun p _ Y => ∀ (U : Subgroup Y.Q) τ, ∀ ψ ∈ FiniteOrderCharacters₂ p U, ∀ g y s, IsOpen (U : Set Y.Q) → (∀ t ∈ τ, t.2.1 ∈ t.1 ∧ t.2 ∈ commutator U) → NontrivialOnVertices τ ψ → IsVertexBoundary τ ψ g s → g ∉ TwistedCoboundaries ψ →
  (∀ n, LiftedCyclesKillCocycles τ (fun _ : Fin n => ψ) (fun _ => g) (fun _ => y) fun _ => s) → ∀ χ, χ * ψ = 1 → ∀ c ∈ ContinuousTwistedCocycles χ, ∑ t ∈ τ, y t * c t.2 = 0
def OfY : Prop := SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ BoundedFunctionRingProperties ∧ RisingFamiliesPersist → PairingAndRestriction ∧ (PairingAndRestriction → (K0 → V4 → AV' → ExistsExtensionSubgroup) ∧ (CharacterFamilyRegularity → KoszulExactAtEnds → VirtuallySolubleAction.TensorExtensionFoxMatrices → ProductSliceStatement → AV' → RelatorLayerExists → RelatorConnectingClass) ∧ (AV' → RelatorLayerExists → ExistsExtensionSubgroup → RelatorConnectingClass → CocycleLineStatement → X0)) ∧ (LineDenseInHull → CocycleLineStatement)
end ProPGrothendieck.SO.X
