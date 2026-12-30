import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs

namespace ProPGrothendieck.SO.FiniteOrbits₃
open MulAut AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (Og)
section
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] (α : E →* MulAut Q)
def HasFiniteCyclicOrbit (x : Q) : Prop := ∀ᶠ e in nhds 1, ∃ q, α e x ∈ Cyc (q * x * q⁻¹)
def IsLocallyInnerOn (D : Subgroup Q) : Prop := ∀ᶠ e in nhds 1, ∃ f, ∀ d ∈ D, α e d = f * d * f⁻¹
end
def ForallProfiniteActions (Q : Type) [Group Q] [TopologicalSpace Q] (T : ∀ (E : Type) [Group E] [TopologicalSpace E], (E →* MulAut Q) → Prop) : Prop :=
  ∀ (E : Type) [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (α : E →* MulAut Q), (Continuous fun z : E × Q => α z.1 z.2) → conj.range ≤ α.range → T E α
def HasGraphOfAction {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {E : Type} [Group E] [TopologicalSpace E] (α : E →* MulAut Y.Q) : Prop := ¬ IsLocallyInnerOn α ⊤ → (∃ x ≠ 1, HasFiniteCyclicOrbit α x) → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0), 0 < k ∧ G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) Y.g ∧ G.Rig ∧
  (∀ s ∈ Subgroup.normalizer (α.range : Set (MulAut Y.Q)), Continuous s → ∀ i, ∃ i', ConjCyc (G.c i') (s (G.c i))) ∧ ∀ x, HasFiniteCyclicOrbit α x ↔ ∃ f, (∃ i, f * x * f⁻¹ ∈ Cyc (G.c i)) ∨ ∃ v, IsLocallyInnerOn α (G.D v) ∧ f * x * f⁻¹ ∈ G.D v
def FiniteOrbitGraph : Prop := ForallSurfaceGroups fun _ _ Y => ForallProfiniteActions Y.Q fun _ _ _ α => HasGraphOfAction α
def ConstantVertexExample : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p, ¬ ForallProfiniteActions Y.Q fun _ _ _ α => IsLocallyInnerOn α ⊤ ∨ ∀ x y, HasFiniteCyclicOrbit α x → HasFiniteCyclicOrbit α y → Og x y
def S1 : Prop := ForallSurfaceGroups fun _ _ Y => ForallProfiniteActions Y.Q fun _ _ _ α => (∀ᶠ e in nhds 1, HasMultiplier₂ (α e) 1) ∨ ∀ x y, HasFiniteCyclicOrbit α x → HasFiniteCyclicOrbit α y → Og x y
def CentralClassStatement : Prop := ForallSurfaceGroups fun _ _ Y => ForallProfiniteActions Y.Q fun _ _ _ α => (∀ᶠ e in nhds 1, HasMultiplier₂ (α e) 1) → ¬ IsLocallyInnerOn α ⊤ → ∀ x ≠ 1, HasFiniteCyclicOrbit α x → ∃ a ≠ 1, HasFiniteCyclicOrbit α a ∧ ∀ y, HasFiniteCyclicOrbit α y → Og a y
def GraphOfOrthogonalFamily : Prop := ForallSurfaceGroups fun p _ Y => ∀ S : Set Y.Q, S.Nonempty → 1 ∉ S → (∀ a ∈ S, ∀ b ∈ S, Og a b) → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0), 0 < k ∧ G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) Y.g ∧ G.Rig ∧ (∀ a ∈ S, ∃ i f, f * a * f⁻¹ ∈ Cyc (G.c i)) ∧
  (∀ i, MaxCyc (G.c i) ∧ ∃ a ∈ S, ∃ f, f * a * f⁻¹ ∈ Cyc (G.c i)) ∧ ForallProfiniteActions Y.Q fun _ _ _ α => (∀ i, HasFiniteCyclicOrbit α (G.c i)) → ∀ᶠ e in nhds 1, ∀ u, HasMultiplier₂ (α e) u → SurfaceGraphMultiplier.KeepsFlagsWithExponent (α e) u G
def ForallSurfaceGroupGraphs (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (k : ℕ), CuspidalGraphOfGroups Y.Q k 0 → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ k (G : CuspidalGraphOfGroups Y.Q k 0), 0 < k → G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) Y.g → G.Rig → T p Y k G
def OrthogonalToEdgesFixesVertex : Prop := ForallSurfaceGroupGraphs fun _ _ _ _ G => ∀ x, (∀ i, ∃ a ∈ Cyc (G.c i), a ≠ 1 ∧ Og a x) → ∃ v f, f * x * f⁻¹ ∈ G.D v
def IsVertexEmbedding {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : ℕ} (G : CuspidalGraphOfGroups Y.Q k 0) (v : Fin (G.r + 1)) (M : MarkedGroupWithDouble p) (ι : M.Q →* Y.Q) : Prop := Continuous ι ∧ Function.Injective ι ∧ ι.range = G.D v ∧ ∀ y, y ∈ Cusp M.x ↔ ∃ i f, f * ι y * f⁻¹ ∈ Cyc (G.c i)
def IsOrthogonalOnAllLevels {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p} (y z : M.Q) : Prop := ∀ (l : SO.M.MarkedLevel M) g (n : ℕ), SO.M.OrthogonalOnLevel l (y ^ n) (g * z ^ n * g⁻¹)
def PairingAtVertex : Prop := ForallSurfaceGroupGraphs fun p _ _ _ G => ∀ v, (∀ w ≠ v, ∀ y ∈ G.D v, ∀ z ∈ G.D w, Og y z) ∧ ∀ (M : MarkedGroupWithDouble p) ι, IsVertexEmbedding G v M ι → ∀ y z, IsOrthogonalOnAllLevels y z → Og (ι y) (ι z)
def VertexGroupMalnormalOffEdges : Prop := ForallSurfaceGroupGraphs fun _ _ _ _ G => ∀ v f, ∀ x ∈ G.D v, f * x * f⁻¹ ∈ G.D v → f ∈ G.D v ∨ ∃ i g, g * x * g⁻¹ ∈ Cyc (G.c i)
def ActionOnVertex : Prop := ForallSurfaceGroupGraphs fun p _ Y _ G => ForallProfiniteActions Y.Q fun _ _ _ α => (∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (α e) (1 : ℤ_[p]ˣ) G) → ∀ v, ∃ (M : MarkedGroupWithDouble p) (ι : _), IsVertexEmbedding G v M ι ∧
  ¬ ForallProfiniteActions M.Q fun _ _ _ κ => (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) 1 τ) → (IsLocallyInnerOn κ ⊤ → IsLocallyInnerOn α (G.D v)) → ¬ ∀ y, HasFiniteCyclicOrbit κ y ↔ HasFiniteCyclicOrbit α (ι y)
def CentralClassOffMarks : Prop := M.ForallMarkedCurves fun _ _ M => ForallProfiniteActions M.Q fun _ _ _ κ => (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) 1 τ) → ¬ IsLocallyInnerOn κ ⊤ → ∀ x ∉ Cusp M.x, HasFiniteCyclicOrbit κ x → ∃ a ∉ Cusp M.x, HasFiniteCyclicOrbit κ a ∧ ∀ y, HasFiniteCyclicOrbit κ y → IsOrthogonalOnAllLevels a y
def FiniteOrbitImplications : Prop := (CentralClassStatement → CentralClassOffMarks) ∧ (VertexGroupMalnormalOffEdges → ActionOnVertex) ∧ (S1 → CentralClassStatement → GraphOfOrthogonalFamily → OrthogonalToEdgesFixesVertex → PairingAtVertex → ActionOnVertex → CentralClassOffMarks → FiniteOrbitGraph)
end ProPGrothendieck.SO.FiniteOrbits₃
