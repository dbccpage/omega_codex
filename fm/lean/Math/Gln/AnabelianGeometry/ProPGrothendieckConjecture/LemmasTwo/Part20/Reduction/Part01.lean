import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR AbsoluteGrothendieck.MarkedGraphOfGroups Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped MvPowerSeries.WithPiTopology
def MotivesGiveCurveAtPlaces : Prop := ForallMarkedExtensions fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => LocalExtensionCondition X → ∀ ι, IsLocalCurveAction X ι (CuspGroups₄ X.S) id
section
variable {p : ℕ} [Fact p.Prime] {Q E R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (G : CuspidalGraphOfGroups Q k 0) (O D : Subgroup Q) (α : E →* MulAut Q)
def LayerVertexGroups : Set (Subgroup Q) := {A | ∃ v g, A = O ⊓ (G.D v).map (MulAut.conj g).toMonoidHom}
def OtherVertexGroups : Set (Subgroup Q) := {A ∈ LayerVertexGroups G O | ∀ q ∈ O, A ≠ D.map (MulAut.conj q).toMonoidHom}
variable (p) in
def HomologyRankAtLeastTwo : Prop := ∀ A ∈ LayerVertexGroups G O, ∃ (l m : O →* Multiplicative ℤ_[p]) (y z : O), Continuous l ∧ Continuous m ∧ y.1 ∈ A ∧ z.1 ∈ A ∧ (l y).toAdd * (m z).toAdd ≠ (l z).toAdd * (m y).toAdd
variable {O}
def MemberwiseBoundingCocycles (ψ : O →* R) (𝓐 : Set (Subgroup Q)) : Set (O → R) := {c | c ∈ ContinuousTwistedCocycles ψ ∧ ∀ A ∈ 𝓐, ∀ y z : O, y.1 ∈ A → z.1 ∈ A → c y * (ψ z - 1) = c z * (ψ y - 1)}
variable {ψ : O →* ℂ_[p]} (f : Module.End ℂ_[p] (IR.TwistedFirstCohomology ψ))
def SurfaceElementCondition (e : E) : Prop := ∀ (c : O → O) A, (∀ y, (c y).1 = α e y) → IsActionOnCohomology ψ c A → Commute f A
variable (ψ) in
def ProjectorCommutes (b : ℕ) : Prop := ∃ π : Module.End ℂ_[p] (IR.TwistedFirstCohomology ψ), (∀ c : ContinuousTwistedCocycles ψ, (c.1 ∈ MemberwiseBoundingCocycles ψ {D} → π (Submodule.Quotient.mk c) = 0) ∧ (c.1 ∈ MemberwiseBoundingCocycles ψ (OtherVertexGroups G O D) → π (Submodule.Quotient.mk c) = Submodule.Quotient.mk c)) ∧ (∀ᶠ e in 𝓝 1, SurfaceElementCondition α π e) ∧
  ∃ s, (∃ c ∈ HomologyTrivialStabilizer₂ p {⇑(α s)} O, ∀ y, (c y).1 = α s y) ∧ SurfaceElementCondition α π s ∧ ∀ f, (∀ᶠ e in 𝓝 1, SurfaceElementCondition α f e) → SurfaceElementCondition α f (s ^ b) → Commute f π
variable (p O) in
def Ba : Prop := ∃ (l₀ : O →* Multiplicative ℤ_[p]) (n : ℕ), Continuous l₀ ∧ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → (∀ y, (p : ℤ_[p]) ^ n ∣ (l y).toAdd - (l₀ y).toAdd) →
  (∀ i g (y : O), g * y.1 * g⁻¹ ∈ Cyc (G.c i) → l y = 1 → y = 1) ∧ ∀ b ≠ 0, ∀ᶠ m in atTop, ∀ (θ : ℂ_[p]) ψ, IsPrimitiveRoot θ (p ^ m) → (∀ y, ψ y = θ ^ (l y).toAdd.appr m) → ProjectorCommutes G D α ψ b
def Kw (χ : O →* R) (W : Set (O → R)) (e : E) : Prop := ∀ (σ : R →+* R) (c : O → O), Continuous σ → (∀ y, (c y).1 = α e y ∧ σ (χ (c y)) = χ y) → ∀ w ∈ W, σ ∘ w ∘ c ∈ W
end
def ForallSurfaceSubgroupCharacters (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (k h : ℕ), CuspidalGraphOfGroups Y.Q k 0 → ∀ O : Subgroup Y.Q, Subgroup Y.Q → (O →* SurfacePowerSeriesRing p h) → Prop) : Prop :=
  SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun p _ Y k G => ∀ (O : Subgroup Y.Q) h (x : _ → O) χ, IsUniversalSurfaceCharacter x χ → HomologyRankAtLeastTwo p G O → ∀ D ∈ LayerVertexGroups G O, T p Y k h G O D χ
def CutAlongEdges : Prop := ForallSurfaceSubgroupCharacters fun p _ _ _ h G O D χ => ∃ S : Finset O, (∀ y ∈ S, y ≠ 1 ∧ ∃ i g, g * y.1 * g⁻¹ ∈ Cyc (G.c i)) ∧ ∀ d, d = ∏ y ∈ S, (χ y - 1) → (∀ c ∈ ContinuousTwistedCocycles χ, ∃ a ∈ MemberwiseBoundingCocycles χ {D}, d • c - a ∈ MemberwiseBoundingCocycles χ (OtherVertexGroups G O D)) ∧
  ∀ (R : Type) [Field R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (e : SurfacePowerSeriesRing p h →+* R), Continuous e → e d ≠ 0 → MemberwiseBoundingCocycles (e.toMonoidHom.comp χ) (LayerVertexGroups G O) ⊆ TwistedCoboundaries (e.toMonoidHom.comp χ)
def K1 : Prop := ∀ (p n : ℕ) [Fact p.Prime], ∃ b ≠ 0, ∀ (N W : Type) [Group N] [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W] (τ : N →* Module.End ℂ_[p] W) (U : Subgroup N) (C : Subalgebra ℂ_[p] (Module.End ℂ_[p] W)) s, ∀ π ∈ C,
  Module.finrank ℂ_[p] W ≤ n → U.index ≠ 0 → (∀ u c, (τ u).HasEigenvalue c → ‖c - 1‖ < 1) → (∀ f ∈ C, ∀ u, τ u * f * τ u⁻¹ ∈ C ∧ (u ∈ U → Commute f (τ u))) → IsIdempotentElem π → Commute π (τ s) → (∀ f ∈ C, Commute f (τ (s ^ b)) → Commute f π) → ∀ u, Commute π (τ (u ^ b))
def ForallSurfaceSubgroupFamilies (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Type) [Group E], (E →* MulAut Y.Q) → ∀ O : Subgroup Y.Q, Subgroup Y.Q → Set (Subgroup Y.Q) → (E → Prop) → Prop) : Prop :=
  ForallSurfaceSubgroupCharacters fun p _ Y _ _ G O D χ => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun E _ _ α => Ba p G O D α → T p Y E α O D (OtherVertexGroups G O D) fun e => Kw α χ (MemberwiseBoundingCocycles χ {D}) e ∧ Kw α χ (MemberwiseBoundingCocycles χ (OtherVertexGroups G O D)) e
def K2 : Prop := ForallSurfaceSubgroupFamilies fun p _ _ _ _ α O _ _ K => ∃ b ≠ 0, ∀ s, (∃ c ∈ HomologyTrivialStabilizer₂ p {⇑(α s)} O, ∀ y, (c y).1 = α s y) → K (s ^ b)
def K3 : Prop := ForallSurfaceSubgroupFamilies fun _ _ _ E _ _ _ _ _ K => ∃ U : Subgroup E, U.index ≠ 0 ∧ ∀ e ∈ U, K e
def K4 : Prop := ForallSurfaceSubgroupFamilies fun p _ _ _ _ α O D 𝓐 _ => ∀ A ∈ 𝓐, ∀ z ∈ A ⊓ D, VirtuallySolubleAction.HomologyLineHasFiniteOrbit p α.range O z
def ClassNonzeroOnWall : Prop := ForallSurfaceSubgroupCharacters fun p _ _ _ _ _ O _ χ => ∀ z : O, χ z ≠ 1 → ∀ B, B = {y | ∃ (n : ℕ) (t : Cyc z), n ≠ 0 ∧ χ y ^ n = χ t} → VirtuallySolubleAction.HoldsOffFinitelyManyWalls B 1 fun ψ : O →* ℂ_[p] => ∃ c ∈ ContinuousTwistedCocycles ψ, c z ≠ 0
def ForallGraphsOfCurves (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] (k : ℕ), CuspidalGraphOfGroups Y.Q k 0 → (E →* MulAut Y.Q) → Prop) : Prop := SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun p _ Y k G =>
  ∀ (K Ω E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group E] [TopologicalSpace E] [Pf E] (X : Mx (cy p K Ω) Y.g 0 Y.Q E) ι (α : E →* MulAut Y.Q), X.S.a = Y.a → X.S.b = Y.b →
    (∀ e q, X.j (α e q) = e * X.j q * e⁻¹) → LocalExtensionCondition X → (∀ v, IsLocalCurveAction X ι (MarkedSurfaceGroups.VertexEdgeMarkGroups G v) Subtype.val) → T p Y E k G α
def MembersOnDeepLayers : Prop := ForallGraphsOfCurves fun p _ Y _ _ _ _ G α => ∀ (N : OpenSubgroup Y.Q) v, ∃ O ≤ N, Ba p G O.toSubgroup (O.toSubgroup ⊓ G.D v) α
def LA : Prop := SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun p _ Y _ G => ∃ N : OpenSubgroup Y.Q, ∀ O ≤ N, HomologyRankAtLeastTwo p G O.toSubgroup ∧ ∀ i, ∃ A ∈ OtherVertexGroups G O.toSubgroup (O.toSubgroup ⊓ G.D (G.vt i)), O.toSubgroup ⊓ Cyc (G.c i) ≤ A ⊓ G.D (G.vt i)
def NoFiniteOrbit : Prop := ForallGraphsOfCurves fun _ _ _ _ _ _ _ _ α => ∀ z, SO.FiniteOrbits₃.HasFiniteCyclicOrbit α z → z = 1
def NoEdge₂ : Prop := ForallGraphsOfCurves fun _ _ _ _ _ _ _ _ _ => False
def GraphOfCurvesImplications : Prop := (CutAlongEdges → K1 → K2) ∧ (CutAlongEdges → K2 → K3) ∧ (CutAlongEdges → ClassNonzeroOnWall → K3 → K4) ∧ (VirtuallySolubleAction.FiniteOrbitOfAllLayers → MembersOnDeepLayers → LA → K4 → NoFiniteOrbit → NoEdge₂) ∧ (NoEdge₂ → MotivesGiveCurveAtPlaces)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
