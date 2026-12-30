import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.FractionFieldSections

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix
open scoped Classical
section
variable (p : ℕ) [Fact p.Prime] (U : Type) [Group U] [TopologicalSpace U]
abbrev th {I : Type} (i : I) : U →* Br p (I → U) := (uc p _).comp (.mulSingle (fun _ => U) i)
set_option maxHeartbeats 800000 in
def HasFamiliesOnPowers [IsTopologicalGroup U] : Prop := HasFreeFiniteRankHomology p U ∧ HasFreeFiniteRankHomology p (U × U) ∧ ∀ (I : Type) [Fintype I], HasFreeFiniteRankHomology p (I → U) ∧ ∃ (h : ℕ) (x : Fin h ⊕ Fin h → U), (∀ (i : I) (Ψ : ContinuousCharacterPoint p (I → U)), co Ψ.1 i ≠ 1 → ContinuousTwistedCocycles (co Ψ.1 i) ≤ vs (vl Ψ) (ContinuousTwistedCocycles (th p U i))) ∧
  (∀ T ≠ ∅, ∀ z ∈ ContinuousTwistedCocycles (∏ i ∈ T, th p U (i : I)), ∀ Ψ : ContinuousCharacterPoint p (I → U), ∏ i ∈ T, co Ψ.1 i = 1 → vl Ψ ∘ z = 0) ∧ (∀ Y : Fa p U, sat Y = Y → ∀ (i : I) (W : Submodule (Br p (I → U)) (U → Br p (I → U))), W = FamilySectionsAlong (th p U i) Y → Module.Finite (Br p (I → U)) W ∧ ∀ Ψ : ContinuousCharacterPoint p (I → U), vs (vl Ψ) W = Y (co Ψ.1 i) ∧
    (HoldsOffThinSet (fun χ => Module.finrank ℂ_[p] (Y (co Ψ.1 i)) = Module.finrank ℂ_[p] (Y χ)) → Module.finrank (Br p (I → U)) W ≤ Module.finrank ℂ_[p] (Y (co Ψ.1 i)))) ∧ ∀ g : I → U → Br p (I → U), (∀ i, g i ∈ ContinuousTwistedCocycles (th p U i)) →
  (∀ D : Finset (Finset I), ∅ ∉ D → (∀ J ∈ D, ∀ T ∈ D, Finset.Icc J T ⊆ D) → TriangularFamily₂ vl (mt (th p U ·) g D) (·.1.card - 1) (∏ i ∈ ·.1, th p U i) x) ∧ ∀ (i : I) (S : Finset I), HasCocycleRelationMatrix vl (mt (th p U ·) g (Finset.Icc {i} S)) x
variable {p U} (N : Set (U → U)) (Y X : Fa p U)
def GenericallyNoInvariantMap : Prop := HoldsOffThinSet (IsGoodPointOfFamily N Y) ∧ HoldsOffThinSet fun Ψ : Pt p (U × U) => HasNoInvariantMap N (Ψ.comp (.inl _ _)) (Ψ.comp (.inr _ _)) (Y (Ψ.comp (.inl _ _)))
def IsDeepGroupForFamilies : Prop := sat Y = Y ∧ sat X = X ∧ X ≤ Y ∧ GenericallyNoInvariantMap N Y ∧ (∀ k ∈ N, Continuous k ∧ (∃ κ : U ≃* U, ⇑κ = k ∧ ⇑κ.symm ∈ N) ∧ ∀ ψ : Pt p U, Continuous ψ → ψ ∘ k = ψ ∧ (∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ k - c ∈ Y ψ) ∧ ∀ g ∈ X ψ, g ∘ k = g) ∧
  (∀ (I : Type) [Fintype I] (T : Finset I), ∀ i ∈ T, ∀ (Ψ Ψ₀ : ContinuousCharacterPoint p (I → U)) f, T ≠ {i} → RingHom.ker (vl Ψ) = Ideal.span {f} → vl Ψ₀ f = 0 → Ψ₀.1 ∈ FiniteOrderCharacters₂ p _ → IsGoodPointOfFamily N Y (co Ψ₀.1 i) → HasNoInvariantMap N (co Ψ.1 i) (∏ j ∈ T, co Ψ.1 j) (Y (co Ψ.1 i))) ∧
  HoldsOffThinSet fun Ψ : Pt p (U × U) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → ∀ g ∈ X ψ, ∃ M, IsInvariantSectionGraph (fun x => !![χ x, 0; χ x * g x, χ x * ψ x]) N 0 (Y χ) M
end
structure LayerData (p : ℕ) [Fact p.Prime] where
  U : Type
  [g : Group U] [t : TopologicalSpace U] [tg : IsTopologicalGroup U]
  N : Set (U → U)
  (Y X : Fa p U)
  pk : HasFamiliesOnPowers p U
  gn : IsDeepGroupForFamilies N Y X
attribute [instance] LayerData.g LayerData.t LayerData.tg
def Cv {p : ℕ} [Fact p.Prime] (L L' : LayerData p) (ψ : Pt p L.U) : Prop := ∃ (j : L'.U →* L.U), ∃ N ⊆ L.N, Topology.IsOpenEmbedding j ∧ ψ.comp j = 1 ∧ GenericallyNoInvariantMap N L.Y ∧ (∀ k ∈ L.N, ∀ u ∈ N, ∃ u' ∈ N, k ∘ u = u' ∘ k) ∧
  (∀ k ∈ N, (∃ k' ∈ L'.N, j ∘ k' = k ∘ j) ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ k - c ∈ TwistedCoboundaries ψ) ∧ HoldsOffThinSet fun χ => LiesInSpanOnPointSum L.N N ![χ, χ * ψ] ∧ IsGoodPointOfFamily L'.N L'.Y (χ.comp j) ∧ (∀ c ∈ L.Y χ, c ∘ j ∈ L'.Y (χ.comp j)) ∧ ∀ c ∈ L.X χ, c ∘ j ∈ L'.X (χ.comp j)
def OpenLayersHaveFamiliesOnPowers : Prop := IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ U : Subgroup Q, IsOpen (U : Set Q) → HasFamiliesOnPowers p U
def LayerClassClosedUnderCoverings : Prop := A4 fun p _ _ _ _ U N Y X => ∃ (C : Set (LayerData p)) (_ : IsTopologicalGroup U) (a : _) (b : _), ⟨U, N, Y, X, a, b⟩ ∈ C ∧ ∀ L ∈ C, ∀ ψ ∈ FiniteOrderCharacters₂ p L.U, ∃ L' ∈ C, Cv L L' ψ
def ProductSliceStatement : Prop := ForAllTopologicalGroupsAtPrime fun p _ U _ _ => ∀ (I : Type) [Fintype I] (B : Finset I) (P : Pt p (I → U)) S, P ∈ FiniteOrderCharacters₂ p _ → S = {Ψ | ∏ i ∈ B, co Ψ i = ∏ i ∈ B, co P i} → (∃ F : Filter (ContinuousCharacterPoint p (I → U)), F.NeBot ∧ (∀ᶠ Ψ in F, Ψ.1 ∈ FiniteOrderCharacters₂ p _ ∧ Ψ.1 ∈ S) ∧
  ∀ R, HoldsOffThinSubset S R → ∀ᶠ Ψ in F, R Ψ.1) ∧ ∀ i, B ≠ {i} → (∀ R, HoldsOffThinSet R → HoldsOffThinSubset S fun Ψ => R (co Ψ i)) ∧ ∀ T (R : Pt p (U × U) → Prop), T.erase i ≠ ∅ → T.erase i ≠ B.erase i → HoldsOffThinSet R → HoldsOffThinSubset S fun Ψ => R ((co Ψ i).coprod (∏ j ∈ T, co Ψ j))
def OfZ' : Prop := SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ DeepGroupProperties ∧ BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist → (TensorExtensionFoxMatrices → OpenLayersHaveFamiliesOnPowers) ∧ ProductSliceStatement ∧ (OpenLayersHaveFamiliesOnPowers → OrthogonalIsFixed → NoMapsAtGeneralPairs → NP → X1 → LayerClassClosedUnderCoverings) ∧ (LayerClassClosedUnderCoverings → ProductSliceStatement → FamilySectionsRegularAtGoodPoints)
end ProPGrothendieck.VirtuallySolubleAction
