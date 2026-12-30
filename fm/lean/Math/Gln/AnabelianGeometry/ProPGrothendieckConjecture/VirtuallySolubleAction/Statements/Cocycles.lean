import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Matrix Filter PowerSeries
open scoped Classical
section
variable {A U S : Type} [CommRing A] [Fintype S] (ρ : U → Matrix S S A)
def MatrixCoboundaries₂ : Submodule A (U → S → A) := LinearMap.range (LinearMap.pi fun x => (ρ x - 1).mulVecLin)
variable [Group U] [TopologicalSpace U] [TopologicalSpace A]
def MatrixCocycles₃ : Submodule A (U → S → A) := Submodule.span A {b | Continuous b ∧ ∀ x y, b (x * y) = b x + ρ x *ᵥ b y}
def IsInvariantSectionGraph (N : Set (U → U)) (o : S) (Y : Submodule A (U → A)) (M : Submodule A (U → S → A)) : Prop := MatrixCoboundaries₂ ρ ≤ M ∧ M ≤ MatrixCocycles₃ ρ ∧ (∀ c, c ∈ Y ↔ ∃ b ∈ M, (b · o) = c) ∧ ∀ b ∈ M, ((b · o) = 0 → b ∈ MatrixCoboundaries₂ ρ) ∧ ∀ k ∈ N, b ∘ k ∈ M
end
def mt {A U I : Type} [CommRing A] (χ g : I → U → A) (D : Finset (Finset I)) (x : U) : Matrix D D A := of fun T J => if J.1 ⊆ T.1 then (∏ i ∈ J.1, χ i x) * ∏ i ∈ T.1 \ J.1, g i x else 0
section
variable {p : ℕ} [Fact p.Prime] {U V : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]
def HasNoInvariantMap (N : Set (U → U)) (ψ χ : Pt p U) (Y : Submodule ℂ_[p] (U → ℂ_[p])) : Prop := ∀ Γ : Submodule ℂ_[p] ((U → ℂ_[p]) × (U → ℂ_[p])), (∀ c ∈ Y, ∃ z, (c, z) ∈ Γ) →
  (∀ w ∈ Γ, w.1 ∈ Y ∧ w.2 ∈ ContinuousTwistedCocycles χ ∧ (w.1 ∈ TwistedCoboundaries ψ → w.2 ∈ TwistedCoboundaries χ) ∧ ∀ k ∈ N, (w.1 ∘ k, w.2 ∘ k) ∈ Γ) → ∀ w ∈ Γ, w.2 ∈ TwistedCoboundaries χ
def FamilySectionsAlong (θ : U →* Br p V) (Y : Fa p U) : Submodule (Br p V) (U → Br p V) := Submodule.span _ {s | ∀ Ψ, vl Ψ ∘ s ∈ Y ((vl Ψ).toMonoidHom.comp θ)}
end
def DerivativesAtPoint : Prop := ForAllTopologicalGroupsAtPrime fun p _ V _ _ => ∀ (Ψ : ContinuousCharacterPoint p V) (x : V → ℂ_[p]), x ∈ ContinuousTwistedCocycles (1 : Pt p V) → ∃ (e : Br p V →+* DualNumber ℂ_[p]) (P : ℕ → ContinuousCharacterPoint p V) (t : ℕ → ℂ_[p]),
  (∀ f, (e f).fst = vl Ψ f ∧ Tendsto (fun n => t n * (vl (P n) f - vl Ψ f)) atTop (nhds (e f).snd)) ∧ ∀ y, (e (uc p V y)).snd = Ψ.1 y * x y ∧ (x y = 0 → ∀ n, (P n).1 y = Ψ.1 y)
def LimitCocycleContinuous : Prop := ∀ (p : ℕ) [Fact p.Prime] (U S : Type) [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [Fintype S] (ρ : U → Matrix S S ℂ_[p]) (b : U → S → ℂ_[p]) (f : ℕ → U → S → ℂ_[p]), Continuous ρ → ρ 1 = 1 →
  (∀ x y, ρ (x * y) = ρ x * ρ y ∧ b (x * y) = b x + ρ x *ᵥ b y) → (∀ n, Continuous (f n)) → Tendsto f atTop (nhds b) → Continuous b
def AV' : Prop := ForAllTopologicalGroupsAtPrime fun p _ V _ _ => ∀ Ψ : ContinuousCharacterPoint p V, Ψ.1 ∈ FiniteOrderCharacters₂ p V → (∀ f, vl Ψ f ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p])) ∧ ∀ (J : Type) (W : Submodule (Br p V) (J → Br p V)), ∀ c ∈ vs (vl Ψ) W,
  (∀ j, c j ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p])) → ∃ s ∈ W, vl Ψ ∘ s = c
def CocycleTransferStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (U O S : Type) [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [Group O] [TopologicalSpace O] [Fintype S] (j : O →* U) (ρ : U → Matrix S S ℂ_[p]), Topology.IsOpenEmbedding j →
  Continuous ρ → ρ 1 = 1 → (∀ x y, ρ (x * y) = ρ x * ρ y) → (∀ b ∈ MatrixCocycles₃ ρ, b ∘ j ∈ MatrixCoboundaries₂ (ρ ∘ j) → b ∈ MatrixCoboundaries₂ ρ) ∧ ∃ τ : (O → S → ℂ_[p]) →ₗ[ℂ_[p]] U → S → ℂ_[p], (∀ b ∈ MatrixCocycles₃ ρ, τ (b ∘ j) - b ∈ MatrixCoboundaries₂ ρ) ∧ ∀ b ∈ MatrixCocycles₃ (ρ ∘ j), τ b ∈ MatrixCocycles₃ ρ ∧
    (∀ (k : U ≃* U) (k' : O → O), Continuous k → j ∘ k' = k ∘ j → ρ ∘ k = ρ → τ (b ∘ k') - τ b ∘ k ∈ MatrixCoboundaries₂ ρ) ∧ ∀ o (ψ : Pt p U), ∀ c ∈ ContinuousTwistedCocycles ψ, (∀ x, ρ x o = Pi.single o (ψ x)) → (b · o) = c ∘ j → (τ b · o) - c ∈ TwistedCoboundaries ψ
def OrthogonalIsFixed : Prop := A4 fun p _ _ _ _ U N Y _ => ∀ ψ : Pt p U, Continuous ψ → yk N ψ (ContinuousTwistedCocycles ψ) ≤ Y ψ ∧ ∀ g ∈ pp Y ψ, ∀ k ∈ N, g ∘ k = g
def NoMapsAtGeneralPairs : Prop := A4 fun p _ _ _ _ U N Y _ => HoldsOffThinSet (IsGoodPointOfFamily N Y) ∧ HoldsOffThinSet fun Ψ : Pt p (U × U) => HasNoInvariantMap N (Ψ.comp (.inl _ _)) (Ψ.comp (.inr _ _)) (Y (Ψ.comp (.inl _ _)))
def NP : Prop := A4 fun p _ _ _ _ U N Y _ => ∀ (I : Type) [Fintype I] (T : Finset I), ∀ i ∈ T, ∀ (Ψ Ψ₀ : ContinuousCharacterPoint p (I → U)) f, T ≠ {i} → RingHom.ker (vl Ψ) = Ideal.span {f} → vl Ψ₀ f = 0 → Ψ₀.1 ∈ FiniteOrderCharacters₂ p _ → IsGoodPointOfFamily N Y (co Ψ₀.1 i) →
  HasNoInvariantMap N (co Ψ.1 i) (∏ j ∈ T, co Ψ.1 j) (Y (co Ψ.1 i))
def X1 : Prop := A4 fun p _ _ _ _ U N Y _ => HoldsOffThinSet fun Ψ : Pt p (U × U) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → ∀ g ∈ pp Y ψ, ∃ M, IsInvariantSectionGraph (fun x => !![χ x, 0; χ x * g x, χ x * ψ x]) N 0 (Y χ) M
def A5 (T : ∀ (p : ℕ) [Fact p.Prime] (U I : Type) [Group U] [TopologicalSpace U], Set (U → U) → Fa p U → Fa p U → (I → U →* Br p (I → U)) → (I → U → Br p (I → U)) → Prop) : Prop := A4 fun p _ _ _ _ U N Y X =>
  ∀ (I : Type) [Fintype I] (s : I → U → Br p U) (θ : I → U →* Br p (I → U)) g, (∀ i, s i ∈ FamilySectionsAlong (uc p U) X ∧ θ i = (uc p _).comp (.mulSingle (fun _ => U) i) ∧ ∀ Ψ (ψ : ContinuousCharacterPoint p U), ψ.1 = co Ψ.1 i → vl Ψ ∘ g i = vl ψ ∘ s i) → T p U I N Y X θ g
def FamilySectionsRegularAtGoodPoints : Prop := A5 fun p _ U I _ _ N Y _ θ g => ∀ S : Finset I, ∃ M : ∀ i, Submodule (Br p (I → U)) (U → Finset.Icc {i} S → Br p (I → U)), ∀ Ψ : ContinuousCharacterPoint p (I → U), Ψ.1 ∈ FiniteOrderCharacters₂ p _ → ∀ M' : ∀ i, Submodule ℂ_[p] (U → Finset.Icc {i} S → ℂ_[p]),
  (∀ i, M' i = Submodule.span _ ((fun b x => vl Ψ ∘ b x) '' (M i : Set (U → _ → Br p (I → U))))) → (∀ i o, o.1 = {i} → M i ≤ MatrixCocycles₃ (mt (θ ·) g _) ∧ (IsGoodPointOfFamily N Y (co Ψ.1 i) → IsInvariantSectionGraph (mt (co Ψ.1 ·) (vl Ψ ∘ g ·) _) N o (Y (co Ψ.1 i)) (M' i))) ∧
  ∀ b : ∀ i, M' i, (∀ i o, o.1 = {i} → IsGoodPointOfFamily N Y (co Ψ.1 i) ∧ ((b i).1 · o) = vl Ψ ∘ g i) → (fun x T => ∑ i ∈ S, Function.extend Subtype.val ((b i).1 x) 0 T.1 - ∏ i ∈ T.1, vl Ψ (g i x)) ∈ MatrixCoboundaries₂ (mt (co Ψ.1 ·) (vl Ψ ∘ g ·) (Finset.Ioc ∅ S))
def XL' : Prop := A4 fun p _ _ _ _ U N Y X => ∀ ψ : ContinuousCharacterPoint p U, ψ.1 ∈ FiniteOrderCharacters₂ p U → ∀ s ∈ FamilySectionsAlong (uc p U) X, ∀ (a k : ℕ) (E : U → ℂ_[p]⟦X⟧) (R : (U → ℂ_[p]⟦X⟧) → Prop), IsGoodPointOfFamily N Y (ψ.1 ^ a) → (∀ y, E y = rescale (vl ψ (s y)) (PowerSeries.exp _)) →
  (∀ b, R b ↔ ∃ r : ℂ_[p]⟦X⟧, ∀ y ∈ ψ.1.ker, PowerSeries.X ^ k ∣ b y - r * (E y - 1)) → ∃ M : Submodule ℂ_[p] (U → ℂ_[p]⟦X⟧), (∀ c, c ∈ Y (ψ.1 ^ a) ↔ ∃ b ∈ M, constantCoeff ∘ b = c) ∧ ∀ b ∈ M, (∀ n, Continuous fun y => coeff n (b y)) ∧
    (∀ y ∈ ψ.1.ker, ∀ z, PowerSeries.X ^ k ∣ b (y * z) - b y - E y * b z) ∧ (∀ u ∈ N, b ∘ u ∈ M) ∧ (constantCoeff ∘ b ∈ TwistedCoboundaries (ψ.1 ^ a) → R b) ∧ (a = 1 → constantCoeff ∘ b = vl ψ ∘ s → R ((PowerSeries.X : ℂ_[p]⟦X⟧) • b))
def TwoLinesComparison : Prop := ∀ (C A Γ J : Type) [Field C] [CommRing A] [Algebra C A] [Fintype J] (s : Fin 2 → A →ₐ[C] C⟦X⟧) (e : A →ₐ[C] C) (ρ : Γ → Matrix J J A) (ξ : J → A) (ξ' : Fin 2 → J → C⟦X⟧) (b : Γ →₀ C) (Y : Submodule C (J → C)),
  (∀ i, Function.Injective (s i) ∧ (∀ a, constantCoeff (s i a) = e a) ∧ s i ∘ ξ = (X : C⟦X⟧) • ξ' i) → (∀ u, ρ u *ᵥ ξ = ξ) → (b.sum fun _ c => c) = 0 →
  IsLeast {Y | LinearMap.range ((b.sum fun u c => c • (ρ u).map e) ^ Fintype.card J).mulVecLin ≤ Y ∧ ∀ u, ∀ v ∈ Y, (ρ u).map e *ᵥ v ∈ Y} Y → constantCoeff ∘ ξ' 0 ∈ Y → constantCoeff ∘ ξ' 0 ≠ 0 →
  (∀ k : ℕ, ∃ M : Submodule C (J → C⟦X⟧), (∀ v ∈ Y, ∃ w ∈ M, constantCoeff ∘ w = v) ∧ ξ' 0 ∈ M ∧ ∀ w ∈ M, (∀ u, (ρ u).map (s 0) *ᵥ w ∈ M) ∧ (constantCoeff ∘ w = 0 → ∃ r : C⟦X⟧, ∀ j, X ^ k ∣ w j - r * ξ' 0 j)) →
  constantCoeff ∘ ξ' 1 ∈ Y
open scoped MvPowerSeries.WithPiTopology in
def LineDenseInHull : Prop := IR.ForallSurfaceLayer fun p _ _ _ _ _ O h _ χ => ∃ e : (O → ℂ_[p]) → SurfacePowerSeriesRing p h →+* ℂ_[p]⟦X⟧, ∀ g ∈ ContinuousTwistedCocycles (1 : Pt p O), (∀ n, Continuous fun f => coeff n (e g f)) ∧ (∀ y, e g (χ y) = rescale (g y) (PowerSeries.exp _)) ∧
  ∀ g' ∈ ContinuousTwistedCocycles (1 : Pt p O), (∀ y, g y = 0 → g' y = 0) → ∀ f : SurfacePowerSeriesRing p h →₀ ℂ_[p], (f.sum fun a c => c • e g a) = 0 → (f.sum fun a c => c • e g' a) = 0
def OfZ : Prop := SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ DeepGroupProperties ∧ BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist → OrthogonalIsFixed ∧ NoMapsAtGeneralPairs ∧ (DerivativesAtPoint → LimitCocycleContinuous → NoMapsAtGeneralPairs → NP) ∧ (SplittingSymmetries → P1 → OrthogonalIsFixed → X1) ∧ (TensorExtensionFoxMatrices → DerivativesAtPoint → LimitCocycleContinuous → AV' → CocycleTransferStatement → OrthogonalIsFixed → NoMapsAtGeneralPairs → NP → X1 → FamilySectionsRegularAtGoodPoints) ∧ (FamilySectionsRegularAtGoodPoints → XL') ∧ (LineForCountablyManyWalls → OrthogonalIsFixed → NoMapsAtGeneralPairs → XL' → TwoLinesComparison → LineDenseInHull → H4)
end ProPGrothendieck.VirtuallySolubleAction
