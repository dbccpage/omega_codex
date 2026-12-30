import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] [Fintype I] (N : Set (V → V)) (χ : I → Pt p V) (g : I → V → ℂ_[p]) (ω : Pt p V)
def tv (x : V) (a : Finset I → ℂ_[p]) (S : Finset I) : ℂ_[p] := ∑ J ∈ S.powerset, ω x * (∏ i ∈ J, χ i x) * (∏ i ∈ S \ J, g i x) * a J
def IsTensorCocycle (b : V → Finset I → ℂ_[p]) : Prop := Continuous b ∧ ∀ x y, b (x * y) = b x + tv χ g ω x (b y)
def IsTensorCoboundary (b : V → Finset I → ℂ_[p]) : Prop := ∃ a, ∀ x, b x = tv χ g ω x a - a
def IsInvariantTensorSection (Y : Submodule ℂ_[p] (V → ℂ_[p])) (l : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → Finset I → ℂ_[p]) : Prop := IsTensorCoboundary χ g ω (l (⇑ω - 1)) ∧ ∀ c ∈ Y, IsTensorCocycle χ g ω (l c) ∧ (l c · ∅) = c ∧ ∀ k ∈ N, IsTensorCoboundary χ g ω (l (c ∘ k) - l c ∘ k)
def IsGoodPointOfFamily (Y : Fa p V) (ψ : Pt p V) : Prop := ψ ≠ 1 ∧ yk N ψ (Y ψ) = Y ψ ∧ HoldsOffThinSet fun χ => Module.finrank ℂ_[p] (Y ψ) = Module.finrank ℂ_[p] (Y χ) ∧ Module.finrank ℂ_[p] (pp Y ψ) = Module.finrank ℂ_[p] (pp Y χ)
abbrev co (Ψ : Pt p (I → V)) (i : I) : Pt p V := Ψ.comp (.mulSingle (fun _ => V) i)
end
def A4 (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (U : Subgroup Q), Set (U → U) → Fa p U → Fa p U → Prop) : Prop := ForAllGroupsAndCharacteristicLayers (AY' fun p _ Q _ _ G U₀ Y _ => ∀ (X : ∀ U : Subgroup Q, Fa p U) n, IsPersistentOfRank G U₀ X n →
  (∀ U ≤ U₀, IsOpen (U : Set Q) → X U ≤ Y U ⊓ pp (Y U)) → ∀ U ≤ U₀, IsOpen (U : Set Q) → HoldsForDeepGroups p G U fun N => T p Q U N (Y U) (X U))
def SingleSectionOffThinSet : Prop := A4 fun p _ _ _ _ U N Y _ => ∀ (I : Type) [Fintype I], HoldsOffThinSet fun Ψ : Pt p (Option I → U) => ∀ g : I → U → ℂ_[p], (∀ i, g i ∈ pp Y (co Ψ (some i))) → ∃ l, IsInvariantTensorSection N (fun i => co Ψ (some i)) g (co Ψ none) (Y (co Ψ none)) l ∧
  ∀ l', IsInvariantTensorSection N (fun i => co Ψ (some i)) g (co Ψ none) (Y (co Ψ none)) l' → ∀ c ∈ Y (co Ψ none), IsTensorCoboundary (fun i => co Ψ (some i)) g (co Ψ none) (l' c - l c)
def SectionRegularAtGoodPoints : Prop := A4 fun p _ _ _ _ U N Y _ => ∀ (I : Type) [Fintype I] (Ψ₀ : Pt p (Option I → U)) (s : Option I → Pt p U → U → ℂ_[p]), Continuous Ψ₀ → (∀ i, IsGoodPointOfFamily N Y (co Ψ₀ i) ∧ ∀ y, (s i · y) ∈ BoundedCharacterFunctions p U) →
  (∀ ψ : Pt p U, Continuous ψ → s none ψ ∈ Y ψ ∧ ∀ i, s (some i) ψ ∈ pp Y ψ) → ∃ d ∈ BoundedCharacterFunctions p (Option I → U), ∃ b : _ → U → Finset I → ℂ_[p], d Ψ₀ ≠ 0 ∧ (∀ y S, (b · y S) ∈ BoundedCharacterFunctions p _) ∧ HoldsOffThinSet fun Ψ => ∀ g l, (∀ i, g i = s (some i) (co Ψ (some i))) →
    IsInvariantTensorSection N (fun i => co Ψ (some i)) g (co Ψ none) (Y (co Ψ none)) l → (b Ψ · ∅) = d Ψ • s none (co Ψ none) ∧ IsTensorCoboundary (fun i => co Ψ (some i)) g (co Ψ none) (d Ψ • l (s none (co Ψ none)) - b Ψ)
def ConnectingClassOffThinSet : Prop := A4 fun p _ _ _ _ U N Y X => ∀ (I : Type) [Fintype I], HoldsOffThinSet fun Ψ : Pt p (I → U) => ∀ (g : I → U → ℂ_[p]) (l : ∀ i : I, _ →ₗ[ℂ_[p]] U → Finset {j // j ≠ i} → ℂ_[p]),
  (∀ i, g i ∈ X (co Ψ i) ∧ IsInvariantTensorSection N (fun j : {j // j ≠ i} => co Ψ j) (fun j => g j) (co Ψ i) (Y (co Ψ i)) (l i)) → ∃ a, a ∅ = 1 ∧ ∀ x S, ∑ i ∈ S, l i (g i) x (S.subtype _) = tv (co Ψ) g 1 x a S - a S
def ExtensionOnLineStatement : Prop := A4 fun p _ _ _ _ U N Y X => HoldsAtGeneralFiniteOrderPoints fun ψ : Pt p U => ∀ g ∈ X ψ, ∀ (a k : ℕ) (E : U → PowerSeries ℂ_[p]) (R : (U → PowerSeries ℂ_[p]) → Prop), IsGoodPointOfFamily N Y (ψ ^ a) → (∀ y, E y = PowerSeries.rescale (g y) (PowerSeries.exp _)) →
  (∀ b, R b ↔ ∃ s : PowerSeries ℂ_[p], ∀ y ∈ ψ.ker, PowerSeries.X ^ k ∣ b y - s * (E y - 1)) → ∃ l : (U → ℂ_[p]) →ₗ[ℂ_[p]] U → PowerSeries ℂ_[p], R (l (⇑(ψ ^ a) - 1)) ∧ (∀ c ∈ Y (ψ ^ a), (∀ n, Continuous fun y => PowerSeries.coeff n (l c y)) ∧
    (∀ y ∈ ψ.ker, PowerSeries.constantCoeff (l c y) = c y ∧ ∀ z ∈ ψ.ker, PowerSeries.X ^ k ∣ l c (y * z) - l c y - E y * l c z) ∧ ∀ u ∈ N, R (l (c ∘ u) - l c ∘ u)) ∧ (a = 1 → R (PowerSeries.X (R := ℂ_[p]) • l g))
def OfX : Prop := BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ GenericSplittingDichotomy ∧ CocycleSolutionsHaveNoPoles → (P1 → P2 → SingleSectionOffThinSet) ∧ (SingleSectionOffThinSet → SectionRegularAtGoodPoints) ∧ (SingleSectionOffThinSet → SectionRegularAtGoodPoints → ConnectingClassOffThinSet) ∧ (SingleSectionOffThinSet → SectionRegularAtGoodPoints → ConnectingClassOffThinSet → ExtensionOnLineStatement) ∧ (LeafTranslationRingHom → LA → ExtensionOnLineStatement → H4)
end ProPGrothendieck.VirtuallySolubleAction
