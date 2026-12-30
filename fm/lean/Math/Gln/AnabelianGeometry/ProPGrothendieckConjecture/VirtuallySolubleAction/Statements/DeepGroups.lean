import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V]
abbrev ContinuousCharacterPoint : Type := {ψ : Pt p V // Continuous ψ}
def Br : Subalgebra (PadicAlgCl p) (ContinuousCharacterPoint p V → ℂ_[p]) := Algebra.adjoin _ {f | ∃ φ ∈ BoundedCharacterFunctions p V, f = φ ∘ Subtype.val}
def HasFreeFiniteRankHomology [IsTopologicalGroup V] : Prop := CompactSpace V ∧ TotallyDisconnectedSpace V ∧ ProP p V ∧ ∃ (n : ℕ) (x : Fin n → V) (χ : V →* MvPowerSeries (Fin n) ℤ_[p]), Continuous χ ∧ (∀ i, χ (x i) = 1 + X i) ∧ Dense (Subgroup.closure (Set.range x) : Set V)
variable {p V}
def vl (Ψ : ContinuousCharacterPoint p V) : Br p V →+* ℂ_[p] := (Pi.evalRingHom _ Ψ).comp (Br p V).val.toRingHom
def CocycleSectionsAlongFamily {U : Type} [Group U] [TopologicalSpace U] (θ : U →* Br p V) : Submodule (Br p V) (U → Br p V) := Submodule.span _ {s | ∀ Ψ, vl Ψ ∘ s ∈ ContinuousTwistedCocycles ((vl Ψ).toMonoidHom.comp θ)}
end
def ForAllTopologicalGroupsAtPrime (T : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V], HasFreeFiniteRankHomology p V → T p V
def LayersAndProductsFreeHomology : Prop := IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ U U' : Subgroup Q, IsOpen (U : Set Q) → IsOpen (U' : Set Q) → HasFreeFiniteRankHomology p U ∧ HasFreeFiniteRankHomology p (U × U') ∧ ∀ (I : Type) [Fintype I], HasFreeFiniteRankHomology p (I → U)
def BoundedRingNoetherianFactorial : Prop := ForAllTopologicalGroupsAtPrime fun p _ V _ _ => IsNoetherianRing (Br p V) ∧ (∃ _ : IsDomain (Br p V), UniqueFactorizationMonoid (Br p V)) ∧ (∀ P : Ideal (Br p V), P.IsPrime → ∃ Ψ, RingHom.ker (vl Ψ) = P) ∧
  (∀ φ, φ ∈ BoundedCharacterFunctions p V ↔ φ ∘ Subtype.val ∈ Br p V) ∧ (∀ S, IsPrimeDivisorOfDisc S ↔ ∃ f : Br p V, Prime f ∧ S = Subtype.val '' {Ψ | vl Ψ f = 0}) ∧
  ∀ (U : Type) [Group U] [TopologicalSpace U] [CompactSpace U] (j : U → V) (ω : Pt p V → Pt p U), ∀ ζ ∈ FiniteOrderCharacters₂ p U, Continuous j → (∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y) → ∀ φ ∈ BoundedCharacterFunctions p U, φ ∘ ω ∈ BoundedCharacterFunctions p V
def ForAllCharacterFamilies (T : ∀ (p : ℕ) [Fact p.Prime] (U V : Type) [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V] (h : ℕ), (Fin h ⊕ Fin h → U) → ((U →* Br p V) → Prop) → Prop) : Prop := IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ =>
  ∀ (U : Subgroup Q) h (x : _ → U) (χ : _ →* SurfacePowerSeriesRing p h) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V], IsUniversalSurfaceCharacter x χ → HasFreeFiniteRankHomology p V → T p U V h x fun θ => ∃ (j : U → V) (ζ : Pt p U), Continuous j ∧ ζ ∈ FiniteOrderCharacters₂ p U ∧ ∀ Ψ y, vl Ψ (θ y) = Ψ.1 (j y) * ζ y
def SectionsFoxVectorsFibres : Prop := ForAllCharacterFamilies fun p _ U V _ _ _ _ h x F => ∀ θ, F θ → (∀ w, SurfaceGroupOuterActions.mu (θ ∘ x - 1) w = 0 ↔ ∃ s ∈ CocycleSectionsAlongFamily θ, s ∘ x = w) ∧ (∀ y, ∃ α : _ → Br p V, ∑ i, α i * (θ (x i) - 1) = θ y - 1 ∧ ∀ Ψ, ∀ c ∈ ContinuousTwistedCocycles ((vl Ψ).toMonoidHom.comp θ), c y = ∑ i, vl Ψ (α i) * c (x i)) ∧
  ∀ Ψ ψ, ψ = (vl Ψ).toMonoidHom.comp θ → (∀ s ∈ CocycleSectionsAlongFamily θ, vl Ψ ∘ s ∈ ContinuousTwistedCocycles ψ) ∧ (ψ ≠ 1 → ContinuousTwistedCocycles ψ = Submodule.span _ ((vl Ψ ∘ ·) '' (CocycleSectionsAlongFamily θ : Set (U → Br p V))) ∧ Module.finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = 2 * h - 1) ∧ ∀ w, SurfaceGroupOuterActions.mu (ψ ∘ x - 1) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w
def PrimitivesFromValuesAndPairing : Prop := ForAllCharacterFamilies fun p _ _ V _ _ _ _ h x F => ∀ θ θ', F θ → F θ' → ∃ κ : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (Br p V), (∀ y, ∃ (α : _ → Br p V) (β : Matrix _ _ (Br p V)), ∀ Ψ ψ χ v c b, ψ = (vl Ψ).toMonoidHom.comp θ → χ = (vl Ψ).toMonoidHom.comp θ' →
    v ∈ ContinuousTwistedCocycles ψ → c ∈ ContinuousTwistedCocycles χ → IsCupProductPrimitive₂ ψ χ v c b → b y = ∑ i, vl Ψ (α i) * b (x i) + ∑ i, ∑ j, vl Ψ (β i j) * v (x i) * c (x j)) ∧ ∀ Ψ ψ χ, ψ = (vl Ψ).toMonoidHom.comp θ → χ = (vl Ψ).toMonoidHom.comp θ' →
  (∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∀ w, (∃ b, IsCupProductPrimitive₂ ψ χ v c b ∧ b ∘ x = w) ↔ SurfaceGroupOuterActions.mu ((ψ * χ) ∘ x - 1) w = ∑ i, ∑ j, vl Ψ (κ i j) * v (x i) * c (x j)) ∧ (ψ * χ = 1 → pq χ (ContinuousTwistedCocycles ψ) = TwistedCoboundaries χ ∧ pq χ (TwistedCoboundaries ψ) = ContinuousTwistedCocycles χ)
def SaturatedFamilies₂ : Prop := IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ (U : Subgroup Q) (θ : U →* Br p U) (M : Fa p U), IsOpen (U : Set Q) → (∀ Ψ y, vl Ψ (θ y) = Ψ.1 y) → (∀ ψ : Pt p U, Continuous ψ → TwistedCoboundaries ψ ≤ M ψ) → sat (sat M) = sat M ∧
  (∃ W ≤ CocycleSectionsAlongFamily θ, (∀ (a : Br p U), ∀ s ∈ CocycleSectionsAlongFamily θ, a ≠ 0 → a • s ∈ W → s ∈ W) ∧ ⇑θ - 1 ∈ W ∧ (∀ Ψ : ContinuousCharacterPoint p U, sat M Ψ.1 = Submodule.span _ ((vl Ψ ∘ ·) '' (W : Set (U → Br p U)))) ∧ ∀ F, (∀ ψ, F ψ ↔ Module.finrank ℂ_[p] (sat M ψ) = Module.finrank (Br p U) W) →
    HoldsOffThinSet F ∧ ∀ S, IsPrimeDivisorOfDisc S → HoldsOffThinSubset S F) ∧ (∀ W ≤ CocycleSectionsAlongFamily θ, (∀ Ψ : ContinuousCharacterPoint p U, M Ψ.1 = TwistedCoboundaries Ψ.1 ⊔ Submodule.span _ ((vl Ψ ∘ ·) '' (W : Set (U → Br p U)))) → HoldsOffThinSet fun ψ => sat M ψ = M ψ) ∧
  ∀ M' : Fa p U, sat M = M → sat M' = M' → (∀ ψ, IsGenericPointOf Set.univ ψ → M ψ ≤ M' ψ → M ≤ M') ∧ HoldsOffThinSet (fun ψ => sat (M ⊓ M') ψ = M ψ ⊓ M' ψ ∧ sat (M ⊔ M') ψ = M ψ ⊔ M' ψ ∧ ∀ χ, χ * ψ = 1 → pp M ψ = pq ψ (M χ)) ∧ pp (pp M) = M
def DeepGroupProperties : Prop := ForAllGroupsAndSublayers fun p _ _ _ _ _ G _ U => (∀ R R', HoldsForDeepGroups p G U R → HoldsForDeepGroups p G U R' → HoldsForDeepGroups p G U fun N => R N ∧ R' N) ∧ ∀ O ≤ U, IsOpenCharacteristicSubgroup O → HomologyTrivialStabilizer p G O ≤ HomologyTrivialStabilizer p G U ∧ (∀ d, G ≤ Subgroup.normalizer (dr (HomologyTrivialStabilizer p G O) d : Set _) ∧ dr (HomologyTrivialStabilizer p G O) (d + 1) = ⁅dr (HomologyTrivialStabilizer p G O) d, dr (HomologyTrivialStabilizer p G O) d⁆) ∧
  ∀ K ≤ HomologyTrivialStabilizer p G U, ∃ r : K →* MulAut U, rs K U = Set.range (fun k => ⇑(r k)) ∧ ∀ k, Continuous (r k) ∧ (∀ y, (r k y).1 = k.1 y) ∧ ∀ ψ : Pt p U, Continuous ψ → ∀ y, ψ (r k y) = ψ y
def OfK : Prop := (BoundedRingNoetherianFactorial → SectionsFoxVectorsFibres ∧ (SectionsFoxVectorsFibres → PrimitivesFromValuesAndPairing) ∧ (LayersAndProductsFreeHomology → SectionsFoxVectorsFibres → PrimitivesFromValuesAndPairing → SaturatedFamilies₂) ∧ (FiniteOrderZerosOnWalls → BoundedFunctionRingProperties))
end ProPGrothendieck.VirtuallySolubleAction
