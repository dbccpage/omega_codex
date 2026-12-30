import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MultiplicityOne.StrongMultiplicityOne
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.PrymTorelli.TraceStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04

noncomputable section
namespace ProPGrothendieck.MultiplicityOne₅
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.HyperbolicCurves.PrymTorelli ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.CurveTowers
section
variable (p : ℕ) [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] (F : Filter G) (R : G → MulAut Q → MulAut Q → Prop)
def EqualTracesOnCharacteristicLayers : Prop := ∀ O : OpenSubgroup Q, HyperbolicCurves.SubgroupLayerCondition O.toSubgroup → ∀ ψ : CharacterDisc p O.toSubgroup, HyperbolicCurves.Tr ψ → ∀ᶠ x in F, ∀ k l (n m : MulAut O.toSubgroup), R x k l → (∀ y, (n y : Q) = k y) → (∀ y, (m y : Q) = l y) → traceOnCocycles ψ n = traceOnCocycles ψ m
variable {p} {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] {M : IntermediateField (PadicAlgCl p) Ω} (h : Ge M →* Q)
def FixesPadicFieldAndActsBy (γ : RingAut Ω) (k : MulAut Q) : Prop := (∀ c : ℚ_[p], γ (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) = algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) ∧ ActsByRelation h γ (k · = ·)
end
def OneConjugationMatchesTraces : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (α β : G →* MulAut Y.Q), (Continuous fun z : G × Y.Q => α z.1 z.2) → (Continuous fun z : G × Y.Q => β z.1 z.2) →
  (∀ N : OpenSubgroup Y.Q, ∃ O ≤ N, HyperbolicCurves.SubgroupLayerCondition O.toSubgroup) → closure {x | ∃ (θ : MulAut Y.Q) (q : Y.Q), Continuous θ ∧ θ * α x * θ⁻¹ = MulAut.conj q * β x} ∈ 𝓝 1 →
  ∃ θ : MulAut Y.Q, Continuous θ ∧ ∀ x φ, φ = θ * α x * θ⁻¹ * (β x)⁻¹ → EqualTracesOnCharacteristicLayers p (𝓝 1) fun y k l => l = β y ∧ k = φ * l * φ⁻¹
def CommutesOnFormsOfEqualTraces : Prop := CurveTowers.ForAllGeometricGroupMaps fun p _ Ω _ _ Y M h => 6 ≤ Y.g → (∀ t : M, Module.finrank (PadicAlgCl p)⟮t⟯ M ≠ 2) → ∀ φ : MulAut Y.Q, Continuous φ → (∀ ψ : CharacterDisc p Y.Q, HyperbolicCurves.Tr ψ → ∀ᶠ γ in fixingFiniteSetFilter Ω, ∀ k, FixesPadicFieldAndActsBy h γ k → traceOnCocycles ψ (φ * k * φ⁻¹) = traceOnCocycles ψ k) →
  ∀ᶠ γ in fixingFiniteSetFilter Ω, ∀ k, FixesPadicFieldAndActsBy h γ k → ∀ l : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ y, l (φ (k y)) = l (k (φ y))
def InnerOfEqualTracesOnAllLayers : Prop := CurveTowers.ForAllGeometricGroupMaps fun p _ Ω _ _ Y _ h => (∀ N : OpenSubgroup Y.Q, ∃ O ≤ N, HyperbolicCurves.SubgroupLayerCondition O.toSubgroup) ∧ ∃ N : OpenSubgroup Y.Q, ∀ φ : MulAut Y.Q, Continuous φ → (∀ y, y⁻¹ * φ y ∈ N) →
  (EqualTracesOnCharacteristicLayers p (fixingFiniteSetFilter Ω) fun γ k l => FixesPadicFieldAndActsBy h γ l ∧ k = φ * l * φ⁻¹) → ∃ d, φ = MulAut.conj d
def ConjugateNearOneOfDenselyConjugate : Prop := ForAllExtensionsOfCurveGroup fun _ _ l _ _ d _ _ o _ => l → d → o
def FormOfConjugateNearOne : Prop := ForAllExtensionsOfCurveGroup fun _ _ l _ _ _ _ _ o c => l → o → c
def ConjugateNearOneOfForm : Prop := ForAllExtensionsOfCurveGroup fun _ _ _ _ _ _ _ _ o c => c → o
def EmbedsInPadicFieldOfFinitelyGenerated : Prop := ForAllExtensionsOfCurveGroup fun _ _ l f n _ _ _ _ _ => f ∨ n → l
def DenselyConjugateOfFrobeniusConjugate : Prop := ForAllExtensionsOfCurveGroup fun _ _ _ _ n d r _ _ _ => n → r → d
theorem strongMultiplicityOne_and_frobenius_of_premises (nr : ConjugateNearOneOfDenselyConjugate) (ds : FormOfConjugateNearOne) (co : ConjugateNearOneOfForm) (eb : EmbedsInPadicFieldOfFinitelyGenerated) (fr : DenselyConjugateOfFrobeniusConjugate) : StrongMultiplicityOne₅ ∧ MultiplicityOneAtFrobenius := by
  refine ⟨?_, ?_⟩ <;> intro p _ K Ω Q E _ _ _ _ _ M _ _ _ _ _ _ _ _ _ g a b h j π a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 <;>
    have nr := nr p K Ω Q E M g a b h j π a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 <;> have ds := ds p K Ω Q E M g a b h j π a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 <;>
    have eb := eb p K Ω Q E M g a b h j π a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2
  · intro l
    have co := co p K Ω Q E M g a b h j π a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2
    replace l := l.elim id fun f => eb (.inl f)
    exact ⟨⟨fun d => ds l (nr l d), fun c => let ⟨θ, o⟩ := co c; mem_of_superset o fun x m => subset_closure ⟨θ, m⟩⟩, ds l, co⟩
  · exact fun n r => ds (eb (.inr n)) (nr (eb (.inr n)) (fr p K Ω Q E M g a b h j π a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 n r))
def MultiplicityOneImplications : Prop := (CommutesOnFormsOfEqualTraces → CurveTowers.ProperLayersNotHyperelliptic → HyperbolicCurves.NonabelianMapGeometricIff → InnerOfEqualTracesOnAllLayers) ∧ (OneConjugationMatchesTraces → InnerOfEqualTracesOnAllLayers → ConjugateNearOneOfDenselyConjugate)
end ProPGrothendieck.MultiplicityOne₅
