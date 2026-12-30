import Gln.AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.ActionAndFrobenius
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.Part01
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.ConstructibleSets

namespace PadicSections
namespace G
namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section
abbrev ReductionIndex (d n : ℕ) : Type := (Fin d × Fin d) ⊕ (Fin n × Bool)
def IsPlaneModelPresentation {k : Type} [Field k] {n : ℕ} (X : Cu k n) (d e : ℕ) (f h : X.L) (y : ReductionIndex d n → k) : Prop := Transcendental k f ∧
  Module.finrank (IntermediateField.adjoin k {f}) X.L = e ∧ IntermediateField.adjoin k {f, h} = ⊤ ∧
  (∀ i j : Fin d, e ≤ j → y (.inl (i, j)) = 0) ∧ h ^ e = ∑ i : Fin d, ∑ j : Fin d, y (.inl (i, j)) • (f ^ (i : ℕ) * h ^ (j : ℕ)) ∧
  ∀ c (V : HPlace k X.L), V = X.S c ↔ f ∈ V.1 ∧ ValAt V f (y (.inr (c, false))) ∧ ValAt V h (y (.inr (c, true)))
def FixesBothFunctions {k : Type} [Field k] {n : ℕ} (X : Cu k n) (f h : X.L) (φ : X.A ≃+* X.A) : Prop :=
  φ (algebraMap _ _ f) = algebraMap _ _ f ∧ φ (algebraMap _ _ h) = algebraMap _ _ h
def P3 : Prop := ForAllCurvePairs fun _ _ _ n k k' _ _ X X' _ _ _ _ => ∀ d e f h f' h' (y : ReductionIndex d n → k) (s : k →+* k'), IsPlaneModelPresentation X d e f h y → IsPlaneModelPresentation X' d e f' h' (s ∘ y) →
  ∃ θ : X.L →+* X'.L, IsLabelledHomOver X X' s θ ∧ θ f = f' ∧ θ h = h' ∧ (Function.Surjective s → Function.Surjective θ)
def P6 : Prop := ∀ p g n d e : ℕ, p.Prime → ∀ (k k' : Type) [Field k] [Field k'] [IsAlgClosed k] [IsAlgClosed k'] [CharP k p] (X' : Cu k' n),
  IsHyperbolicCurveData k' X'.L X'.A g X'.S → ∀ (s : k →+* k') y f' h', IsPlaneModelPresentation X' d e f' h' (s ∘ y) → ∃ (X : Cu k n) (f h : X.L), IsHyperbolicCurveData k X.L X.A g X.S ∧ IsPlaneModelPresentation X d e f h y
def P7 : Prop := ∀ (g n d e : ℕ) (k : Type) [Field k] [IsAlgClosed k] (U : Ultrafilter ℕ) (X : ℕ → Cu k n) (f h : ∀ i, (X i).L) (y : ℕ → ReductionIndex d n → k),
  (∀ i, IsHyperbolicCurveData k (X i).L (X i).A g (X i).S ∧ IsPlaneModelPresentation (X i) d e (f i) (h i) (y i)) → ∀ Y io pl, IsUltralimitCurve g U X Y io pl → ∃ fs hs : Y.L,
    io fs = UltralimitFunctionField.mk U f ∧ io hs = UltralimitFunctionField.mk U h ∧ IsPlaneModelPresentation Y d e fs hs (fun a => UltralimitFunctionField.mk U fun i => y i a) ∧ ∀ V, valAt (pl V) fs = UltralimitFunctionField.mk U fun i => valAt (V i) (f i)
def ExistsActionFixedModel : Prop := ForAllMarkedCurveSystems fun _ _ g n K _ _ _ _ => ∀ (Y : Cu (HE.Cl K) n) mA, IsHyperbolicCurveData _ Y.L Y.A g Y.S → CurveWithGaloisAction.IsCompatibleGaloisAction Y.S mA →
  ∃ d e f h y, IsPlaneModelPresentation Y d e f h y ∧ TowerReductionStatements.IsSeparatingTranscendental₂ (K := K) f ∧ ∀ s, mA s f = f ∧ mA s h = h ∧ ∀ a, s (y a) = y a
def ReducesAtAlmostAllPlaces : Prop := ForAllMarkedCurveSystems fun p l g n K _ Β X ph => ∀ (Y : Cu (HE.Cl K) n) mA, IsHyperbolicCurveData _ Y.L Y.A g Y.S → CurveWithGaloisAction.IsCompatibleGaloisAction Y.S mA →
  Red Β X ph l g True Y mA → ∃ (d e : ℕ) (y : ValuationSubring K → ReductionIndex d n → kF (K := K) p) (S : Set (ValuationSubring K)), S.Finite ∧
    Rat Β y ∧ FrobeniusMatchingMonomialMatrix.Res Β y ∧ ∀ v ∉ S, v ∉ Β.S₀ → ∃ f h, IsPlaneModelPresentation (X v) d e f h (y v) ∧ FixesBothFunctions (X v) f h (ph v)

end
end AdditionalMarkingTuples
end G
end PadicSections
