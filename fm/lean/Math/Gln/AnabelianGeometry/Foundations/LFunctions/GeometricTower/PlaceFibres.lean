import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FixedPlaceCount
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Constants
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.BaseChangeIsomorphism
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Existence
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree

noncomputable section

namespace PadicSections
namespace G
namespace PlaceFiberCount

open B KummerReductionSourceData

attribute [local instance] constantExtensionAlgebra

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem residueDegree_eq_place_deg (V : HPlace ka K) (hd : 1 ≤ V.deg) :
    EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) V.1 = V.deg := by
  have : Module.Finite ka (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    Module.finite_of_finrank_pos (by unfold HPlace.deg at hd; omega)
  let _ := PlaceResidueAlgebra V
  have hc : Nat.card (IsLocalRing.ResidueField V.1) = Nat.card ka ^ V.deg := by
    rw [← Nat.card_congr (PlaceQuotientEquivResidue V).toEquiv]
    exact Module.natCard_eq_pow_finrank
  unfold EigenvalueRatioUnit.placeDegreeLog
  rw [hc]
  exact Nat.log_pow Finite.one_lt_card _

theorem valuationSubring_mem_places_of_ne_top (s : ValuationSubring K) (hs : s ≠ ⊤) : s ∈ PlacesOverSubfield (K := K) ka := by
  refine ⟨hs, fun c => ?_⟩
  have := Fintype.ofFinite ka
  have hq : 1 < Nat.card ka := Finite.one_lt_card
  refine PlaceBelowFiniteField.mem_of_pow_eq_self _ _ (Nat.card ka) hq ?_
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

def Concl (k₁ : Subfield (AlgebraicClosure K)) (L₁ : IntermediateField K (AlgebraicClosure K))
    [Algebra k₁ L₁] : Prop :=
  (∀ x : HPlace k₁ L₁, x.1.comap (algebraMap K L₁) ≠ ⊤) ∧
    ∀ s : ValuationSubring K, s ≠ ⊤ →
      {x : HPlace k₁ L₁ | x.1.comap (algebraMap K L₁) = s}.Finite ∧
      {x : HPlace k₁ L₁ | x.1.comap (algebraMap K L₁) = s}.ncard = EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) s ∧
      1 ≤ EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) s

end


section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem kkMain (hK : IsFunField ka K) : Concl ka K (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) := by
  classical
  obtain ⟨F, _, _, ι, σ, h⟩ := ConstantBaseChange.constantBaseChangeExists_holds ka K hK 1 le_rfl
  let φ : ConstantFieldCompositum₃ ka K ≃+* F := ConstantBaseChange.ConstantExtensionEquivBaseChange hK h
  have hsy : ∀ y : F, φ.symm y = ConstantBaseChange.BaseChangeToConstantExtension hK h y := fun y => rfl
  have hio : ∀ y : K, φ (algebraMap K (ConstantFieldCompositum₃ ka K) y) = ι y := by
    intro y
    rw [← ConstantBaseChange.baseChangeToConstantExtension_iota (hK := hK) (h := h) (x := y), ← hsy, RingEquiv.apply_symm_apply]
  have hco : ∀ c : closureConstantSubfield ka K, φ (algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) c) =
      algebraMap (AlgebraicClosure ka) F (ConstantBaseChange.ConstantsEquivAlgebraicClosure ka K c) :=
    fun c => ConstantBaseChange.constantExtensionEquivBaseChange_const (hK := hK) (h := h) (c := c)
  let G : HPlace (AlgebraicClosure ka) F → HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) := fun V =>
    ⟨V.1.comap φ.toRingHom, fun c => by
      show φ (algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) c) ∈ V.1
      rw [hco]; exact V.2.1 _, fun ht => V.2.2 (by
      ext y
      refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
      have : φ.symm y ∈ V.1.comap φ.toRingHom := by rw [ht]; exact ValuationSubring.mem_top _
      have h2 : φ (φ.symm y) ∈ V.1 := this
      rwa [RingEquiv.apply_symm_apply] at h2)⟩
  let Hm : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) → HPlace (AlgebraicClosure ka) F := fun x =>
    ⟨x.1.comap φ.symm.toRingHom, fun a => by
      show φ.symm (algebraMap (AlgebraicClosure ka) F a) ∈ x.1
      have e := hco ((ConstantBaseChange.ConstantsEquivAlgebraicClosure ka K).symm a)
      rw [RingEquiv.apply_symm_apply] at e
      rw [← e, RingEquiv.symm_apply_apply]
      exact x.2.1 _, fun ht => x.2.2 (by
      ext y
      refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
      have : φ y ∈ x.1.comap φ.symm.toRingHom := by rw [ht]; exact ValuationSubring.mem_top _
      have h2 : φ.symm (φ y) ∈ x.1 := this
      rwa [RingEquiv.symm_apply_apply] at h2)⟩
  have hGH : ∀ x, G (Hm x) = x := by
    intro x
    apply Subtype.ext
    ext y
    show φ.symm (φ y) ∈ x.1 ↔ y ∈ x.1
    rw [RingEquiv.symm_apply_apply]
  have hHG : ∀ V, Hm (G V) = V := by
    intro V
    apply Subtype.ext
    ext y
    show φ (φ.symm y) ∈ V.1 ↔ y ∈ V.1
    rw [RingEquiv.apply_symm_apply]
  have hrel : ∀ V, (G V).1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1.comap ι := by
    intro V
    ext y
    show φ (algebraMap K (ConstantFieldCompositum₃ ka K) y) ∈ V.1 ↔ ι y ∈ V.1
    rw [hio]
  have hGi : Function.Injective G := fun V W e => by rw [← hHG V, ← hHG W, e]
  refine ⟨fun x => ?_, fun s hs => ?_⟩
  · rw [← hGH x, hrel]
    exact (ConstantBaseChange.comap_mem_of_isConstantBaseChange ka K _ F ι σ h (Hm x)).1
  · have hv := valuationSubring_mem_places_of_ne_top ka K s hs
    obtain ⟨hf, hn⟩ := ConstantBaseChange.constantBaseChange_places_over_place ka K _ F ι σ hK h s hv
    obtain ⟨t, θ, P, -, hPi, hdeg⟩ := ConstantBaseChange.exists_local_data_of_isFunField ka K hK s hv
    have hd1 : 1 ≤ B.HPlace.deg (⟨s, hv.2, hv.1⟩ : B.HPlace ka K) := by
      rw [← hdeg]; exact Irreducible.natDegree_pos hPi
    have hdF := residueDegree_eq_place_deg ka K (⟨s, hv.2, hv.1⟩ : B.HPlace ka K) hd1
    have hEq : {x : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) | x.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = s} =
        G '' {V : HPlace (AlgebraicClosure ka) F | V.1.comap ι = s} := by
      ext x
      constructor
      · intro hx
        refine ⟨Hm x, ?_, hGH x⟩
        show (Hm x).1.comap ι = s
        rw [← hrel, hGH]; exact hx
      · rintro ⟨V, hV, rfl⟩
        show (G V).1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = s
        rw [hrel]; exact hV
    rw [hEq]
    refine ⟨hf.image G, ?_, ?_⟩
    · rw [Set.ncard_image_of_injective _ hGi, hn]
      exact hdF.symm
    · change 1 ≤ EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (⟨s, hv.2, hv.1⟩ : B.HPlace ka K).1
      rw [hdF]; exact hd1

end


section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem tr (k₁ : Subfield (AlgebraicClosure K)) (L₁ : IntermediateField K (AlgebraicClosure K))
    (hk : k₁ = closureConstantSubfield ka K) (hL : L₁ = ConstantFieldCompositum₃ ka K) [i₁ : Algebra k₁ L₁]
    (h₁ : ∀ x : k₁, ((algebraMap k₁ L₁ x : L₁) : AlgebraicClosure K) = x)
    (hK : IsFunField ka K) : Concl ka K k₁ L₁ := by
  subst hk hL
  have h₂ : ∀ x : closureConstantSubfield ka K, ((@algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) _ _ (constantExtensionAlgebra ka K) x : ConstantFieldCompositum₃ ka K) :
      AlgebraicClosure K) = x := fun _ => rfl
  have : i₁ = constantExtensionAlgebra ka K :=
    Algebra.algebra_ext _ _ (fun x => Subtype.ext ((h₁ x).trans (h₂ x).symm))
  subst this
  exact kkMain ka K hK

end

theorem placeFibreCardEqDegree_holds : PadicSections.G.FixedPlaceCountSplit.PlaceFibreCardEqDegree := by
  intro p hp ka K _ _ _ _ _ hF
  refine tr ka K _ _ (GeometricTowerConstants.constantsClosure_eq p ka K hp) (GeometricTowerConstants.constantExtension_eq p ka K hp) ?_ hF
  intro x
  rfl

end PlaceFiberCount
end G
end PadicSections
