import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.IntermediateField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.BaseCase
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.RiemannRochGenus
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

def layerBounds (l gN n0 : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, gN, n0)
  | j + 1 =>
    ((l ^ (l ^ (2 * (layerBounds l gN n0 j).2.1 + (layerBounds l gN n0 j).2.2))) * (layerBounds l gN n0 j).1,
     (l ^ (l ^ (2 * (layerBounds l gN n0 j).2.1 + (layerBounds l gN n0 j).2.2))) *
       ((layerBounds l gN n0 j).2.1 + l ^ (2 * (layerBounds l gN n0 j).2.1 + (layerBounds l gN n0 j).2.2) *
         (layerBounds l gN n0 j).2.2),
     (l ^ (l ^ (2 * (layerBounds l gN n0 j).2.1 + (layerBounds l gN n0 j).2.2))) * (layerBounds l gN n0 j).2.2)

def layerSatisfiesBounds (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ)
    (S : Set (HPlace K F)) (j : ℕ) (b : ℕ × ℕ × ℕ) : Prop :=
  ∃ _ : FiniteDimensional F (FrattiniLayerField K F E l j S), Module.finrank F (FrattiniLayerField K F E l j S) ≤ b.1 ∧
    (∃ gM : ℕ, gM ≤ b.2.1 ∧
      (letI := intermediateConstantsAlgebra (K := K) (FrattiniLayerField K F E l j S); IsGenus K (FrattiniLayerField K F E l j S) gM)) ∧
    (intermediatePlacesOver S (FrattiniLayerField K F E l j S)).Finite ∧ (intermediatePlacesOver S (FrattiniLayerField K F E l j S)).ncard ≤ b.2.2

theorem genus_nonneg_of_isAlgClosed₂ {K F : Type} [Field K] [Field F] [Algebra K F] (hK : IsAlgClosed K)
    (hF : IsFunField K F) {g : ℤ} (hg : IsGenus K F g) : 0 ≤ g := by
  haveI := hK
  obtain ⟨-, -, -, hL0, -⟩ := PadicSections.V.CBaseT_base K F hF
  have h := (hg.1 0).2
  rw [hL0] at h
  have : HDiv.deg (0 : HDiv K F) = 0 := by simp [HDiv.deg]
  rw [this] at h
  push_cast at h
  omega

theorem layerSatisfiesBounds_zero {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
    {S : Set (HPlace K F)} (hK : IsAlgClosed K) (hF : IsFunField K F) {g : ℤ} (hg : IsGenus K F g)
    (hS : S.Finite) {n0 : ℕ} (hn0 : S.ncard ≤ n0) :
    layerSatisfiesBounds K F E l S 0 (1, g.toNat, n0) := by
  unfold layerSatisfiesBounds
  rw [frattiniLayerField_zero K F E l S]
  set T := twT K F E l S
  letI kB := intermediateConstantsAlgebra (K := K) (⊥ : IntermediateField F T)
  refine ⟨inferInstance, by rw [IntermediateField.finrank_bot], ⟨g.toNat, le_rfl, ?_⟩, ?_⟩
  · have e : F ≃ₐ[K] (⊥ : IntermediateField F T) :=
      AlgEquiv.ofRingEquiv (f := (IntermediateField.botEquiv F T).symm.toRingEquiv)
        (fun c => IntermediateField.botEquiv_symm _)
    rw [Int.toNat_of_nonneg (genus_nonneg_of_isAlgClosed₂ hK hF hg)]
    exact isGenus_of_algEquiv e hg
  · have hsurj : Function.Surjective (algebraMap F (⊥ : IntermediateField F T)) := by
      intro x
      obtain ⟨z, hz⟩ := IntermediateField.mem_bot.1 x.2
      exact ⟨z, Subtype.ext hz⟩
    have hinj : Set.InjOn (fun W : HPlace K (⊥ : IntermediateField F T) =>
        W.1.comap (algebraMap F (⊥ : IntermediateField F T))) (intermediatePlacesOver S ⊥) := by
      intro W1 _ W2 _ h
      apply Subtype.ext
      ext x
      obtain ⟨z, rfl⟩ := hsurj x
      have := congrArg (fun V : ValuationSubring F => z ∈ V) h
      simpa using this
    have hmaps : Set.MapsTo (fun W : HPlace K (⊥ : IntermediateField F T) =>
        W.1.comap (algebraMap F (⊥ : IntermediateField F T))) (intermediatePlacesOver S ⊥)
          ((fun V : HPlace K F => V.1) '' S) := by
      rintro W ⟨V, hV, hW⟩
      exact ⟨V, hV, hW.symm⟩
    have hfinI : ((fun V : HPlace K F => V.1) '' S).Finite := hS.image _
    have hfin : (intermediatePlacesOver S (⊥ : IntermediateField F T)).Finite :=
      Set.Finite.of_finite_image (hfinI.subset (Set.mapsTo_iff_image_subset.1 hmaps)) hinj
    refine ⟨hfin, ?_⟩
    calc (intermediatePlacesOver S (⊥ : IntermediateField F T)).ncard
        ≤ ((fun V : HPlace K F => V.1) '' S).ncard := Set.ncard_le_ncard_of_injOn _ hmaps hinj hfinI
      _ ≤ S.ncard := Set.ncard_image_le hS
      _ ≤ n0 := hn0

end UltralimitFunctionField
end G
end PadicSections
