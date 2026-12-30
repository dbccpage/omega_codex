import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerGerms.LayerExtension
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.FiniteExtensionFunctionField

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l jj : ℕ)
  (S : Set (HPlace K F))

def K5Facts : Prop :=
  layerDegree₂ K F E l jj S 0 = 0 ∧ layerDegree₂ K F E l jj S 1 = 0 ∧
  ∀ a b : twT K F E l S, a ∈ FrattiniLayerField K F E l jj S → b ∈ FrattiniLayerField K F E l jj S →
    layerDegree₂ K F E l jj S (a + b) ≤ layerDegree₂ K F E l jj S a + layerDegree₂ K F E l jj S b ∧
    layerDegree₂ K F E l jj S (a * b) ≤ layerDegree₂ K F E l jj S a + layerDegree₂ K F E l jj S b ∧
    layerDegree₂ K F E l jj S (-a) ≤ layerDegree₂ K F E l jj S a ∧
    layerDegree₂ K F E l jj S a⁻¹ = layerDegree₂ K F E l jj S a

theorem layerDegree_properties (hK : IsAlgClosed K) (hF : IsFunField K F)
    (hfin : FiniteDimensional F (FrattiniLayerField K F E l jj S)) (gM : ℤ)
    (hg : letI : Algebra K (FrattiniLayerField K F E l jj S) :=
        ((algebraMap F (FrattiniLayerField K F E l jj S)).comp (algebraMap K F)).toAlgebra
      IsGenus K (FrattiniLayerField K F E l jj S) gM) : K5Facts K F E l jj S := by
  letI : Algebra K (FrattiniLayerField K F E l jj S) :=
    ((algebraMap F (FrattiniLayerField K F E l jj S)).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F (FrattiniLayerField K F E l jj S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hFM : IsFunField K (FrattiniLayerField K F E l jj S) := isFunField_of_finiteDimensional₃ hF
  obtain ⟨h0, hadd, hmul, hinv⟩ := (fdegFacts_of_deg_poleDivisor (K := K) (F := FrattiniLayerField K F E l jj S) (g := gM)
    (hU2 := fdeg_eq_deg_poleDivisor K (FrattiniLayerField K F E l jj S) gM)) hK hFM hg
  have hm : ∀ (a : twT K F E l S) (ha : a ∈ FrattiniLayerField K F E l jj S),
      layerDegree₂ K F E l jj S a = functionDegree₂ K (FrattiniLayerField K F E l jj S) ⟨a, ha⟩ := by
    intro a ha; unfold layerDegree₂; rw [dif_pos ha]
  refine ⟨?_, ?_, ?_⟩
  · rw [hm 0 (zero_mem _)]
    have := h0 0
    rw [map_zero] at this
    exact this
  · rw [hm 1 (one_mem _)]
    have := h0 1
    rw [map_one] at this
    exact this
  intro a b ha hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm _ (add_mem ha hb), hm a ha, hm b hb]
    exact hadd ⟨a, ha⟩ ⟨b, hb⟩
  · rw [hm _ (mul_mem ha hb), hm a ha, hm b hb]
    exact hmul ⟨a, ha⟩ ⟨b, hb⟩
  · rw [hm _ (neg_mem ha), hm a ha]
    have e : (⟨-a, neg_mem ha⟩ : FrattiniLayerField K F E l jj S) = algebraMap K (FrattiniLayerField K F E l jj S) (-1) * ⟨a, ha⟩ := by
      rw [map_neg, map_one, neg_one_mul]; rfl
    rw [e]
    have := hmul (algebraMap K (FrattiniLayerField K F E l jj S) (-1)) ⟨a, ha⟩
    rw [h0] at this
    simpa using this
  · rw [hm _ (inv_mem ha), hm a ha]
    exact hinv ⟨a, ha⟩

end UltralimitFunctionField
end G
end PadicSections
