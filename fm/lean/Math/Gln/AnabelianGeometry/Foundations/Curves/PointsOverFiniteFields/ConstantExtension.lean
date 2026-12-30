import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.KummerWords

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionInclusion

open B HR

variable {K : Type} [Field K]

theorem modelFunctionField_mono (y th : HE.Cl K) (kQ k0 : Subfield (HE.Cl K)) (h : kQ ≤ k0) (x : HE.Cl K)
    (hx : x ∈ ModelFunctionField (K := K) kQ y th) : x ∈ ModelFunctionField (K := K) k0 y th := by
  have hy : y ∈ ModelFunctionField (K := K) k0 y th :=
    (ModelFunctionField (K := K) k0 y th).algebraMap_mem
      ⟨y, IntermediateField.mem_adjoin_simple_self k0 y⟩
  have hth : th ∈ ModelFunctionField (K := K) k0 y th :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton th)
  have hc : ∀ c : HE.Cl K, c ∈ k0 → c ∈ ModelFunctionField (K := K) k0 y th := fun c hc =>
    (ModelFunctionField (K := K) k0 y th).algebraMap_mem
      ⟨c, IntermediateField.algebraMap_mem (InverseFrobeniusLinearOrders.RationalBaseField₂ k0 y) (⟨c, hc⟩ : k0)⟩
  have hsub : ∀ z ∈ (ModelFunctionField (K := K) kQ y th).toSubfield, z ∈ (ModelFunctionField (K := K) k0 y th).toSubfield := by
    show ∀ z ∈ Subfield.closure (Set.range (algebraMap (InverseFrobeniusLinearOrders.RationalBaseField₂ kQ y) (HE.Cl K)) ∪ {th}),
      z ∈ (ModelFunctionField (K := K) k0 y th).toSubfield
    intro z hz
    refine (Subfield.closure_le.2 ?_) hz
    rintro w (⟨a, rfl⟩ | hw)
    · have ha : (a : HE.Cl K) ∈ (InverseFrobeniusLinearOrders.RationalBaseField₂ kQ y).toSubfield := a.2
      change (a : HE.Cl K) ∈ Subfield.closure (Set.range (algebraMap kQ (HE.Cl K)) ∪ {y}) at ha
      refine (Subfield.closure_le.2 ?_) ha
      rintro b (⟨c, rfl⟩ | hb)
      · exact hc _ (h c.2)
      · rw [Set.mem_singleton_iff.1 hb]; exact hy
    · rw [Set.mem_singleton_iff.1 hw]; exact hth
  exact hsub x hx

def incl (y th : HE.Cl K) (kQ k0 : Subfield (HE.Cl K)) (h : kQ ≤ k0) :
    ModelFunctionField (K := K) kQ y th →+* ModelFunctionField (K := K) k0 y th where
  toFun x := ⟨x.1, modelFunctionField_mono y th kQ k0 h x.1 x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

def PointsOverPlaceCount : Prop :=
  ∀ (y th : HE.Cl K) (kQ k0 : Subfield (HE.Cl K)) [Finite kQ] [Finite k0] (h : kQ ≤ k0),
    B.IsFunField kQ (ModelFunctionField (K := K) kQ y th) → B.IsFunField k0 (ModelFunctionField (K := K) k0 y th) →
  ∀ j : ℕ, Nat.card k0 = Nat.card kQ ^ j → ∀ i : ℕ, 1 ≤ i →
    (∀ x ∈ KummerReductionSourceData.Pts (K := ModelFunctionField (K := K) k0 y th) k0 ∅ (Nat.card k0 ^ i),
      x.1.comap (incl y th kQ k0 h) ≠ ⊤) ∧
    ∀ v : B.HPlace kQ (ModelFunctionField (K := K) kQ y th),
      {x | x ∈ KummerReductionSourceData.Pts (K := ModelFunctionField (K := K) k0 y th) k0 ∅ (Nat.card k0 ^ i) ∧
        x.1.comap (incl y th kQ k0 h) = v.1}.ncard = if v.deg ∣ j * i then v.deg else 0

end ConstantExtensionInclusion
end G
end PadicSections
