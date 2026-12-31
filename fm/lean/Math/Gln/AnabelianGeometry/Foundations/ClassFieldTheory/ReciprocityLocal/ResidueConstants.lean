import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityLocal.PlacesAboveCard
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.ValueComparison
import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.PlaceBelow

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE Polynomial

theorem card_le_of_forall_pow_eq_self {F : Type} [Field F] [Fintype F] {N : ℕ} (hN : 1 < N)
    (h : ∀ r : F, r ^ N = r) : Fintype.card F ≤ N := by
  have hsub : (Finset.univ : Finset F).val ⊆ (X ^ N - X : F[X]).roots := by
    intro r _
    rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero F hN)]
    simp [h r]
  have := card_le_degree_of_subset_roots hsub
  rwa [FiniteField.X_pow_card_sub_X_natDegree_eq F hN, Finset.card_univ] at this

variable {K : Type} [Field K]

def frobeniusTranslateValuation (ph : GK K) (w0 : ValuationSubring (Cl K)) (i : ℕ) : ValuationSubring (Cl K) :=
  w0.comap (((ph ^ i : GK K)) : Cl K →+* Cl K)

theorem frobeniusTranslateValuation_add_lt_one_iff (ph : GK K) (w0 : ValuationSubring (Cl K)) (i m : ℕ) (z : Cl K) :
    (frobeniusTranslateValuation ph w0 (i + m)).valuation z < 1 ↔ (frobeniusTranslateValuation ph w0 i).valuation ((ph ^ m) z) < 1 := by
  unfold frobeniusTranslateValuation
  rw [valuation_comap_galois_lt_one_iff, valuation_comap_galois_lt_one_iff, ← AlgEquiv.mul_apply, ← pow_add]

theorem algebraMap_constantExtensionSubfield_apply {p : ℕ} (z : constantExtensionSubfield p K) : algebraMap (constantExtensionSubfield p K) (Cl K) z = (z : Cl K) := rfl

theorem coe_inclusion_closureConstantField {p : ℕ} (c : ClosureConstantField (K := K) p) :
    ((Subfield.inclusion (constantExtensionSubfield_k p K) c : constantExtensionSubfield p K) : Cl K) = (c : Cl K) := by
  unfold Subfield.inclusion
  rw [RingHom.codRestrict_apply]
  rfl

theorem coe_algebraMap_closureConstantField₂ {p : ℕ} (c : ClosureConstantField (K := K) p) :
    ((@algebraMap (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) _ _ (SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)) c : constantExtensionSubfield p K) : Cl K) =
      (c : Cl K) := by
  unfold SubfieldInclusionAlgebra
  rw [RingHom.algebraMap_toAlgebra, coe_inclusion_closureConstantField]

theorem exists_constant_congr_of_integral {p : ℕ} (hp : p.Prime) {ka : Type} [Field ka] [Finite ka] [CharP ka p]
    [Algebra ka K] (hK : B.IsFunField ka K) (W : ValuationSubring (Cl K))
    (V : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K))
    (hVW : W.comap (algebraMap (constantExtensionSubfield p K) (Cl K)) = V.1)
    (z : constantExtensionSubfield p K) (hz : (z : Cl K) ∈ W) :
    ∃ c : Cl K, c ∈ ClosureConstantField (K := K) p ∧ W.valuation ((z : Cl K) - c) < 1 := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨hAC, hF⟩ := isFunField_constantExtension₂ hp hK
  have hzV : V.1.valuation z ≤ 1 := by
    rw [V.1.valuation_le_one_iff, ← hVW, ValuationSubring.mem_comap, algebraMap_constantExtensionSubfield_apply]; exact hz
  obtain ⟨c, hc⟩ := exists_const_valuation_sub_lt_one₂ V (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V) z hzV
  refine ⟨c, c.2, ?_⟩
  have h1 := (valuation_algebraMap_lt_one_iff_of_comap_eq₃ hVW (z - algebraMap _ _ c)).2 hc
  rwa [algebraMap_constantExtensionSubfield_apply, Subfield.coe_sub, coe_algebraMap_closureConstantField₂] at h1

end FunctionFieldLFunctionRoots
end G
end PadicSections
