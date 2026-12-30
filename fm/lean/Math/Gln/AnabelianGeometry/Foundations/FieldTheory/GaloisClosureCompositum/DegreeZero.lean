import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem mem_constantExtension_zero {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (p : ℕ)
    (x : Cl K') : x ∈ constantExtensionInClosure K2 p 0 := by
  apply le_sup_right (a := K2)
  apply IntermediateField.subset_adjoin
  show x ^ (p ^ 0) = x
  simp

theorem not_isFunField_constantExtension_zero {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (p : ℕ)
    (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p 0)] (hk3 : Finite k3) :
    ¬ B.IsFunField k3 (constantExtensionInClosure K2 p 0) := by
  intro hF
  have : Fintype k3 := Fintype.ofFinite k3
  set q := Fintype.card k3
  have hq : 1 < q := Fintype.one_lt_card
  set f : k3[X] := X ^ q - X + C 1 with hf
  have hfd : f.natDegree = q := by
    rw [hf, natDegree_add_C, FiniteField.X_pow_card_sub_X_natDegree_eq k3 hq]
  have hf0 : f ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hfd; omega
  set φ : k3 →+* Cl K' := (constantExtensionInClosure K2 p 0).val.toRingHom.comp (algebraMap k3 _)
  have hfdm : (f.map φ).degree ≠ 0 := by
    rw [degree_eq_natDegree (Polynomial.map_ne_zero hf0), natDegree_map]
    exact_mod_cast (by omega : f.natDegree ≠ 0)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (f.map φ) hfdm
  set a : constantExtensionInClosure K2 p 0 := ⟨b, mem_constantExtension_zero K2 p b⟩
  have ha : aeval a f = 0 := by
    apply (constantExtensionInClosure K2 p 0).val.toRingHom.injective
    rw [map_zero]
    have : (constantExtensionInClosure K2 p 0).val.toRingHom (aeval a f) = eval b (f.map φ) := by
      rw [eval_map, aeval_def, hom_eval₂]
      rfl
    rw [this]; exact hb
  obtain ⟨c, hc⟩ := hF.2.2 a ⟨f, hf0, ha⟩
  have h1 : eval c f = 1 := by
    rw [hf, eval_add, eval_sub, eval_pow, eval_X, eval_C, FiniteField.pow_card, sub_self, zero_add]
  have : eval (φ c) (f.map φ) = 0 := by
    have : φ c = b := by
      show ((algebraMap k3 _ c : constantExtensionInClosure K2 p 0) : Cl K') = b
      rw [hc]
    rw [this]; exact hb
  rw [eval_map, eval₂_at_apply, h1, map_one] at this
  exact one_ne_zero this

end KummerReductionSourceData
end G
end PadicSections
