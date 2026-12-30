import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.ValueAtPlace

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V
open Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isUnif_sub_const_of_not_mem_lSp_sup_span [IsAlgClosed k] (hK : IsFunField k F) (G : HDiv k F) (W : HPlace k F)
    (hGW : G W = 0) {tb : F} {c : k}
    (hc : tb - algebraMap k F c ∈ LSp (G - Finsupp.single W 1))
    (hn : tb ∉ (LSp (G - Finsupp.single W 1 - Finsupp.single W 1) ⊔ Submodule.span k {(1 : F)} :
      Submodule k F)) : IsUnif W (tb - algebraMap k F c) := by
  obtain ⟨-, hunif, hdiv, -, -, -, -⟩ := CBaseT_base k F hK
  have hmem : ∀ f, f ∈ LSp (G - Finsupp.single W 1 - Finsupp.single W 1) →
      tb - algebraMap k F c = f → False := fun f hf he => by
    apply hn
    have : tb = f + c • (1 : F) := by rw [← he, Algebra.algebraMap_eq_smul_one]; abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hf)
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)))
  have hf0 : tb - algebraMap k F c ≠ 0 := fun h => hmem 0 (Submodule.zero_mem _) h
  obtain ⟨Y, hY⟩ := hdiv _ hf0
  have h1 := (mem_riemannRochSpace_iff_add_nonneg hunif hY).1 hc
  have hW1 : Y W = 1 := by
    have := h1 W
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, hGW] at this
    by_contra hne
    apply hmem _ ((mem_riemannRochSpace_iff_add_nonneg hunif hY).2 fun V => ?_) rfl
    by_cases hV : V = W
    · subst hV
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, hGW]; omega
    · have := h1 V
      have hV' : ¬ W = V := fun h => hV h.symm
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, hV', if_false] at this ⊢
      omega
  obtain ⟨t, ht⟩ := hunif W
  exact isUnif_of_isDivOf_eq_one ht hY hW1

theorem false_of_not_mem_lSp_sub_sub_sup_span_one [IsAlgClosed k] (hK : IsFunField k F) (G : HDiv k F) (W W' : HPlace k F)
    (hWW : W ≠ W') {tb : F} {c : k}
    (hc : tb - algebraMap k F c ∈ LSp (G - Finsupp.single W 1))
    (hc' : tb - algebraMap k F c ∈ LSp (G - Finsupp.single W' 1))
    (hn : tb ∉ (LSp (G - Finsupp.single W 1 - Finsupp.single W' 1) ⊔ Submodule.span k {(1 : F)} :
      Submodule k F)) : False := by
  obtain ⟨-, hunif, hdiv, -, -, -, -⟩ := CBaseT_base k F hK
  have hin : tb - algebraMap k F c ∈ LSp (G - Finsupp.single W 1 - Finsupp.single W' 1) := by
    by_cases hf0 : tb - algebraMap k F c = 0
    · rw [hf0]; exact Submodule.zero_mem _
    obtain ⟨Y, hY⟩ := hdiv _ hf0
    have h1 := (mem_riemannRochSpace_iff_add_nonneg hunif hY).1 hc
    have h2 := (mem_riemannRochSpace_iff_add_nonneg hunif hY).1 hc'
    refine (mem_riemannRochSpace_iff_add_nonneg hunif hY).2 fun V => ?_
    have a1 := h1 V
    have a2 := h2 V
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply] at a1 a2 ⊢
    by_cases hV : W = V
    · have hV' : ¬ W' = V := fun h => hWW (hV.trans h.symm)
      simp only [hV, hV', if_true, if_false] at a1 a2 ⊢; omega
    · simp only [hV, if_false] at a1 a2 ⊢; omega
  apply hn
  have : tb = (tb - algebraMap k F c) + c • (1 : F) := by
    rw [Algebra.algebraMap_eq_smul_one]; abel
  rw [this]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hin)
    (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)))

theorem exists_effective_divisorOfZeros_of_simplePoles [IsAlgClosed k] (hK : IsFunField k F) {m : ℕ} (hm : 0 < m)
    (W' : Fin m → HPlace k F) {tb : F} (htb : tb ∈ LSp (∑ j, Finsupp.single (W' j) (1 : ℤ)))
    (hn : ∀ j, tb ∉ LSp (∑ j, Finsupp.single (W' j) (1 : ℤ) - Finsupp.single (W' j) 1)) :
    ∃ Zt : HDiv k F, IsDivOf k F tb (Zt - ∑ j, Finsupp.single (W' j) (1 : ℤ)) ∧
      (∀ V, 0 ≤ Zt V) ∧ ∀ j, Zt (W' j) = 0 := by
  obtain ⟨-, hunif, hdiv, -, -, -, -⟩ := CBaseT_base k F hK
  set G : HDiv k F := ∑ j, Finsupp.single (W' j) (1 : ℤ)
  have htb0 : tb ≠ 0 := fun h => hn ⟨0, hm⟩ (h ▸ Submodule.zero_mem _)
  obtain ⟨Y, hY⟩ := hdiv tb htb0
  have h1 := (mem_riemannRochSpace_iff_add_nonneg hunif hY).1 htb
  refine ⟨Y + G, by rwa [add_sub_cancel_right], fun V => ?_, fun j => ?_⟩
  · have := h1 V; simp only [Finsupp.coe_add, Pi.add_apply]; omega
  · have a := h1 (W' j)
    simp only [Finsupp.coe_add, Pi.add_apply]
    by_contra hne
    apply hn j
    refine (mem_riemannRochSpace_iff_add_nonneg hunif hY).2 fun V => ?_
    have b := h1 V
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with hV
    · subst hV; omega
    · omega

end G
end PadicSections
