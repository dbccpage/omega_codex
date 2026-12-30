import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Part02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem localEquationThirdProperty_of_hypothesis (hRs : ResidueStatement) : LocalEquationThirdProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L D δ x h X hD hδ hx hK hh hX f hf hf0 hfX γ hγ
  have : IsAlgClosed Ω := hU.2.2.1
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  have T := localTermDependsOnOrder_holds p K k Ω hp hU C hC Δ L D δ x h hD hδ hx hK hh
  have M := localTermAdditive_holds p K k Ω hp hU C hC Δ L D δ x h hD hδ hx hK hh
  have h1 : ∀ V, LocalPlaceTerm Δ δ x h V 1 = 0 := by
    intro V
    have := M V 1 1 (Subfield.one_mem _) (Subfield.one_mem _) one_ne_zero one_ne_zero
    rw [mul_one] at this
    linear_combination (-1 : Ω) * this
  have hoff : ∀ V, X V = 0 → LocalPlaceTerm Δ δ x h V f = 0 := by
    intro V hV
    rw [T V f 1 hf (Subfield.one_mem _) hf0 one_ne_zero ?_, h1]
    obtain ⟨t, ht⟩ := hun V
    rw [hfX V t ht, hV, zpow_zero, map_one]
  have hsame : ∀ V, LocalPlaceTerm Δ δ x h V (γ V) = LocalPlaceTerm Δ δ x h V f := by
    intro V
    have hne : γ V ≠ 0 := by
      intro h0
      obtain ⟨t, ht⟩ := hun V
      have := (hγ V).2 t ht
      rw [h0, map_zero] at this
      exact zpow_ne_zero _ (B.Voc_unif_ne_zero V ht) this.symm
    refine T V (γ V) f (hγ V).1 hf hne hf0 ?_
    obtain ⟨t, ht⟩ := hun V
    rw [(hγ V).2 t ht, hfX V t ht]
  set r := Δ.rs C.inf (x * h * Δ.dl f)
  set g : C.CurvePlace₂ → Ω := fun V => Δ.rs V (δ f / f * h)
  have htm : ∀ V, LocalPlaceTerm Δ δ x h V f = g V - if V = C.inf then r else 0 := by
    intro V
    unfold LocalPlaceTerm
    by_cases hV : V = C.inf
    · subst hV
      rw [if_pos rfl, Finsupp.single_eq_same, ← residue_sub₂ hp hU hC Δ]
      congr 1
      unfold CoordinateDerivation₂.dl
      field_simp
    · rw [if_neg hV, Finsupp.single_apply, if_neg (Ne.symm hV), zero_mul, sub_zero, sub_zero]
  let S := insert C.inf X.support
  have hg : ∑ V ∈ S, g V = 0 := by
    rw [← (hRs p K k Ω hp hU C hC Δ).1 (δ f / f * h)]
    refine (finsum_eq_sum_of_support_subset g ?_).symm
    intro V hV
    by_contra hVS
    apply hV
    have hVi : V ≠ C.inf := fun e => hVS (by rw [e]; exact Finset.mem_insert_self _ _)
    have hXV : X V = 0 := by
      by_contra h'
      exact hVS (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.2 h'))
    have := htm V
    rw [hoff V hXV, if_neg hVi, sub_zero] at this
    exact this.symm
  have e1 : Δ.av δ x X γ h = ∑ V ∈ S, LocalPlaceTerm Δ δ x h V f := by
    change ∑ V ∈ X.support, LocalPlaceTerm Δ δ x h V (γ V) = _
    rw [Finset.sum_congr rfl (fun V _ => hsame V)]
    refine Finset.sum_subset (Finset.subset_insert _ _) (fun V _ hV => hoff V ?_)
    simpa [Finsupp.mem_support_iff] using hV
  rw [e1, Finset.sum_congr rfl (fun V _ => htm V), Finset.sum_sub_distrib, hg,
    Finset.sum_ite_eq' S C.inf, if_pos (Finset.mem_insert_self _ _), zero_sub]

end PadicSections.G.Mv
