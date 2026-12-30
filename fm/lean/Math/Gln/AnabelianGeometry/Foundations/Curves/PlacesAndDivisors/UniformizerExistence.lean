import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.UniformizerLemmas

namespace PadicSections
namespace G
namespace ExtensionUniformizerExists

open PadicSections.B

theorem ex {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F]
    (hfg : (⊤ : IntermediateField k F).FG) {x0 : F} (hx0' : Transcendental k x0)
    (halg0 : Algebra.IsAlgebraic (IntermediateField.adjoin k ({x0} : Set F)) F)
    (V : HPlace k F) : ∃ t : F, IsUnif V t := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun y _ => h y)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have ha1 : 1 < V.1.valuation a := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact ha
  set x := a⁻¹ with hxdef
  have hx0 : x ≠ 0 := inv_ne_zero ha0
  have hx1 : V.1.valuation x < 1 := by
    rw [hxdef, map_inv₀]; exact inv_lt_one_of_one_lt₀ ha1
  have hv0 : 0 < V.1.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx0
  have htr : Transcendental k x := FunctionFieldTranscendence.transc V hx0 hx1
  set K := IntermediateField.adjoin k ({x} : Set F)
  have : FiniteDimensional K F := FunctionFieldTranscendence.fd hfg hx0' halg0 htr
  set S : Set V.1.ValueGroup :=
    {γ | ∃ b : F, V.1.valuation b = γ ∧ V.1.valuation x ≤ γ ∧ γ < 1} with hSdef
  have hSfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hTS, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank K F + 1)
    have hmem : ∀ γ : T, γ.1 ∈ S := fun γ => hTS γ.2
    let r : T → F := fun γ => (hmem γ).choose
    have hr : ∀ γ : T, V.1.valuation (r γ) = γ.1 ∧ V.1.valuation x ≤ γ.1 ∧ γ.1 < 1 :=
      fun γ => (hmem γ).choose_spec
    have hli : LinearIndependent K r := by
      rw [linearIndependent_iff']
      intro s g hsum i0 hi0
      by_contra hg0
      set s' := s.filter (fun i => g i ≠ 0)
      have hsum' : ∑ i ∈ s', g i • r i = 0 := by
        rw [Finset.sum_filter_of_ne (fun i _ h => by intro hgi; exact h (by rw [hgi, zero_smul]))]
        exact hsum
      have hne : s'.Nonempty := ⟨i0, Finset.mem_filter.2 ⟨hi0, hg0⟩⟩
      obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image s' (fun i => V.1.valuation (g i • r i)) hne
      have hval : ∀ i ∈ s', ∃ n : ℤ, V.1.valuation (g i • r i) = V.1.valuation x ^ n * i.1 := by
        intro i hi
        have hgi : (g i : F) ≠ 0 := by
          intro h; exact (Finset.mem_filter.1 hi).2 (by exact_mod_cast h)
        obtain ⟨n, hn⟩ := PadicSections.Y.Val_adj V hx0 hx1 (g i).2 hgi
        refine ⟨n, ?_⟩
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply, map_mul, hn, (hr i).1]
      have hlt : ∀ i ∈ s' \ {j}, V.1.valuation (g i • r i) < V.1.valuation (g j • r j) := by
        intro i hi
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
        refine lt_of_le_of_ne (hjmax i hi.1) ?_
        intro heq
        obtain ⟨n, hn⟩ := hval i hi.1
        obtain ⟨m, hm⟩ := hval j hj
        rw [hn, hm] at heq
        have := PadicSections.Y.Unif_sep hv0 hx1 (hr i).2.1 (hr j).2.2 (hr j).2.1 (hr i).2.2 heq
        exact hi.2 (Subtype.ext this)
      have hv := Valuation.map_sum_eq_of_lt V.1.valuation hj hlt
      rw [hsum', map_zero] at hv
      obtain ⟨m, hm⟩ := hval j hj
      rw [hm] at hv
      have hj1 : (0 : V.1.ValueGroup) < j.1 := hv0.trans_le (hr j).2.1
      exact (mul_ne_zero (zpow_ne_zero _ hv0.ne') hj1.ne') hv.symm
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hTc] at hcard
    omega
  have hSne : S.Nonempty := ⟨V.1.valuation x, x, rfl, le_rfl, hx1⟩
  obtain ⟨γ, hγS, hγmax⟩ := Set.exists_max_image S id hSfin hSne
  obtain ⟨t, ht, hxt, ht1⟩ := hγS
  refine ⟨t, ht ▸ ht1, fun b hb => ?_⟩
  rw [ht]
  by_cases hxb : V.1.valuation x ≤ V.1.valuation b
  · exact hγmax _ ⟨b, rfl, hxb, hb⟩
  · exact (lt_of_not_ge hxb).le.trans hxt

theorem ext {k K L : Type} [Field k] [Finite k] [Field K] [Field L] [Algebra k K] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] (hK : IsFunField k K)
    (V : HPlace k L) : ∃ t : L, IsUnif V t := by
  have hgen : Algebra.adjoin k (Set.range (AlgHom.id k L)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    exact Algebra.subset_adjoin ⟨z, rfl⟩
  obtain ⟨t, ht, htA⟩ := hK.2.1
  exact ex (ConstantExtensionClosed.fg hK (AlgHom.id k L) hgen) (ConstantExtensionClosed.transc ht (AlgHom.id k L))
    (ConstantExtensionFunctionField.alg htA (AlgHom.id k L) hgen) V

end ExtensionUniformizerExists
end G
end PadicSections
