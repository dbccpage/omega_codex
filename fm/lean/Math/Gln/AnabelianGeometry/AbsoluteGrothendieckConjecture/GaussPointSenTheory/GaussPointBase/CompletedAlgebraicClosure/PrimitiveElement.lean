import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Defs
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.Analysis.Normed.Field.Approximation

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

noncomputable section

open Polynomial IntermediateField

theorem exists_pos_le_norm_sub_of_notMem_finset {C : Type} [NormedField C] (T : Finset C) (β : C) (hβ : β ∉ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ T, δ ≤ ‖β - x‖ := by
  have ho : IsOpen ((T : Set C)ᶜ) := isOpen_compl_iff.mpr T.finite_toSet.isClosed
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho β hβ
  refine ⟨δ, hδ, fun x hx => ?_⟩
  by_contra h
  replace h := not_le.mp h
  have : x ∈ Metric.ball β δ := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact h
  exact hb this hx

theorem exists_primitive_element_algebraic_over_dense {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [CharZero C] (M F' : Subfield C)
    (h1 : ∃ a ∈ M, 1 < ‖a‖) (hF : (F' : Set C) = closure (M : Set C))
    (L : IntermediateField F' C) (hfd : FiniteDimensional F' L) :
    ∃ β' : C, ∃ q : Polynomial C, q ≠ 0 ∧ (∀ i, q.coeff i ∈ M) ∧ q.eval β' = 0 ∧
      L = IntermediateField.adjoin F' {β'} := by
  classical
  have hMF : ∀ x ∈ M, x ∈ F' := fun x hx => by
    have : x ∈ (F' : Set C) := hF ▸ subset_closure hx
    exact this
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F' L
  set β : C := (α : C) with hβdef
  have hLβ : L = F'⟮β⟯ := by
    have : lift (⊤ : IntermediateField F' L) = L := lift_top (K := L)
    rw [← hα, lift_adjoin_simple] at this
    exact this.symm
  have hβint : IsIntegral F' β :=
    IntermediateField.isIntegral_iff.mp (Algebra.IsIntegral.isIntegral α)
  set f := minpoly F' β with hfdef
  have hfm : f.Monic := minpoly.monic hβint
  set fC : C[X] := f.map (algebraMap F' C) with hfCdef
  have hfCm : fC.Monic := hfm.map _
  have hfCdeg : fC.natDegree = f.natDegree := natDegree_map _
  have hn0 : fC.natDegree ≠ 0 := by
    rw [hfCdeg]; exact (minpoly.natDegree_pos hβint).ne'
  have hfCβ : fC.eval β = 0 := by
    rw [hfCdef, eval_map_algebraMap]; exact minpoly.aeval F' β
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm_sub_of_notMem_finset ((fC.roots.toFinset).erase β) β (by simp)
  set n := fC.natDegree with hndef
  set ε : ℝ := (δ / (max ‖β‖ 1)) ^ n / (n + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hc : ∀ i, ∃ c ∈ M, ‖fC.coeff i - c‖ < ε := by
    intro i
    have hmem : fC.coeff i ∈ closure (M : Set C) := by
      rw [← hF, hfCdef, coeff_map]; exact (f.coeff i).2
    obtain ⟨c, hcM, hcd⟩ := Metric.mem_closure_iff.mp hmem ε hε
    exact ⟨c, hcM, by rwa [← dist_eq_norm]⟩
  choose c hcM hcε using hc
  set q : C[X] := X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (c i) * X ^ i with hqdef
  have hq : ∀ k, q.coeff k = if k < n then c k else if k = n then 1 else 0 := by
    intro k
    simp only [hqdef, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases h1 : k < n
    · simp [h1, h1.ne]
    · by_cases h2 : k = n <;> simp [h1, h2]
  have hqdeg : q.natDegree = n := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have hk' : n < k := by exact_mod_cast hk
      rw [hq]; simp [not_lt.mpr hk'.le, hk'.ne']
    · apply le_natDegree_of_ne_zero
      rw [hq]; simp
  have hqm : q.Monic := by
    rw [Monic, leadingCoeff, hqdeg, hq]; simp
  have hqM : ∀ i, q.coeff i ∈ M := by
    intro i
    rw [hq]
    split_ifs
    · exact hcM i
    · exact M.one_mem
    · exact M.zero_mem
  have hcoeff : ∀ i, ‖q.coeff i - fC.coeff i‖ < ε := by
    intro i
    rw [hq]
    split_ifs with h1 h2
    · rw [norm_sub_rev]; exact hcε i
    · subst h2
      have h3 : fC.coeff n = 1 := hfCm.coeff_natDegree
      rw [h3]; simpa using hε
    · have : n < i := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      rw [coeff_eq_zero_of_natDegree_lt this]; simpa using hε
  obtain ⟨b, hb, hab⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (K := C) hε hfCβ hfCm hqm
    hqdeg hcoeff (IsAlgClosed.splits q)
  have hab : ‖β - b‖ < δ := by
    rw [hεdef, ← hndef] at hab
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos hδ (by positivity)).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖β‖ 1) > 0).ne'] using hab
    · simp [hn0]
    · positivity
  have hq0 : q ≠ 0 := hqm.ne_zero
  have hbq : q.eval b = 0 := (mem_roots hq0).mp hb
  have hlift : q ∈ lifts (algebraMap F' C) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    exact ⟨⟨q.coeff k, hMF _ (hqM k)⟩, rfl⟩
  obtain ⟨q0, hyp471⟩ := (mem_lifts q).mp hlift
  have hq0ne : q0 ≠ 0 := by
    rintro rfl; simp at hyp471; exact hq0 hyp471.symm
  have hq0b : aeval b q0 = 0 := by
    rw [← eval_map_algebraMap, hyp471]; exact hbq
  have hq0deg : q0.natDegree = n := by
    rw [← hqdeg, ← hyp471, natDegree_map]
  have hbalg : IsAlgebraic F' b := ⟨q0, hq0ne, hq0b⟩
  have hbint : IsIntegral F' b := hbalg.isIntegral
  letI : NontriviallyNormedField F' :=
    { (inferInstance : NormedField F') with
      non_trivial := by
        obtain ⟨a, haM, ha⟩ := h1
        exact ⟨⟨a, hMF a haM⟩, ha⟩ }
  haveI : CompleteSpace F' := by
    have hcl : IsClosed (F' : Set C) := hF ▸ isClosed_closure
    exact hcl.completeSpace_coe
  haveI : IsUltrametricDist F' :=
    ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : C) y z⟩
  set E := algebraicClosure F' C with hEdef
  letI : NormedAlgebra F' E :=
    { (inferInstance : Algebra F' E) with
      norm_smul_le := fun r x => by
        show ‖((r • x : E) : C)‖ ≤ ‖(r : C)‖ * ‖(x : C)‖
        rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul]
        rfl }
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed F'
  have hβE : β ∈ E := (mem_algebraicClosure_iff).mpr hβint.isAlgebraic
  have hbE : b ∈ E := (mem_algebraicClosure_iff).mpr hbint.isAlgebraic
  set x : E := ⟨β, hβE⟩
  set y : E := ⟨b, hbE⟩
  have hxmin : minpoly F' x = f := by
    rw [hfdef]
    exact (minpoly.algHom_eq E.val Subtype.val_injective x).symm
  have hxint : IsIntegral F' x := by
    have := (IntermediateField.isIntegral_iff (S := E) (x := x)).mpr hβint
    exact this
  have hsep : (minpoly F' x).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hxint)
  have hsplit : ((minpoly F' x).map (algebraMap F' E)).Splits := IsAlgClosed.splits _
  have hyint : IsIntegral F' y := (IntermediateField.isIntegral_iff (S := E) (x := y)).mpr hbint
  have hdist : ∀ x' : E, IsConjRoot F' x x' → x ≠ x' → ‖x - y‖ < ‖x - x'‖ := by
    intro x' hc hne
    have hr : aeval (x' : C) f = 0 := by
      have h0 := minpoly.aeval F' x'
      unfold IsConjRoot at hc
      rw [← hc, hxmin] at h0
      have := congrArg E.val h0
      simpa [aeval_algHom_apply] using this
    have hmem : (x' : C) ∈ (fC.roots.toFinset).erase β := by
      rw [Finset.mem_erase, Multiset.mem_toFinset, mem_roots hfCm.ne_zero, IsRoot.def, hfCdef,
        eval_map_algebraMap]
      refine ⟨fun h => hne ?_, hr⟩
      exact Subtype.ext h.symm
    have := hδle _ hmem
    show ‖(β - b : C)‖ < ‖(β - (x' : C) : C)‖
    linarith
  have hk : x ∈ F'⟮y⟯ := IsKrasner.krasner hsep hsplit hyint hdist
  have hβb : β ∈ F'⟮b⟯ := by
    have : β ∈ (F'⟮y⟯).map E.val := ⟨x, hk, rfl⟩
    rw [adjoin_map, Set.image_singleton] at this
    exact this
  have hle : F'⟮β⟯ ≤ F'⟮b⟯ := adjoin_simple_le_iff.mpr hβb
  haveI : FiniteDimensional F' F'⟮b⟯ := adjoin.finiteDimensional hbint
  have hfin : Module.finrank F' F'⟮b⟯ ≤ Module.finrank F' F'⟮β⟯ := by
    rw [adjoin.finrank hbint, adjoin.finrank hβint, ← hfdef, ← hfCdeg, ← hq0deg]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F' b hq0ne hq0b)
  refine ⟨b, q, hq0, hqM, hbq, ?_⟩
  rw [hLβ]
  exact eq_of_le_of_finrank_le hle hfin

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
