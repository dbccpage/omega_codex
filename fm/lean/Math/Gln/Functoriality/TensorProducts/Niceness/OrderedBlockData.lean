import Gln.Functoriality.TensorProducts.Statements.IntermediateStatements
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open ArchimedeanWhittakerTheory.R (IsDiscreteSeriesBlockData bp cn st)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC)
open CyclicBaseChange.C.BlockParameterFamily (cB re_cB_eq_snd cB_eq_of_block_eq blockRealParameter_eq_map)
open UnitaryWhittaker.BlockParameterCone (eB kB exists_succ_kB_eq_zero eB_add_kB_parity st_blk)
theorem TensorNiceness.sorted {α : Type} {m : ℕ} (φ : Multiset α) (x : α → ℝ) (h : φ.card = m) :
    ∃ a : Fin m → α, φ = Finset.univ.val.map a ∧ Antitone fun i => x (a i) := by
  obtain ⟨l, hl, hp⟩ : ∃ l : List α, (l : Multiset α) = φ ∧ l.Pairwise fun a b => x b ≤ x a := by
    refine ⟨φ.toList.mergeSort fun a b => decide (x b ≤ x a), ?_, ?_⟩
    · rw [Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _), Multiset.coe_toList]
    · have := List.pairwise_mergeSort (le := fun a b => decide (x b ≤ x a))
        (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h2.trans h1)
        (fun a b => by simpa using le_total _ _) φ.toList
      simpa using this
  subst hl
  obtain rfl : l.length = m := h
  refine ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get], fun i j hij => ?_⟩
  rcases hij.eq_or_lt with rfl | q
  · exact le_rfl
  · exact List.pairwise_iff_get.1 hp i j q
theorem blkEx : BlkEx := by
  intro K _ _ m re co b hr hc
  choose β a e c o using fun w => AutomorphicComparison.exists_blocks (n := m) (re w) (fun a => a.1.dim) Prod.snd
    (fun a _ => WeilDeligneTheory.laws_real.dim_pos a.1) (hr w).1
  choose z hz oz using fun w => TensorNiceness.sorted (co w) (fun a => a.2.re) (hc w).1
  have e' : ∀ w, re w = Finset.univ.val.map (a w) := fun w => (e w).trans (AutomorphicComparison.sum_sing _)
  have cn1 : ∀ w i, ((cn (fun w => kB (β w) (a w)) ((fun w i => cB (β w) (a w) i, fun w i => (z w i).2) : ArchimedeanWhittakerTheory.Par K m)).1 w i).re =
      (a w ((β w).blk i)).2 := fun w i => by
    show (cB (β w) (a w) (st (kB (β w) (a w)) i)).re = _
    rw [cB_eq_of_block_eq (st_blk (c w) i), re_cB_eq_snd]
  refine ⟨fun w => eB (β w) (a w) 0, fun w i => (z w i).1, fun w => kB (β w) (a w),
    (fun w i => cB (β w) (a w) i, fun w i => (z w i).2), fun w i h => exists_succ_kB_eq_zero (c w) h, fun v i j h hj => eB_add_kB_parity (c v) h hj,
    ⟨fun w i j hij => ?_, oz⟩, fun i => ⟨fun w => ?_, fun w => (hc w).2 _ ?_⟩, fun w => (e' w).trans (blockRealParameter_eq_map (c w)).symm, hz⟩
  · simp only [cn1]
    exact o w ((β w).mono hij)
  · rw [cn1]
    exact (hr w).2 _ (by rw [e']; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _))
  · rw [hz]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
end FontaineMazurTheory
