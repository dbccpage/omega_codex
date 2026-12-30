import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.UnipotentModulus
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {𝔣 : Fam n v} {l l' : 𝔣.Ch}
theorem refinement_inversion_iff (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') (a b) :
    wtL (rf (𝔣.up l)) b < wtL (rf (𝔣.up l)) a ∧ wtL (rf (𝔣.up l')) a < wtL (rf (𝔣.up l')) b ↔
      wtL (𝔣.up l) b < wtL (𝔣.up l) a ∧ wtL (𝔣.up l') a < wtL (𝔣.up l') b := by
  have h1 := doubledWeight_eq_of_regular_eq hl l' (a := a) (b := b); have h2 := doubledWeight_eq_of_regular_eq hl' l (a := a) (b := b)
  rw [wtL_rf_lt_iff_lex, wtL_rf_lt_iff_lex]; omega
theorem mem_radical_inf_opposite_radical_iff {p p' : Fin n → ℤ} {g : Sp n (Fv F v)} : g ∈ localUnipotentRadicalSp v p' ⊓ localUnipotentRadicalSp v (-p) ↔
    ∀ a b, ¬(wtL p a < wtL p b ∧ wtL p' b < wtL p' a) → g.val a b = (1 : Matrix _ _ (Fv F v)) a b := by
  simp only [Subgroup.mem_inf, mem_uSp, doubledWeight_neg, neg_le_neg_iff]
  refine ⟨fun h a b e => ?_, fun h => ⟨fun a b e => h a b (by omega), fun a b e => h a b (by omega)⟩⟩
  rcases le_or_gt (wtL p' a) (wtL p' b) with d | d
  · exact h.1 a b d
  · exact h.2 a b (by omega)
theorem radical_inf_opposite_refinement_eq (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') :
    localUnipotentRadicalSp v (rf (𝔣.up l')) ⊓ localUnipotentRadicalSp v (-rf (𝔣.up l)) = 𝔣.S l l' := by
  ext g; simp only [mem_radical_inf_opposite_radical_iff, refinement_inversion_iff hl hl']
theorem ht_lc (hl : 𝔣.Reg l) (z) : IsLocallyConstant (ht 𝔣 l z) :=
  ((smooth_iff_exists_open_subgroup (f := ht 𝔣 l z)).2 ⟨Kv n v, isOpen_Kv, fun k hk => funext fun g => ht_K hl z g hk⟩).isLocallyConstant
theorem conv_ht (hg : GindikinKarpelevichConvergence v n) (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') : ∃ X : ℝ, ∀ z, 𝔣.Far l l' X z →
    Integrable (fun u : 𝔣.S l l' => ht 𝔣 l (z + 𝔣.rhoL l) u.1) (μS 𝔣 l l') := by
  obtain ⟨X, hX⟩ := hg (rf (𝔣.up l)) (rf (𝔣.up l')) doubledWeight_refinement_injective doubledWeight_refinement_injective
  let B := ∑ i, ‖𝔣.rhoL l i‖
  have hB : ∀ a, |(wtL (𝔣.rhoL l) a).re| ≤ B := by
    have : ∀ i, |(𝔣.rhoL l i).re| ≤ B := fun i => (Complex.abs_re_le_norm _).trans
      (Finset.single_le_sum (f := fun i => ‖𝔣.rhoL l i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    rintro (a | a) <;> simpa [wtL] using this a
  refine ⟨X + 2 * B, fun z hz => ?_⟩
  have H := hX (fun x => ((z + 𝔣.rhoL l) (𝔣.β.blk x)).re) (fun g => ‖ht 𝔣 l (z + 𝔣.rhoL l) g‖)
    (fun a b h1 h2 => ?_) (fun u hu μ k hk => ?_)
  · rw [radical_inf_opposite_refinement_eq hl hl'] at H
    refine ⟨((ht_lc hl _).continuous.comp continuous_subtype_val).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, ofReal_norm] using H (μS 𝔣 l l') inferInstance
  · obtain ⟨h1, h2⟩ := (refinement_inversion_iff hl hl' a b).1 ⟨h1, h2⟩
    have w : ∀ (l : 𝔣.Ch) a, wtL (𝔣.up l) a = wtL l (Sum.map 𝔣.β.blk 𝔣.β.blk a) := by
      rintro l (a | a) <;> rfl
    have w' : ∀ a, wtL (fun x => ((z + 𝔣.rhoL l) (𝔣.β.blk x)).re) a =
        (wtL z (Sum.map 𝔣.β.blk 𝔣.β.blk a)).re + (wtL (𝔣.rhoL l) (Sum.map 𝔣.β.blk 𝔣.β.blk a)).re := by
      rintro (a | a) <;> simp [wtL]; ring
    rw [w, w] at h1 h2
    have := hz _ _ h1 h2
    have b1 := abs_le.1 (hB (Sum.map 𝔣.β.blk 𝔣.β.blk a))
    have b2 := abs_le.1 (hB (Sum.map 𝔣.β.blk 𝔣.β.blk b))
    rw [w', w']; rw [Complex.sub_re] at this
    linarith [b1.1, b2.2]
  · have c := isCh_ch_of_reg hl (z + 𝔣.rhoL l)
    rw [ht_eq hl _ (mul_mem (radical_refinement_le_parabolicSp hu) (tt_par μ)) hk, c.1 _ (radical_refinement_le_parabolicSp hu) _ (tt_par μ), c.u (radical_refinement_le_parabolicSp hu) hu,
      one_mul, blockCharacter_torusElement, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v)]
    simp
end SymplecticTransfer.G4
