import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Lengths.SignAndDefects
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Lengths.MorphismsOffSubspace

noncomputable section
namespace HeightLimitLattices
open AbcFoundations

theorem lenLaws {A : Arith} {dg : Degree A} {C : ℝ} (F : FormLaws) (T : TauLaws dg) (H : HtLaws dg C)
    (M : MorLaws A) (M' : MapLaws A) : ∃ C', LenLaws dg C' := by
  have C1 := H.one_le
  have up : ∀ {c e : ℝ}, c ≤ 115 → 0 ≤ e → c * C * e ≤ 115 * C * e := fun l e0 =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (by linarith)) e0
  exact ⟨115 * C,
    { one_le := by linarith
      nonneg := len_nonneg F T H M
      bot := len_bot F T H M
      plain := fun S _ r0 w => (len_plain F T H M S r0 w).trans (up (by norm_num) (mu_nonneg _))
      modular := fun r hX hY => (len_modular F H r hX hY).trans (up (by norm_num) (mu_nonneg _))
      mono := fun hX hY h0 m =>
        (len_mono F T H hX hY h0 m).trans (add_le_add le_rfl (up (by norm_num) (errorTerm_nonneg h0 _)))
      rank := fun hX hY _ h0 ht => len_rank F T H M M' hX hY h0 ht
      off := fun hX hY r0 _ m =>
        let ⟨X', a, b, c, d, e⟩ := len_off F T H M hX hY r0 m
        ⟨X', a, b, c, d, e.trans (add_le_add le_rfl (up (by norm_num) (mu_nonneg _)))⟩
      defect := fun hX hY h0 e n =>
        (len_defect F T H M hX hY h0 e n).trans (add_le_add le_rfl (up (by norm_num) (errorTerm_nonneg h0 _)))
      low := fun r hX w w' =>
        (len_low F T H M r hX w w').trans (add_le_add le_rfl (up (by norm_num) (mu_nonneg _)))
      ren := objectLength_rename F T H M }⟩

end HeightLimitLattices
