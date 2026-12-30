import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.NumberFieldCharts.HeightLowerBound
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.NumberFieldCharts.ReductionMorphisms

noncomputable section
namespace HeightLimitLattices
open AbcFoundations

theorem fieldLaws {A : Arith} {dg : Degree A} {C : ℝ} (F : FormLaws) (T : TauLaws dg) (H : HtLaws dg C)
    (K : ∀ (L : Type) [Field L] [NumberField L], ChartLaws L) :
    ∃ C', HtLaws dg C' ∧ ∀ (L : Type) [Field L] [NumberField L], FieldLaws dg C' L := by
  have C1 := H.one_le
  refine ⟨5 * C, H.mono_const (by linarith), fun L _ _ =>
    { index := fun G _ S α a b c => field_index F T H (K L) S α a b c
      even := fun G _ _ _ σ S r a b c d => (field_even F T H (K L) σ S r a b c d).trans
        (mul_le_mul_of_nonneg_right (by linarith) (mu_nonneg _))
      even_plain := fun κ _ S r a b => (field_even_plain H S r a b).trans
        (le_mul_of_one_le_left (mu_nonneg _) (by linarith))
      lower := fun G _ S η a b => field_lower T H (K L) S a b
      upper := fun G _ S η a b => (field_upper F T H (K L) S a b).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (by linarith) (errorTerm_nonneg a.nonneg _)))
      ext_stable := field_ext_stable F (K L)
      ext_map := field_ext_map F (K L)
      stable_map := field_stable_map F (K L)
      ext_fam := field_ext_fam F (K L)
      off := field_off F (K L)
      off_fam := field_off_fam F (K L)
      lat := field_lat F (K L) }⟩

end HeightLimitLattices
