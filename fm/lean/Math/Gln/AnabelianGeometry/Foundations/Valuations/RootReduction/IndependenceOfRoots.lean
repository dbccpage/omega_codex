import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.FiniteField

noncomputable section

namespace PadicSections
namespace G

theorem rootSum_independent_of_choices_of (hA1 : RootsFieldMapsOntoRootsOfUnity) : Rc2Indep := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htk e1 he1 m' b hm hb P₀ Bp hP₀ hco
    hsep hBp om x hx e he w hw zf hzf
  have : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have : CharP D.Om p := HE.charP_of_evaluation (Fact.out : p.Prime) hR.1 hR.2.2.1
  have hQ : 2 ≤ HE.Qb l D b := two_le_card_rootsField hKo b hb
  have hQ1 : HE.Qb l D b - 1 ≠ 0 := by omega
  have h0k : (0 : D.Om) ∈ HE.algebraicConstants p D :=
    ⟨1, le_rfl, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  have he10 : e1 0 = 0 := by
    have h := (he1.2.2.2 0 h0k 0 h0k).1
    rw [add_zero] at h
    linear_combination -h
  have hFk := HE.rootsField_mem_constants p D l (Fact.out : p.Prime) hl hpl b
  apply finsum_mem_congr rfl
  intro α hα
  have hβ : (bivariateTransport e1 Bp).eval α ≠ 0 := hBp α hα.1
  have hz := hzf α hα.1 hα.2
  have hzk : ((zf α : HE.rootsField D.Om l b) : D.Om) ∈ HE.algebraicConstants p D :=
    hFk _ (zf α : HE.rootsField D.Om l b).2
  have hz0 : e1 ((zf α : HE.rootsField D.Om l b) : D.Om) ≠ 0 := by
    intro h0
    rw [← he10] at h0
    have h1 := he1.1 hzk h0k h0
    exact (zf α).ne_zero (Subtype.ext h1)
  have hwα : w α ≠ 0 := by
    intro h
    rw [h, div_zero] at hz
    exact hz0 hz
  have hex : ∃ v : HE.RatFuncZModClosure p, v ^ (HE.Qb l D b - 1) = (bivariateTransport e1 Bp).eval α := ⟨w α, hw α hα.1⟩
  have hw0 : chosenRootOfOrderPred (HE.Qb l D b) ((bivariateTransport e1 Bp).eval α) ^ (HE.Qb l D b - 1) = (bivariateTransport e1 Bp).eval α := by
    unfold chosenRootOfOrderPred
    rw [dif_pos hex]
    exact hex.choose_spec
  set w0 := chosenRootOfOrderPred (HE.Qb l D b) ((bivariateTransport e1 Bp).eval α) with hw0def
  have hw00 : w0 ≠ 0 := by
    intro h
    rw [h, zero_pow hQ1] at hw0
    exact hβ hw0.symm
  have hy : (w0 / w α) ^ (HE.Qb l D b - 1) = 1 := by
    rw [div_pow, hw0, hw α hα.1, div_self hβ]
  obtain ⟨z, hzF, hzy⟩ := hA1 p l hl hpl K D e1 he1 b _ hy
  have hzL : z ∈ HE.LevelConstants p l D m' b :=
    ⟨(le_sup_right : HE.rootsField D.Om l b ≤ HE.LevelCompositumField l D m' b) hzF, hFk z hzF⟩
  have hxe : x ^ e ∈ HE.ConstantsFixingSubgroup₂ p D e1 (HE.LevelConstants p l D m' b) := Subgroup.pow_mem _ hx e
  have hfix : (x ^ e) (w0 / w α) = w0 / w α := by
    rw [← hzy]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hxe _
      (IntermediateField.subset_adjoin _ _ ⟨z, hzL, rfl⟩)
  have hrat : (x ^ e) w0 / w0 = (x ^ e) (w α) / w α := by
    have hdivMulCancel : (w0 / w α) * w α = w0 := div_mul_cancel₀ w0 hwα
    conv_lhs => rw [← hdivMulCancel]
    rw [map_mul, hfix, mul_div_mul_left _ _ (div_ne_zero hw00 hwα)]
  have hinv : rc2Inv l b e1 (e1 ((zf α : HE.rootsField D.Om l b) : D.Om)) = zf α := by
    have hex2 : ∃ r : (HE.rootsField D.Om l b)ˣ,
        e1 ((r : HE.rootsField D.Om l b) : D.Om) = e1 ((zf α : HE.rootsField D.Om l b) : D.Om) :=
      ⟨zf α, rfl⟩
    unfold rc2Inv
    rw [dif_pos hex2]
    apply Units.ext
    apply Subtype.ext
    exact he1.1 (hFk _ (hex2.choose : HE.rootsField D.Om l b).2) hzk hex2.choose_spec
  rw [hrat, ← hz, hinv]

end G
end PadicSections

end
