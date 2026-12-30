import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorLifting.DivisorDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem isDivOf_pow_nsmul₃ {K F : Type} [Field K] [Field F] [Algebra K F] {g : F}
    {D : HDiv K F} (hg : IsDivOf K F g D) (n : ℕ) : IsDivOf K F (g ^ n) (n • D) :=
  fun V t ht => by
    rw [map_pow, hg V t ht, Finsupp.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

theorem reduction_not_pow_of_not_pow (hRU : Api_RedUnit5G.{0}) (hTI : Api_TorsInj5G.{0}) : ReductionOfNonPowerIsNonPower := by
  intro E _ O F _ _ Fb _ _ S l hset hl hl0 R f hf hU hred hnot hpb
  obtain ⟨gb, hgb⟩ := hpb
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  have hperf : PerfectField (IsLocalRing.ResidueField O) := inferInstance
  have hG := closedRankOne_of_isClosedEquicharValuedField hset
  have hB := CBaseT_base E F R.Gr.fun_F
  have hBb := CBaseT_base (IsLocalRing.ResidueField O) Fb R.Gr.isFunField_reduction
  have hall : ∀ V : HPlace E F, V.deg = 1 := hB.2.2.2.2.2.1
  have hDP : PrincipalDivisorDegreeZero₄.{0} := principalDegreeZeroOfBaseFacts_holds CBaseT_base K.riemannRoch_algClosed
  obtain ⟨hf0, D, hD, hDoff⟩ := hU
  have hval : R.Gr.A.valuation f = 1 := by
    refine (le_iff_lt_or_eq.1 (R.Gr.A.valuation_le_one ⟨f, hf⟩)).resolve_left ?_
    intro hlt
    exact hred (by rw [Defs_red_mem R.Gr hf]; exact (R.Gr.res_eq_zero ⟨f, hf⟩).2 hlt)
  have hDb : IsDivOf _ Fb (R.Gr.red f) (R.Gr.redDiv2 R.h D) :=
    hRU E O F Fb hG hperf R.Gr R.nd R.h f D hf hval hD (fun V _ => hall V)
  have hgb0 : gb ≠ 0 := by
    intro h0
    apply hred
    rw [Defs_red_mem R.Gr hf, ← hgb, h0, zero_pow hl.ne_zero]
  obtain ⟨Eb, hEb⟩ := hBb.2.2.1 gb hgb0
  have hpow : IsDivOf _ Fb (R.Gr.red f) (l • Eb) := by
    rw [Defs_red_mem R.Gr hf, ← hgb]
    exact isDivOf_pow_nsmul₃ hEb l
  have heq : R.Gr.redDiv2 R.h D = l • Eb := CPDesc_div_unique hBb.2.1 hDb hpow
  have hdvd : ∀ P, (l : ℤ) ∣ D P := dvd_divisor_of_dvd_off_of_dvd_reduction R hall l D hDoff (fun W => by
    rw [heq, Finsupp.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _)
  let D0 : HDiv E F := Finsupp.mapRange (fun n : ℤ => n / (l : ℤ)) (by simp) D
  have hlD0 : l • D0 = D := by
    ext P
    rw [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.mapRange_apply]
    exact Int.mul_ediv_cancel' (hdvd P)
  have hDprin : D ∈ Prin E F := ⟨f, hf0, hD⟩
  have hdeg0 : HDiv.deg D = 0 := hDP E F R.Gr.fun_F D hDprin
  have hD0 : D0 ∈ DegreeZeroDivisors E F := by
    show degHom E F D0 = 0
    have h1 : degHom E F D = (l : ℤ) * degHom E F D0 := by
      rw [← hlD0, map_nsmul, nsmul_eq_mul]
    have h2 : degHom E F D = 0 := hdeg0
    rw [h2] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast hl.ne_zero)
  set x : PicardZero E F := QuotientAddGroup.mk (⟨D0, hD0⟩ : DegreeZeroDivisors E F) with hxdef
  have hx : x ∈ Pic0Tors E F l := by
    show l • x = 0
    rw [hxdef, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul]
    rw [hlD0]
    exact hDprin
  have hredD0 : R.Gr.redDiv2 R.h D0 = Eb := by
    ext W
    have h3 : l • R.Gr.redDiv2 R.h D0 = l • Eb := by rw [← map_nsmul, hlD0, heq]
    have h4 := congrArg (fun Z : HDiv _ Fb => Z W) h3
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at h4
    exact mul_left_cancel₀ (by exact_mod_cast hl.ne_zero) h4
  have hxr : R.Gr.pic0Red2 R.h R.hd R.hp x = 0 := by
    show (QuotientAddGroup.mk (⟨R.Gr.redDiv2 R.h D0, R.hd D0 hD0⟩ : DegreeZeroDivisors _ Fb) : PicardZero _ Fb) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    show R.Gr.redDiv2 R.h D0 ∈ Prin _ Fb
    rw [hredD0]
    exact ⟨gb, hgb0, hEb⟩
  have hx0 := hTI E O F Fb hG hperf hall R.Gr R.nd R.h R.hd R.hp l hl0 x hx hxr
  have hD0p : D0 ∈ Prin E F := by
    have := (QuotientAddGroup.eq_zero_iff _).1 hx0
    rw [AddSubgroup.mem_addSubgroupOf] at this
    exact this
  obtain ⟨h, hh0, hhD⟩ := hD0p
  have hq : IsDivOf E F (f * (h ^ l)⁻¹) 0 := by
    have := CPDesc_div_mul hD (CPDesc_div_inv (isDivOf_pow_nsmul₃ hhD l))
    rw [hlD0, add_neg_cancel] at this
    exact this
  obtain ⟨c, hc⟩ := exists_eq_const_of_isDivOf_zero hB.2.2.2.1 hq
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c hl.pos
  apply hnot
  refine ⟨algebraMap E F a * h, ?_⟩
  have hh : h ^ l ≠ 0 := pow_ne_zero _ hh0
  rw [mul_pow, ← map_pow, ha, ← hc]
  exact inv_mul_cancel_right₀ hh f

end G
end PadicSections
