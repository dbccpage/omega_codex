import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.SurjectivityAndKernel
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.ResidueSurjectivity
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard

namespace PadicSections
namespace G
namespace KummerSelmerFiniteness

open B

theorem finite_selmer_quotient_powers {k F : Type} [Field k] [Field F] [Algebra k F] (hk : IsAlgClosed k)
    (hF : IsFunField k F) (hP : PicHyp k F) (S : Finset (HPlace k F)) (n : ℕ) (hn : 1 ≤ n) :
    Finite (twU k F S n ⧸ (twPow F n).subgroupOf (twU k F S n)) := by
  haveI := hk
  obtain ⟨-, hU, hD, hL, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0 := PadicSections.K.deg_principal_eq_zero k F hF
  have hcst : ∀ f : F, IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c :=
    fun f hf => PadicSections.V.exists_eq_const_of_isDivOf_zero hL hf
  have hdiv : ∀ x : PicardZero k F, ∃ y : PicardZero k F, n • y = x := hP.div n hn
  haveI : Finite (Pic0Tors k F n) := hP.fin n hn
  have hPK : (twPow F n).subgroupOf (twU k F S n) ≤ orderResidueKernel k F hU hD S n := fun x hx => by
    show orderResidueHom k F hU hD S n x.1 = 1
    apply Multiplicative.toAdd.injective
    funext V
    rw [orderResidueHom_apply, toAdd_one, Pi.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (dvd_unitDivisor_of_nth_power hU hD hx V)
  have h1 := Subgroup.relIndex_mul_index hPK
  have h2 : ((twPow F n).subgroupOf (twU k F S n)).relIndex (orderResidueKernel k F hU hD S n) ≠ 0 := by
    show (((twPow F n).subgroupOf (twU k F S n)).subgroupOf (orderResidueKernel k F hU hD S n)).index ≠ 0
    rw [← toPicZeroTorsion_ker hU hD hdp hk hcst hn, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr (toPicZeroTorsion_surj hU hD hdp hn), Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd]
    exact Nat.card_pos.ne'
  have h3 : (orderResidueKernel k F hU hD S n).index = n ^ (S.card - 1) := by
    show (((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).ker).index = _
    rw [Subgroup.index_ker]
    have e : ((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).range ≃
        (coordinateSumHom S n).ker :=
      Equiv.subtypeEquiv Multiplicative.toAdd (fun z => by
        rw [MonoidHom.mem_range]
        constructor
        · rintro ⟨f, rfl⟩
          exact orderResidueHom_mem_ker_coordinateSumHom hU hD hdeg1 hdp f.2
        · intro hz
          obtain ⟨f, hf, hfz⟩ := exists_orderResidueHom_eq_of_sum_eq_zero hU hD hdeg1 hdiv hn _ hz
          exact ⟨⟨f, hf⟩, Multiplicative.toAdd.injective hfz⟩)
    rw [Nat.card_congr e, card_ker_coordinateSumHom _ _ hn, Fintype.card_coe]
  apply Subgroup.index_ne_zero_iff_finite.mp
  rw [← h1, h3]
  exact mul_ne_zero h2 (pow_ne_zero _ (by omega))

end KummerSelmerFiniteness
end G
end PadicSections
