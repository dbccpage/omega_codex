import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

theorem card_units_mod_powers_le_pow {k F : Type} [Field k] [Field F] [Algebra k F] (S : Finset (HPlace k F))
    (g n : ℕ) (hyp : twHyp k F g n)
    (hP : Finite (Pic0Tors k F n) ∧ Nat.card (Pic0Tors k F n) ≤ n ^ (2 * g)) :
    Finite (twU k F S n ⧸ (twPow F n).subgroupOf (twU k F S n)) ∧
      Nat.card (twU k F S n ⧸ (twPow F n).subgroupOf (twU k F S n)) ≤ n ^ (2 * g + S.card) := by
  classical
  obtain ⟨hk, hF, hg, hn, hnk⟩ := hyp
  have := hk
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨-, hU, hD, hL, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0 := PadicSections.K.deg_principal_eq_zero k F hF
  have hcst : ∀ f : F, IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c :=
    fun f hf => PadicSections.V.exists_eq_const_of_isDivOf_zero hL hf
  haveI := hP.1
  have hPK : (twPow F n).subgroupOf (twU k F S n) ≤ orderResidueKernel k F hU hD S n := fun x hx => by
    show orderResidueHom k F hU hD S n x.1 = 1
    apply Multiplicative.toAdd.injective
    funext V
    rw [orderResidueHom_apply, toAdd_one, Pi.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (dvd_unitDivisor_of_nth_power hU hD hx V)
  have h1 := Subgroup.relIndex_mul_index hPK
  have h2 : ((twPow F n).subgroupOf (twU k F S n)).relIndex (orderResidueKernel k F hU hD S n) ≤
      n ^ (2 * g) ∧
      ((twPow F n).subgroupOf (twU k F S n)).relIndex (orderResidueKernel k F hU hD S n) ≠ 0 := by
    show (((twPow F n).subgroupOf (twU k F S n)).subgroupOf (orderResidueKernel k F hU hD S n)).index ≤ _ ∧
      (((twPow F n).subgroupOf (twU k F S n)).subgroupOf (orderResidueKernel k F hU hD S n)).index ≠ 0
    rw [← toPicZeroTorsion_ker hU hD hdp hk hcst hn, Subgroup.index_ker]
    refine ⟨le_trans (Finite.card_subtype_le _) ?_, Nat.card_pos.ne'⟩
    rw [Nat.card_congr Multiplicative.toAdd]
    exact hP.2
  have h3 : (orderResidueKernel k F hU hD S n).index ≤ n ^ S.card ∧ (orderResidueKernel k F hU hD S n).index ≠ 0 := by
    show (((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).ker).index ≤ _ ∧
      (((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).ker).index ≠ 0
    rw [Subgroup.index_ker]
    refine ⟨?_, Nat.card_pos.ne'⟩
    have hinj : Function.Injective (fun z : ((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).range =>
        (⟨Multiplicative.toAdd z.1, by
          obtain ⟨f, hf⟩ := MonoidHom.mem_range.1 z.2
          rw [← hf]
          exact orderResidueHom_mem_ker_coordinateSumHom hU hD hdeg1 hdp f.2⟩ : (coordinateSumHom S n).ker)) := by
      intro a b hab
      have h := congrArg Subtype.val hab
      exact Subtype.ext (Multiplicative.toAdd.injective h)
    refine le_trans (Nat.card_le_card_of_injective _ hinj) ?_
    rw [card_ker_coordinateSumHom _ _ hn, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have hidx : ((twPow F n).subgroupOf (twU k F S n)).index ≤ n ^ (2 * g + S.card) := by
    rw [← h1, pow_add]
    exact Nat.mul_le_mul h2.1 h3.1
  have hne : ((twPow F n).subgroupOf (twU k F S n)).index ≠ 0 := by
    rw [← h1]; exact mul_ne_zero h2.2 h3.2
  exact ⟨Subgroup.index_ne_zero_iff_finite.mp hne, hidx⟩

end UltralimitFunctionField
end G
end PadicSections
