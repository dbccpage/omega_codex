import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main

namespace PadicSections
namespace G

open B

theorem genBCStepUpperA_s2 (k F : Type) [Field k] [Field F] [Algebra k F] (S : Finset (HPlace k F))
    (g n : ℕ) (hyp : twHyp k F g n) (hpic : Nat.card (Pic0Tors k F n) = n ^ (2 * g)) :
    Finite (twU k F S n ⧸ (twPow F n).subgroupOf (twU k F S n)) ∧
    Nat.card (twU k F S n ⧸ (twPow F n).subgroupOf (twU k F S n)) ≤ n ^ (2 * g + (S.card - 1)) := by
  obtain ⟨hk, hF, hg, hn, hnk⟩ := hyp
  have := hk
  obtain ⟨-, hU, hD, hL, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0 := PadicSections.K.deg_principal_eq_zero k F hF
  have hcst : ∀ f : F, IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c :=
    fun f hf => PadicSections.V.exists_eq_const_of_isDivOf_zero hL hf
  have hPK : (twPow F n).subgroupOf (twU k F S n) ≤ orderResidueKernel k F hU hD S n := fun x hx => by
    show orderResidueHom k F hU hD S n x.1 = 1
    apply Multiplicative.toAdd.injective
    funext V
    rw [orderResidueHom_apply, toAdd_one, Pi.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (dvd_unitDivisor_of_nth_power hU hD hx V)
  have h1 := Subgroup.relIndex_mul_index hPK
  have h2 : ((twPow F n).subgroupOf (twU k F S n)).relIndex (orderResidueKernel k F hU hD S n) =
      n ^ (2 * g) := by
    show (((twPow F n).subgroupOf (twU k F S n)).subgroupOf (orderResidueKernel k F hU hD S n)).index = _
    rw [← toPicZeroTorsion_ker hU hD hdp hk hcst hn, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr (toPicZeroTorsion_surj hU hD hdp hn), Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd]
    exact hpic
  have hfinK : Finite (coordinateSumHom S n).ker := by
    apply Nat.finite_of_card_ne_zero
    rw [card_ker_coordinateSumHom _ _ hn]
    exact pow_ne_zero _ (by omega)
  have h3 : (orderResidueKernel k F hU hD S n).index ≠ 0 ∧
      (orderResidueKernel k F hU hD S n).index ≤ n ^ (S.card - 1) := by
    show (((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).ker).index ≠ 0 ∧
      (((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).ker).index ≤ _
    rw [Subgroup.index_ker]
    let ι : ((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).range →
        (coordinateSumHom S n).ker := fun z => ⟨Multiplicative.toAdd z.1, by
          obtain ⟨f, hf⟩ := z.2
          rw [← hf]
          exact orderResidueHom_mem_ker_coordinateSumHom hU hD hdeg1 hdp f.2⟩
    have hinj : Function.Injective ι := by
      intro a b h
      have h' := congrArg (fun w : (coordinateSumHom S n).ker => (w : S → ZMod n)) h
      exact Subtype.ext (Multiplicative.toAdd.injective h')
    have : Finite ((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).range :=
      Finite.of_injective ι hinj
    refine ⟨Nat.card_pos.ne', ?_⟩
    calc _ ≤ Nat.card (coordinateSumHom S n).ker := Nat.card_le_card_of_injective ι hinj
      _ = _ := by rw [card_ker_coordinateSumHom _ _ hn, Fintype.card_coe]
  have hidx : ((twPow F n).subgroupOf (twU k F S n)).index =
      n ^ (2 * g) * (orderResidueKernel k F hU hD S n).index := by
    rw [← h1, h2]
  refine ⟨?_, ?_⟩
  · apply Subgroup.index_ne_zero_iff_finite.mp
    rw [hidx]
    exact mul_ne_zero (pow_ne_zero _ (by omega)) h3.1
  · show ((twPow F n).subgroupOf (twU k F S n)).index ≤ _
    rw [hidx, pow_add]
    exact Nat.mul_le_mul_left _ h3.2

end G
end PadicSections
