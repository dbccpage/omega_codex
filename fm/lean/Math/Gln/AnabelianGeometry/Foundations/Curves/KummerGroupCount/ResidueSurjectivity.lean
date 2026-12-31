import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.ResidueImage

namespace PadicSections
namespace G

open B

section SumZeroResidueRealization

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_orderResidueHom_eq_of_sum_eq_zero (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (hdeg1 : ∀ V : HPlace k F, V.deg = 1)
    {n : ℕ} (hdiv : ∀ x : PicardZero k F, ∃ y : PicardZero k F, n • y = x) (hn : 1 ≤ n)
    {S : Finset (HPlace k F)} (v : S → ZMod n) (hv : v ∈ (coordinateSumHom S n).ker) :
    ∃ f ∈ twU k F S n, Multiplicative.toAdd (orderResidueHom k F hU hD S n f) = v := by
  classical
  have : NeZero n := ⟨by omega⟩
  rcases S.eq_empty_or_nonempty with hS | ⟨V₀, hV₀⟩
  · subst hS
    exact ⟨1, (twU k F ∅ n).one_mem, funext fun V => (Finset.notMem_empty V.1 V.2).elim⟩
  rw [AddMonoidHom.mem_ker, coordinateSumHom_apply] at hv
  set a : HPlace k F → ℤ := fun V => if h : V ∈ S then ((v ⟨V, h⟩).val : ℤ) else 0 with ha
  have haS : ∀ V, a V ≠ 0 → V ∈ S := fun V hV => by
    by_contra h; exact hV (by simp [ha, h])
  set s : ℤ := ∑ V ∈ S, a V with hs
  set D : HDiv k F := Finsupp.onFinset S a haS - Finsupp.single V₀ s with hDdef
  have hDV : ∀ V, D V = a V - (Finsupp.single V₀ s) V := fun V => by
    simp [hDdef]
  have hdegD : degHom k F D = 0 := by
    rw [hDdef, map_sub]
    show HDiv.deg _ - HDiv.deg _ = 0
    rw [PadicSections.V.CPDesc_deg_single V₀ s (hdeg1 V₀), deg_eq_finsupp_sum_of_deg_one hdeg1,
      Finsupp.onFinset_sum _ (fun _ => rfl), ← hs, sub_self]
  have hs0 : ((s : ℤ) : ZMod n) = 0 := by
    rw [hs, Int.cast_sum, ← Finset.sum_coe_sort S]
    have h1 : ∀ W : S, ((a W : ℤ) : ZMod n) = v W := fun W => by simp [ha, W.2]
    simp only [h1]
    exact hv
  obtain ⟨y, hy⟩ := hdiv (QuotientAddGroup.mk ⟨D, hdegD⟩)
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hy
  obtain ⟨h, hh0, hh⟩ := hy
  have hhD : IsDivOf k F ((Units.mk0 h hh0 : Fˣ) : F) (D - n • (E : HDiv k F)) := by
    rw [Units.val_mk0]; convert hh using 1; simp [sub_eq_neg_add]
  have hdv := unitDivisor_eq hU hD hhD
  refine ⟨Units.mk0 h hh0, (unitDivisor_memU hU hD).2 fun V hV => ?_, funext fun V => ?_⟩
  · rw [hdv, Finsupp.sub_apply, hDV, Finsupp.smul_apply, nsmul_eq_mul]
    have hV0 : V₀ ≠ V := fun e => hV (e ▸ hV₀)
    simp [ha, hV, hV0]
  · rw [orderResidueHom_apply, hdv, Finsupp.sub_apply, hDV, Finsupp.smul_apply, nsmul_eq_mul,
      Finsupp.single_apply]
    have haV : ((a V : ℤ) : ZMod n) = v V := by simp [ha, V.2]
    split_ifs <;> push_cast <;> simp [haV, hs0]

end SumZeroResidueRealization

end G
end PadicSections
