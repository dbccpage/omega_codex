import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.TorsionDivisors
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.PoleOrderBasis

noncomputable section

namespace PadicSections
namespace G
namespace ReducedDivisorUniqueness

open B V

variable {k N : Type} [Field k] [Field N] [Algebra k N]

theorem shift_eq (x : HPlace k N) (E : HDiv k N) :
    MarkedCurveModel.divisorShiftAt x E = E - Finsupp.single x E.deg := by
  unfold MarkedCurveModel.divisorShiftAt
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem deg_single_one {x : HPlace k N} (hx : x.deg = 1) (m : ℤ) :
    HDiv.deg (Finsupp.single x m) = m := by
  rw [RiemannRochInterpolation.deg_single, hx]; simp

theorem isDivOf_one : IsDivOf k N (1 : N) 0 := fun V t _ => by simp

variable [IsAlgClosed k]

theorem key (hF : IsFunField k N) {gN : ℕ} (hg : IsGenus k N (gN : ℤ)) {x : HPlace k N}
    {E E' : HDiv k N} (hE : 0 ≤ E) (hE'0 : 0 ≤ E') (hE' : LSp (E' - Finsupp.single x 1) = ⊥)
    {m : ℤ} (hm : 0 ≤ m) {f : N} (hf : f ≠ 0)
    (hD : IsDivOf k N f (E - E' + Finsupp.single x m)) : E = E' := by
  classical
  obtain ⟨-, hu, -, -, -, hdeg, -⟩ := CBaseT_base k N hF
  rcases (show m = 0 ∨ 1 ≤ m by omega) with h0 | h1
  · subst h0
    have hfL : f ∈ LSp E' := by
      rw [mem_riemannRochSpace_iff_inL₃, ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hD]
      intro V
      have := hE V
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_zero, Finsupp.coe_zero,
        Pi.zero_apply] at this ⊢
      omega
    have := (hg.1 E').1
    have hst := RiemannRochSpaceDimensionCount.step hg hdeg hu x (E' - Finsupp.single x 1)
    rw [sub_add_cancel, hE', finrank_bot] at hst
    have h1 : (1 : N) ∈ LSp E' := by
      rw [mem_riemannRochSpace_iff_inL₃, ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu isDivOf_one]
      intro V
      have := hE'0 V
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega
    have hne : (⟨1, h1⟩ : LSp E') ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
    have hr : Module.finrank k (LSp E') = 1 := by
      have := (Module.finrank_pos_iff_exists_ne_zero (R := k)).2 ⟨_, hne⟩
      omega
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hr ⟨f, hfL⟩
    have hfc : f = algebraMap k N c := by
      have := congrArg Subtype.val hc
      simp only [SetLike.val_smul] at this
      rw [← this, Algebra.smul_def, mul_one]
    have hc0 : c ≠ 0 := by rintro rfl; exact hf (by simp [hfc])
    have hcD : IsDivOf k N f 0 := by rw [hfc]; exact DivisorAutomorphismAction.isDivOf_const c hc0
    have hu0 := DivisorAutomorphismAction.isDivOf_unique hF hD hcD
    simp only [Finsupp.single_zero, add_zero, sub_eq_zero] at hu0
    exact hu0
  · exfalso
    have hfL : f ∈ LSp (E' - Finsupp.single x 1) := by
      rw [mem_riemannRochSpace_iff_inL₃, ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hD]
      intro V
      have := hE V
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.coe_zero,
        Pi.zero_apply] at this ⊢
      by_cases hV : x = V
      · rw [Finsupp.single_apply, Finsupp.single_apply, if_pos hV, if_pos hV]; omega
      · rw [Finsupp.single_apply, Finsupp.single_apply, if_neg hV, if_neg hV]; omega
    rw [hE', Submodule.mem_bot] at hfL
    exact hf hfL

theorem uniq (hF : IsFunField k N) {gN : ℕ} (hg : IsGenus k N (gN : ℤ)) {x : HPlace k N}
    {E E' : HDiv k N} (hE0 : 0 ≤ E) (hEL : LSp (E - Finsupp.single x 1) = ⊥)
    (hE'0 : 0 ≤ E') (hE'L : LSp (E' - Finsupp.single x 1) = ⊥)
    (hP : MarkedCurveModel.divisorShiftAt x E - MarkedCurveModel.divisorShiftAt x E' ∈ Prin k N) : E = E' := by
  obtain ⟨f, hf0, hf⟩ := hP
  rw [shift_eq, shift_eq] at hf
  rcases le_total E.deg E'.deg with h | h
  · have e : E - Finsupp.single x E.deg - (E' - Finsupp.single x E'.deg) =
        E - E' + Finsupp.single x (E'.deg - E.deg) := by
      rw [Finsupp.single_sub]; abel
    have hf' : IsDivOf k N f (E - E' + Finsupp.single x (E'.deg - E.deg)) := by
      rw [← e]; exact hf
    exact key hF hg hE0 hE'0 hE'L (by omega) hf0 hf'
  · have e : -(E - Finsupp.single x E.deg - (E' - Finsupp.single x E'.deg)) =
        E' - E + Finsupp.single x (E.deg - E'.deg) := by
      rw [Finsupp.single_sub]; abel
    have hf' : IsDivOf k N f⁻¹ (E' - E + Finsupp.single x (E.deg - E'.deg)) := by
      rw [← e]; exact DivisorAutomorphismAction.isDivOf_inv hf
    exact (key hF hg hE'0 hE0 hEL (by omega) (inv_ne_zero hf0) hf').symm

end ReducedDivisorUniqueness
end G
end PadicSections
