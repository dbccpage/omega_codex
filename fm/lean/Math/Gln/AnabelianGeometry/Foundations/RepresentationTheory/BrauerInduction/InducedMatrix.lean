import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Defs

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace DescInd

open Matrix

variable {G : Type} [Group G] (H : Subgroup G) {a : ℕ}
  (ρ : H →* GeneralLinearGroup (Fin a) ℂ)

open scoped Classical in
noncomputable def InducedRepresentationMatrix (g : G) : Matrix ((G ⧸ H) × Fin a) ((G ⧸ H) × Fin a) ℂ := fun p q =>
  if h : (p.1.out)⁻¹ * g * q.1.out ∈ H then
    ((ρ ⟨_, h⟩ : GeneralLinearGroup (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ) p.2 q.2 else 0

theorem IM_mem_iff (c d : G ⧸ H) : c.out⁻¹ * d.out ∈ H ↔ c = d := by
  conv_rhs => rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' d]
  exact QuotientGroup.eq.symm

variable [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]

omit [Fintype (G ⧸ H)] in
theorem IM_one : InducedRepresentationMatrix H ρ 1 = 1 := by
  ext ⟨c, i⟩ ⟨e, l⟩
  by_cases hce : c = e
  · subst hce
    have hm : c.out⁻¹ * 1 * c.out ∈ H := by simp
    have h1 : (⟨c.out⁻¹ * 1 * c.out, hm⟩ : H) = 1 := Subtype.ext (by simp)
    simp only [InducedRepresentationMatrix, dif_pos hm, h1, map_one, Units.val_one, Matrix.one_apply, Prod.mk.injEq, true_and]
  · have hm' : c.out⁻¹ * 1 * e.out ∉ H := fun h => hce ((IM_mem_iff H c e).mp (by simpa using h))
    simp only [InducedRepresentationMatrix, dif_neg hm', Matrix.one_apply, Prod.mk.injEq, hce, false_and, if_false]

omit [DecidableEq (G ⧸ H)] in
theorem IM_mul (g k : G) : InducedRepresentationMatrix H ρ (g * k) = InducedRepresentationMatrix H ρ g * InducedRepresentationMatrix H ρ k := by
  ext ⟨c, i⟩ ⟨e, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  set d0 : G ⧸ H := ((g⁻¹ * c.out : G) : G ⧸ H) with hd0
  have key : ∀ d : G ⧸ H, (c.out⁻¹ * g * d.out ∈ H ↔ d = d0) := by
    intro d
    rw [eq_comm, hd0]
    conv_rhs => rw [← QuotientGroup.out_eq' d]
    rw [QuotientGroup.eq]
    simp [mul_assoc]
  rw [Finset.sum_eq_single d0]
  · have hu : c.out⁻¹ * g * d0.out ∈ H := (key d0).mpr rfl
    by_cases hv : d0.out⁻¹ * k * e.out ∈ H
    · have hw : c.out⁻¹ * (g * k) * e.out ∈ H := by
        have := H.mul_mem hu hv
        simpa [mul_assoc] using this
      have hprod : (⟨c.out⁻¹ * (g * k) * e.out, hw⟩ : H) = ⟨_, hu⟩ * ⟨_, hv⟩ := by
        apply Subtype.ext
        simp [mul_assoc]
      simp only [InducedRepresentationMatrix, dif_pos hw, dif_pos hu, dif_pos hv, hprod, map_mul, Units.val_mul,
        Matrix.mul_apply]
    · have hw : c.out⁻¹ * (g * k) * e.out ∉ H := by
        intro hw
        apply hv
        have := H.mul_mem (H.inv_mem hu) hw
        simpa [mul_assoc] using this
      simp only [InducedRepresentationMatrix, dif_neg hw, dif_pos hu, dif_neg hv, mul_zero, Finset.sum_const_zero]
  · intro d _ hd
    have : c.out⁻¹ * g * d.out ∉ H := fun h => hd ((key d).mp h)
    simp only [InducedRepresentationMatrix, dif_neg this, zero_mul, Finset.sum_const_zero]
  · simp

noncomputable def IMh : G →* Matrix ((G ⧸ H) × Fin a) ((G ⧸ H) × Fin a) ℂ where
  toFun := InducedRepresentationMatrix H ρ
  map_one' := IM_one H ρ
  map_mul' := IM_mul H ρ

omit [DecidableEq (G ⧸ H)] in
open scoped Classical in
theorem IM_trace (g : G) : (InducedRepresentationMatrix H ρ g).trace = ∑ c : G ⧸ H,
    if h : c.out⁻¹ * g * c.out ∈ H then
      ((ρ ⟨_, h⟩ : GeneralLinearGroup (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ).trace else 0 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : c.out⁻¹ * g * c.out ∈ H
  · simp only [InducedRepresentationMatrix, dif_pos h]
  · simp only [InducedRepresentationMatrix, dif_neg h, Finset.sum_const_zero]

end DescInd
end GreenBrauerCharacters
end G
end PadicSections
