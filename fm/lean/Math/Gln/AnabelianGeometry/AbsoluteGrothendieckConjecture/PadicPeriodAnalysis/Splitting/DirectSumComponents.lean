import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

noncomputable section

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {ι : Type*} [DecidableEq ι]
  {A : ι → Submodule K E}

def internalSumComponent (hA : DirectSum.IsInternal A) (b : ι) : E →ₗ[K] E :=
  (A b).subtype ∘ₗ (DirectSum.component K ι (fun i => A i) b) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA).symm.toLinearMap

theorem internalSumComponent_mem (hA : DirectSum.IsInternal A) (b : ι) (w : E) : internalSumComponent hA b w ∈ A b :=
  Submodule.coe_mem _

theorem internalSumComponent_eq_of [Fintype ι] (hA : DirectSum.IsInternal A) (y : ι → E) (hy : ∀ c, y c ∈ A c)
    (w : E) (hw : ∑ c, y c = w) (b : ι) : internalSumComponent hA b w = y b := by
  set z : DirectSum ι (fun i => A i) := ∑ c, DirectSum.lof K ι (fun i => A i) c ⟨y c, hy c⟩ with hz
  have hzw : DirectSum.coeLinearMap A z = w := by
    rw [hz, map_sum, ← hw]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  have hsymm : (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA).symm w = z := by
    rw [LinearEquiv.symm_apply_eq]; exact hzw.symm
  simp only [internalSumComponent, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hsymm,
    Submodule.coe_subtype]
  rw [hz, map_sum, Finset.sum_eq_single b]
  · rw [DirectSum.component.lof_self]
  · intro c _ hcb
    rw [DirectSum.component.of, dif_neg hcb]
  · intro h; exact absurd (Finset.mem_univ b) h

theorem sum_internalSumComponent [Fintype ι] (hA : DirectSum.IsInternal A) (w : E) :
    ∑ b, internalSumComponent hA b w = w := by
  set z := (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA).symm w with hzdef
  have hw : DirectSum.coeLinearMap A z = w := by
    rw [hzdef]; exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA).apply_symm_apply w
  have h1 : ∀ b, internalSumComponent hA b w = (z b : E) := by
    intro b
    simp only [internalSumComponent, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Submodule.coe_subtype, ← hzdef]
    rfl
  simp_rw [h1]
  conv_rhs => rw [← hw, ← DirectSum.sum_univ_of z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [DirectSum.coeLinearMap_of]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
