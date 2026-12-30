import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.OneStepDown

noncomputable section

namespace PadicSections
namespace K
namespace RiemannRochCodimOne

open RiemannRochSubspace₂

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem sub_single_self (E : PadicSections.B.HDiv K F) (V : PadicSections.B.HPlace K F) :
    -((E - Finsupp.single V 1 : PadicSections.B.HDiv K F) V) = -(E V) + 1 := by
  rw [Finsupp.sub_apply, Finsupp.single_eq_same]; ring

theorem sub_single_ne (E : PadicSections.B.HDiv K F) {V V' : PadicSections.B.HPlace K F} (h : V' ≠ V) :
    (E - Finsupp.single V 1 : PadicSections.B.HDiv K F) V' = E V' := by
  rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne h, sub_zero]

theorem codim1 (V : PadicSections.B.HPlace K F) (hV : V.deg = 1) (E : PadicSections.B.HDiv K F) (W : Submodule K F)
    (hfin : FiniteDimensional K W) (hW : W ≤ RiemannRochSpace₃ E) :
    Module.finrank K W ≤ Module.finrank K (W ⊓ RiemannRochSpace₃ (E - Finsupp.single V 1) : Submodule K F) + 1 := by
  by_cases hc : W ≤ RiemannRochSpace₃ (E - Finsupp.single V 1)
  · rw [inf_eq_left.2 hc]; omega
  · obtain ⟨h0, h0W, h0n⟩ := SetLike.not_le_iff_exists.1 hc
    have hex : ∃ t, PadicSections.B.IsUnif V t ∧
        ¬ V.1.valuation h0 ≤ V.1.valuation t ^ (-(E V) + 1) := by
      by_contra hne
      push Not at hne
      apply h0n
      intro V' t' ht'
      by_cases hVV : V' = V
      · subst hVV
        rw [sub_single_self]; exact hne t' ht'
      · rw [sub_single_ne E hVV]; exact hW h0W V' t' ht'
    obtain ⟨t, ht, hlt⟩ := hex
    set L : Submodule K F := W ⊓ RiemannRochSpace₃ (E - Finsupp.single V 1) with hL
    have key : W ≤ L ⊔ K ∙ h0 := by
      intro h hh
      have hlt' : ¬ V.1.valuation h0 ≤ V.1.valuation t ^ (-(E V) + 1) := hlt
      obtain ⟨c, hc⟩ := RiemannRochStepDown.step V hV ht (-(E V)) (hW hh V t ht) (hW h0W V t ht) hlt'
      have hm : h - algebraMap K F c * h0 ∈ L := by
        refine ⟨W.sub_mem hh (by rw [← Algebra.smul_def]; exact W.smul_mem c h0W), ?_⟩
        intro V' t' ht'
        by_cases hVV : V' = V
        · subst hVV
          rw [sub_single_self, ← unif_val_eq V' ht ht']; exact hc
        · rw [sub_single_ne E hVV]
          exact (RiemannRochSpace₃ E).sub_mem (hW hh) (by rw [← Algebra.smul_def]; exact (RiemannRochSpace₃ E).smul_mem c (hW h0W)) V' t' ht'
      have e : h = (h - algebraMap K F c * h0) + c • h0 := by rw [Algebra.smul_def]; ring
      rw [e]
      exact Submodule.add_mem_sup hm (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self h0))
    have hLf : FiniteDimensional K L := Submodule.finiteDimensional_inf_left _ _
    have h1 : Module.finrank K W ≤ Module.finrank K (L ⊔ K ∙ h0 : Submodule K F) :=
      Submodule.finrank_mono key
    have h2 := Submodule.finrank_add_le_finrank_add_finrank L (K ∙ h0)
    have h3 : Module.finrank K (K ∙ h0) ≤ 1 := by
      by_cases h00 : h0 = 0
      · rw [h00, Submodule.span_singleton_eq_bot.2 rfl, finrank_bot]; omega
      · rw [finrank_span_singleton h00]
    omega

end RiemannRochCodimOne
end K
end PadicSections

end
