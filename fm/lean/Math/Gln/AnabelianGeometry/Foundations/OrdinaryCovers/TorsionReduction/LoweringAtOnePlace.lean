import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.TorsionReduction.RiemannRochSpaces

namespace PadicSections
namespace Z

open B

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem RTorsInjNS_B_step (hfin : ∀ D : B.HDiv K F, FiniteDimensional K (LSp D))
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : B.HDiv K F, IsDivOf K F f D)
    (hunif : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) (hdeg : ∀ V : HPlace K F, V.deg = 1)
    (S : Set (HPlace K F)) (hS : S.Infinite) (T : Finset (HPlace K F)) (E : B.HDiv K F)
    (hE : 0 < Module.finrank K (LSp E)) :
    ∃ W ∈ S, W ∉ T ∧
      Module.finrank K (LSp (E - Finsupp.single W 1)) + 1 = Module.finrank K (LSp E) := by
  classical
  have := hfin E
  obtain ⟨f, hfE, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 hE)
  obtain ⟨Df, hDf⟩ := hdiv f hf0
  obtain ⟨W, hWS, hWB⟩ := (hS.sdiff (T ∪ E.support ∪ Df.support).finite_toSet).nonempty
  have hWT : W ∉ T ∧ W ∉ E.support ∧ W ∉ Df.support := by
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hWB
    exact ⟨hWB.1.1, hWB.1.2, hWB.2⟩
  refine ⟨W, hWS, hWT.1, ?_⟩
  have hEW : E W = 0 := Finsupp.notMem_support_iff.1 hWT.2.1
  have hDW : Df W = 0 := Finsupp.notMem_support_iff.1 hWT.2.2
  have hle : LSp (E - Finsupp.single W 1) ≤ LSp E := by
    rw [riemannRochSpan_eq_riemannRochSubspace, riemannRochSpan_eq_riemannRochSubspace]
    apply PadicSections.K.RiemannRochSubspace₂.riemannRochSubspace_mono
    intro V
    simp only [Finsupp.sub_apply]
    have : (0 : ℤ) ≤ Finsupp.single W (1 : ℤ) V := by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    omega
  have hc := PadicSections.K.RiemannRochCodimOne.codim1 W (hdeg W) E (LSp E) (hfin E)
    (by rw [riemannRochSpan_eq_riemannRochSubspace])
  rw [← riemannRochSpan_eq_riemannRochSubspace, inf_eq_right.2 hle] at hc
  have hnot : f ∉ LSp (E - Finsupp.single W 1) := by
    rw [RTorsInjNS_A_mem]
    intro hin
    obtain ⟨t, ht⟩ := hunif W
    have h1 := hin W t ht
    have h2 := hDf W t ht
    rw [hDW, zpow_zero] at h2
    rw [h2, Finsupp.sub_apply, hEW, Finsupp.single_eq_same] at h1
    norm_num at h1
    exact absurd ht.1 (not_lt.2 h1)
  have hlt : LSp (E - Finsupp.single W 1) < LSp E :=
    lt_of_le_of_ne hle (fun h => hnot (h ▸ hfE))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

end Z
end PadicSections
