import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRochDuality.Defs

universe u

namespace PadicSections
namespace K

open B

theorem exists_maximal_divisor_linear_form (hM : MemOrderBoundedSubmodules.{u}) (hT : OrderBoundedSumTopOfLargeDegree.{u}) (hD : CodimEqIndexOfSpeciality.{u})
    (hX : OrderBoundedSumMaxEqSup.{u}) : ExistsMaximalDivisorOfForm.{u} := by
  classical
  intro hB hR k F _ _ _ _ hF P0
  obtain ⟨⟨g, hg⟩, -, -, -, -, hdeg1, -⟩ := hB k F hF
  have hdegE : ∀ E : HDiv k F, E.deg = ∑ W ∈ E.support, E W := by
    intro E
    simp [HDiv.deg, Finsupp.sum, hdeg1]
  have hdegsub : ∀ A B : HDiv k F, (A - B).deg = A.deg - B.deg := by
    intro A B
    unfold HDiv.deg
    exact Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)
  have hbound : ∀ D : HDiv k F, OrderBoundedSumSubmodule P0 D ≠ ⊤ → D.deg ≤ 2 * (g : ℤ) - 2 := by
    intro D h
    by_contra hc
    exact h (hT hB hR k F hF g hg P0 D (by omega))
  have hex : OrderBoundedSumSubmodule P0 (Finsupp.single P0 (-2)) ≠ ⊤ := by
    intro htop
    obtain ⟨-, hdim⟩ := hD hB hR k F hF g hg P0 (Finsupp.single P0 (-2))
    have h0 : Module.finrank k (F ⧸ OrderBoundedSumSubmodule P0 (Finsupp.single P0 (-2))) = 0 := by
      rw [htop]
      exact Module.finrank_zero_of_subsingleton
    have hd : HDiv.deg (Finsupp.single P0 (-2) : HDiv k F) = -2 := by
      rw [HDiv.deg, Finsupp.sum_single_index (by simp), hdeg1]
      norm_num
    unfold IndexOfSpeciality at hdim
    rw [h0, hd] at hdim
    omega
  obtain ⟨m, ⟨K, hK, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : HDiv k F, OrderBoundedSumSubmodule P0 D ≠ ⊤ ∧ D.deg = z)
    ⟨2 * (g : ℤ) - 2, fun z ⟨D, hD', hz⟩ => hz ▸ hbound D hD'⟩
    ⟨_, _, hex, rfl⟩
  have hOm : OrderBoundedSumAnnihilator P0 K ≠ ⊥ := by
    unfold OrderBoundedSumAnnihilator
    rw [Ne, Submodule.dualAnnihilator_eq_bot_iff]
    exact hK
  obtain ⟨ω, hω, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hOm
  refine ⟨K, ω, hω0, hω, fun D hωD => ?_⟩
  have hsup : ω ∈ OrderBoundedSumAnnihilator P0 (K ⊔ D) := by
    unfold OrderBoundedSumAnnihilator at *
    rw [hX hB hR k F hF P0 K D, Submodule.dualAnnihilator_sup_eq]
    exact ⟨hω, hωD⟩
  have hTs : OrderBoundedSumSubmodule P0 (K ⊔ D) ≠ ⊤ := by
    intro htop
    unfold OrderBoundedSumAnnihilator at hsup
    rw [htop, Submodule.dualAnnihilator_top] at hsup
    exact hω0 ((Submodule.mem_bot k).1 hsup)
  have hle : (K ⊔ D).deg ≤ K.deg := hmax _ ⟨_, hTs, rfl⟩
  set E : HDiv k F := K ⊔ D - K with hEdef
  have hEnn : ∀ V, 0 ≤ E V := by
    intro V
    simp only [hEdef, Finsupp.coe_sub, Pi.sub_apply, Finsupp.sup_apply]
    have := le_sup_left (a := K V) (b := D V)
    omega
  have hEdeg : E.deg ≤ 0 := by
    rw [hEdef, hdegsub]
    omega
  have hE0 : E = 0 := by
    ext V
    by_contra hV
    have hmem : V ∈ E.support := Finsupp.mem_support_iff.mpr hV
    have h1 : E V ≤ ∑ W ∈ E.support, E W := Finset.single_le_sum (fun W _ => hEnn W) hmem
    have h2 : 0 < E V := lt_of_le_of_ne (hEnn V) (Ne.symm hV)
    rw [← hdegE] at h1
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hV
    omega
  have hKD : K ⊔ D = K := sub_eq_zero.mp (hEdef ▸ hE0)
  exact le_sup_right.trans (le_of_eq hKD)

end K
end PadicSections
