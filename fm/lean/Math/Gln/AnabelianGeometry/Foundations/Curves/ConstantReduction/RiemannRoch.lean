import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem inL_of_mem_riemannRochSpace₂ {k L : Type} [Field k] [Field L] [Algebra k L] (D : HDiv k L) (f : L)
    (hf : f ∈ LSp D) : InL D f := by
  induction hf using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => intro V t _; simp
  | add a b _ _ ha hb =>
    intro V t ht
    exact (Valuation.map_add _ _ _).trans (max_le (ha V t ht) (hb V t ht))
  | smul c a _ ha =>
    intro V t ht
    rw [Algebra.smul_def, map_mul]
    calc V.1.valuation (algebraMap k L c) * V.1.valuation a ≤ 1 * V.1.valuation a := by
          gcongr; exact (V.1.valuation_le_one_iff _).2 (V.2.1 c)
      _ = V.1.valuation a := one_mul _
      _ ≤ _ := ha V t ht

theorem exists_genus_riemannRoch_large_degree (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hL : IsFunField k L) : ∃ g : ℕ, ∀ D : HDiv k L, 2 * (g : ℤ) - 1 ≤ D.deg →
      FiniteDimensional k (LSp D) ∧ (Module.finrank k (LSp D) : ℤ) = D.deg + 1 - g := by
  obtain ⟨inst, hT, hfd⟩ := PadicSections.K.ClTorA_setup hL
  letI := inst
  haveI := hT
  haveI := hfd
  have hdeg : ∀ V : HPlace k L, V.deg = 1 := PadicSections.V.CPDeg1_main k L hL
  obtain ⟨g, hg, hrr⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.rrs k L
  refine ⟨g, fun D hD => ⟨?_, ?_⟩⟩
  · rw [lSp_eq_span_riemannRochSpace]
    exact AbsoluteGrothendieck.ClassGroupPTorsion.C.finiteDimensional_riemannRochSpace₃ D
  · rw [lSp_eq_span_riemannRochSpace, CPBase_deg hdeg]
    rw [CPBase_deg hdeg] at hD
    exact hrr D hD

theorem exists_function_separating_places₂ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hL : IsFunField k L) (Q0 W W0 : HPlace k L) (h1 : W ≠ Q0) (h2 : W0 ≠ Q0) (h3 : W0 ≠ W) :
    ∃ u : L, (∀ V : HPlace k L, V ≠ Q0 → u ∈ V.1) ∧ W.1.valuation u < 1 ∧
      ¬ W0.1.valuation u < 1 := by
  classical
  obtain ⟨inst, hT, hfd⟩ := PadicSections.K.ClTorA_setup hL
  letI := inst
  haveI := hT
  haveI := hfd
  have hdeg : ∀ V : HPlace k L, V.deg = 1 := PadicSections.V.CPDeg1_main k L hL
  obtain ⟨g, hrr⟩ := exists_genus_riemannRoch_large_degree k L hL
  have hds : ∀ (V : HPlace k L) (m : ℤ), HDiv.deg (Finsupp.single V m : HDiv k L) = m := by
    intro V m
    simp only [HDiv.deg]
    rw [Finsupp.sum_single_index (by simp), hdeg V]; simp
  have hsub : ∀ D E : HDiv k L, HDiv.deg (D - E) = HDiv.deg D - HDiv.deg E := fun D E => map_sub (degHom k L) D E
  set n : ℤ := 2 * (g : ℤ) + 2
  set D1 : HDiv k L := Finsupp.single Q0 n - Finsupp.single W 1
  set D2 : HDiv k L := D1 - Finsupp.single W0 1
  have hD1 : D1.deg = n - 1 := by rw [hsub, hds, hds]
  have hD2 : D2.deg = n - 2 := by rw [hsub, hD1, hds]; ring
  obtain ⟨hf1, hr1⟩ := hrr D1 (by rw [hD1]; omega)
  obtain ⟨hf2, hr2⟩ := hrr D2 (by rw [hD2]; omega)
  have hnle : ¬ LSp D1 ≤ LSp D2 := by
    intro hle
    have := Submodule.finrank_mono hle
    have : (Module.finrank k (LSp D1) : ℤ) ≤ Module.finrank k (LSp D2) := by exact_mod_cast this
    rw [hr1, hr2, hD1, hD2] at this
    omega
  obtain ⟨u, hu1, hu2⟩ := SetLike.not_le_iff_exists.1 hnle
  have hI := inL_of_mem_riemannRochSpace₂ D1 u hu1
  have hD1V : ∀ V : HPlace k L, V ≠ Q0 → V ≠ W → D1 V = 0 := by
    intro V hQ hW
    simp [D1, Finsupp.single_eq_of_ne hQ, Finsupp.single_eq_of_ne hW]
  have hD1W : D1 W = -1 := by
    simp [D1, Finsupp.single_eq_of_ne h1]
  refine ⟨u, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨t, ht⟩ := CPBase_unif V
    have hb := hI V t ht
    rw [← V.1.valuation_le_one_iff]
    by_cases hVW : V = W
    · subst hVW
      rw [hD1W, neg_neg, zpow_one] at hb
      exact hb.trans ht.1.le
    · rw [hD1V V hV hVW, neg_zero, zpow_zero] at hb
      exact hb
  · obtain ⟨t, ht⟩ := CPBase_unif W
    have hb := hI W t ht
    rw [hD1W, neg_neg, zpow_one] at hb
    exact lt_of_le_of_lt hb ht.1
  · intro hv
    apply hu2
    refine Submodule.subset_span (fun V t ht => ?_)
    by_cases hV : V = W0
    · subst hV
      have : D2 V = -1 := by
        simp [D2, D1, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3]
      rw [this, neg_neg, zpow_one]
      exact ht.2 u hv
    · have : D2 V = D1 V := by
        simp [D2, Finsupp.single_eq_of_ne hV]
      rw [this]; exact hI V t ht

end G
end PadicSections
