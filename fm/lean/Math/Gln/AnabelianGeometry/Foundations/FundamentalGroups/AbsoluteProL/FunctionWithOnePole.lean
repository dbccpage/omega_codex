import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem absPowerPole_exists (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (P : HPlace k F) :
    ∃ f : F, f ∉ P.1 ∧ ∀ V : HPlace k F, f ∉ V.1 → V = P := by
  classical
  obtain ⟨⟨g, hg⟩, hU, -, hL0, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  set D : HDiv k F := Finsupp.single P ((g : ℤ) + 1) with hD
  have hDdeg : D.deg = (g : ℤ) + 1 := by
    rw [hD, HDiv.deg, Finsupp.sum_single_index (by simp), hdeg P]
    simp
  have h1 := (hg.1 D).2
  have hfinD := (hg.1 D).1
  have hfin0 := (hg.1 0).1
  have hnle : ¬ (LSp D ≤ LSp (0 : HDiv k F)) := by
    intro hle
    have h2 := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hfD, hf0⟩ : ∃ f, InL D f ∧ f ∉ LSp (0 : HDiv k F) := by
    by_contra hcon
    push Not at hcon
    exact hnle (Submodule.span_le.2 fun f hf => hcon f hf)
  have hnot0 : ¬ InL (0 : HDiv k F) f := fun h => hf0 (Submodule.subset_span h)
  have hmem : ∀ V : HPlace k F, V ≠ P → f ∈ V.1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hU V
    have h3 := hfD V t ht
    have hDV : D V = 0 := by rw [hD]; exact Finsupp.single_eq_of_ne hV
    rw [hDV, neg_zero, zpow_zero] at h3
    exact (V.1.valuation_le_one_iff f).1 h3
  have hex : ∃ V : HPlace k F, f ∉ V.1 := by
    by_contra hcon
    push Not at hcon
    apply hnot0
    intro V t _
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff f).2 (hcon V)
  obtain ⟨V0, hV0⟩ := hex
  have hV0P : V0 = P := by
    by_contra h
    exact hV0 (hmem V0 h)
  exact ⟨f, hV0P ▸ hV0, fun V hV => by
    by_contra h
    exact hV (hmem V h)⟩

end G
end PadicSections

end
