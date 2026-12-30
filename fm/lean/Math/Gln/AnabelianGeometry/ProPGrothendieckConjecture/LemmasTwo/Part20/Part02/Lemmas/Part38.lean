import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part39

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
theorem xz_holds : GraphClassExtensionByZero := by
  intro p _ Y k G _ gd _ O A hA f cf f1
  obtain ⟨v, g, rfl⟩ := hA
  obtain ⟨l, cl, l1, l2⟩ := xz_gl gd O v g f cf f1
  refine ⟨l, cl, l1, fun B hB z hz => ?_⟩
  obtain ⟨⟨w, g', rfl⟩, ne⟩ := hB
  refine l2 w g' (fun e d hd hq => ne _ hq ?_) z hz.2
  subst e
  ext x
  simp only [Subgroup.mem_inf, xz_mem]
  have hO : (g' * d * g⁻¹)⁻¹ * x * (g' * d * g⁻¹) ∈ O.toSubgroup ↔ x ∈ O.toSubgroup := by
    rw [O.toSubgroup.mul_mem_cancel_right hq, O.toSubgroup.mul_mem_cancel_left (O.toSubgroup.inv_mem hq)]
  have hD : g⁻¹ * ((g' * d * g⁻¹)⁻¹ * x * (g' * d * g⁻¹)) * g ∈ G.D w ↔ g'⁻¹ * x * g' ∈ G.D w := by
    rw [show g⁻¹ * ((g' * d * g⁻¹)⁻¹ * x * (g' * d * g⁻¹)) * g = d⁻¹ * (g'⁻¹ * x * g') * d by group, (G.D w).mul_mem_cancel_right hd, (G.D w).mul_mem_cancel_left ((G.D w).inv_mem hd)]
  exact and_congr hO.symm hD.symm
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
