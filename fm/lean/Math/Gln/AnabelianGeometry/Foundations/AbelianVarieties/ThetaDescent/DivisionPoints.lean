import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.TorsionFinite

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem thetaFunctionSecondStatement_of : C0 → Dv := by
  intro hC p K k Ω _ _ _ _ _ _ _ hp hU h T hT m hm
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC p K k Ω hp hU).1
  refine ⟨?_, PadicSections.G.DivisionPointConjugates.finite_torsionQuotient hT hm _ hL,
    fun A hA => PadicSections.G.PointFieldGenericSum.tors_le hT hm hA _ hL.1⟩
  intro X
  obtain ⟨Z, hZ⟩ := hT.o6c _ hL
  have hmZ := PadicSections.G.GenericPointMultiples.gen_nsmul hT hm hZ
  obtain ⟨s, -, hs, -⟩ := (hT.o6d _ hL (m • Z) hmZ).2 X
  exact ⟨T.red s Z, by rw [← map_nsmul]; exact hs⟩

end PadicSections.G.ThetaVarieties
