import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.DeterminantSpecialization

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem mapDomain_add_nsmul_EP_sub {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (W : C.Dv) (n N : ℤ) (P Q : Fin C.g → C.CurvePlace₂) (hW : ∀ V ∈ W.support, rp V = V)
    (hinf : rp C.inf = C.inf) :
    Finsupp.mapDomain rp (W + n • (C.PlaceSumDivisor₂ P - C.nInf C.g) - (C.nInf N - C.PlaceSumDivisor₂ Q)) =
      W + n • (C.PlaceSumDivisor₂ (fun j => rp (P j)) - C.nInf C.g) - (C.nInf N - C.PlaceSumDivisor₂ (fun j => rp (Q j))) := by
  have hn : ∀ M : ℤ, Finsupp.mapDomain rp (C.nInf M) = C.nInf M := by
    intro M
    unfold Cv.nInf
    rw [← Finsupp.mapDomain.addMonoidHom_apply, map_zsmul, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, hinf]
  rw [← Finsupp.mapDomain.addMonoidHom_apply]
  simp only [map_sub, map_add, map_zsmul, Finsupp.mapDomain.addMonoidHom_apply]
  rw [mapDomain_eq_self_of_support_fixed C rp W hW, hn, hn, mapDomain_EP_eq_EP_comp, mapDomain_EP_eq_EP_comp]

theorem eq_of_specializesTo {Ω : Type} [Field Ω] (s : Sp Ω) {a b b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a b') :
    b = b' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := h'
  rfl

end PadicSections.G.ThetaVarieties
