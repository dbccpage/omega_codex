import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Steps

namespace GeneralLinearForms.Link.BettiHodgeNumbers
open GaussianVarieties

theorem hodge_of (h1 : ∀ n, KahlerHodge.ExteriorInnerProductProperties n) (h2 : ∀ n, KahlerHodge.St_top n) (h3 : KahlerHodge.St_local) (h4 : KahlerHodge.St_ops) (h5 : KahlerHodge.St_volume) (h6 : KahlerHodge.St_adjoint) (h7 : KahlerHodge.St_packets) (h8 : KahlerHodge.St_frame)
    (h9 : KahlerHodge.St_fredholm) (h10 : KahlerHodge.St_harmonic) (h11 : KahlerHodge.St_hodge) (h12 : KahlerHodge.St_patch) (h13 : KahlerHodge.ExistsUnitaryFrameReading) (h14 : KahlerHodge.St_kahler) (h15 : KahlerHodge.St_end) (P : Factor) :
    KahlerHodge.Patched P ∧ KahlerHodge.HodgeTheorem P :=
  ⟨h12 P, h15 (fun n => ⟨h1 n, h2 n⟩) (h11 h3 h4 h5 h6 h7 h8 h9 h10) h12 h13 h14 P⟩

theorem betti_of (H : ∀ P, KahlerHodge.Patched P ∧ KahlerHodge.HodgeTheorem P) (h1 : DeRham.St_forms) (h2 : DeRham.St_dim) (h3 : DeRham.St_slot) (h4 : St_points) (h5 : ∀ [Ground], St_cls)
    (h6 : ∀ [Ground], St_iso) (h7 : ∀ [Ground], St_comp) (h8 : SettingExists) (h9 : ∀ [Ground] (s : Scene), s.St_labels) (h10 : St_rep) (h11 : ∀ [Ground] (s : Scene), s.PlaceMatchingStatement)
    (h12 : St_end) : VarietiesBetti ∧ JoinVarietiesHodge := by
  obtain ⟨_, ⟨s⟩⟩ := h8 ⟨h5, h6⟩ H h4
  exact (h12 h1 s (h9 s) (h10 h1 h2 h3 s h7)).imp_right (· (h11 s))

end GeneralLinearForms.Link.BettiHodgeNumbers
