import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sectionRatiosReduce_holds (hS0b : S0b) (hC0 : C0) : SectionRatiosReduce := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT n A ι f hn hA hf hnz s X j hs hjX hjw
  obtain ⟨hk0, -, -, -⟩ := hC0 p K k Ω hp hU
  have hb := fun i => hS0b p K k Ω hp hU h T hT (k0 K k Ω) hk0 n A (f i) hn hA (hf i)
  obtain ⟨i, hi⟩ := hnz (T.red s X)
  have hiX : f i X ≠ 0 := fun h0 => hi ((hb i).2.2.1 s X hs h0)
  have hT1 : s.SpecializesTo₂ (f j X / f i X) (f j (T.red s X) / f i (T.red s X)) := by
    have := ((hb j).2.2.2 (f i) (hf i)).2 s X hs hi
    simpa [Pi.div_apply] using this
  have hjZ : f j (T.red s X) ≠ 0 := by
    obtain ⟨hmem, hρ⟩ := hT1
    have hu : (⟨f i X / f j X, hjw i⟩ : s.w) * ⟨f j X / f i X, hmem⟩ = 1 := by
      apply Subtype.ext
      show f i X / f j X * (f j X / f i X) = 1
      field_simp
    have hunit : IsUnit (⟨f j X / f i X, hmem⟩ : s.w) := ⟨⟨_, _, (mul_comm _ _).trans hu, hu⟩, rfl⟩
    have h2 := (hunit.map s.ρ).ne_zero
    rw [hρ] at h2
    intro h0
    exact h2 (by rw [h0, zero_div])
  refine ⟨hjZ, fun i' => ?_⟩
  have := ((hb i').2.2.2 (f j) (hf j)).2 s X hs hjZ
  simpa [Pi.div_apply] using this

end PadicSections.G.Mv
