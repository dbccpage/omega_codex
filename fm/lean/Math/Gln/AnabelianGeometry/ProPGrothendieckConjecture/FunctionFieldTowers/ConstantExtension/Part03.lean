import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part06

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
variable (k k' Q : Type) [Field k] [Field k'] [Group Q] [TopologicalSpace Q]

theorem constantExtension_ramification : ConstantExtensionRamification k k' Q := by
  intro ι K U _ _ _ _ J hX af bf hR hR' ha hb hinj he d
  refine ⟨fun P hd hP => ?_, fun O₁ O₂ P₁ P₂ h₁ h₂ => ⟨fun h => ?_, fun h z => ?_⟩⟩
  · refine ⟨⟨P.1.comap J, fun c => ?_, fun ht => hd (hinj ?_)⟩, rfl⟩
    · rw [ValuationSubring.mem_comap, hX.cst]; exact P.2.1 _
    · ext z
      have hz : J z ∈ P.1 := ValuationSubring.mem_comap.1 (ht ▸ ValuationSubring.mem_top z)
      obtain ⟨c, hc⟩ := hR' P _ hz
      have hc' := (valuation_map_lt_one_iff_of_comap_eq (bf d).toRingHom P.1 P.1 (by ext y; exact (hP y).symm) _).2 hc
      have e : J (af d z - z) = (bf d).toRingHom (J z - algebraMap k' U c) - (J z - algebraMap k' U c) := by
        simp [he, hb.1]
      have h0 := (valuation_map_lt_one_iff_of_comap_eq J _ _ ht (af d z - z)).1 (e ▸ Valuation.map_sub_lt _ hc' hc)
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at h0
      rw [map_one]
      exact sub_eq_zero.1 (h0.resolve_right fun h => h (ValuationSubring.mem_top _))
  · have hc : (P₂.1.comap (bf d).toRingHom).comap J = O₁.1 := by
      ext z
      rw [h z, ← h₂]
      simp [he]
    let P : Place k' U := ⟨P₂.1.comap (bf d).toRingHom, fun c => by simpa [hb.1] using P₂.2.1 c, fun ht => O₁.2.2 (by
      rw [← hc, ht]; ext; simp)⟩
    have e : P₁ = P := (constantExtension_existsUnique_place k k' ι K U J hX hR O₁).unique h₁ hc
    intro z
    rw [e]
    rfl
  · rw [← h₁, ← h₂, ValuationSubring.mem_comap, ValuationSubring.mem_comap, he]
    exact h _
end ProPGrothendieck
