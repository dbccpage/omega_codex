import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.CompositeSpecialization

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace RegularFunctionClosure

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem regular_of_locally_mul (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (d g : T.M → Ω)
    (H : ∀ F : Finset T.M, ∃ d1 g1 g2 : T.M → Ω, T.IsRationalPeriodicFunction L d1 g1 ∧ T.IsRationalPeriodicFunction L d g2 ∧
      ∀ X ∈ F, (d X ≠ 0 → d1 X ≠ 0) ∧ g X = g1 X * g2 X) : T.IsRationalPeriodicFunction L d g := by
  refine ⟨fun X hX => ⟨?_, fun y hy => ?_, fun σ hσ => ?_⟩, fun s X hs hd => ?_⟩
  · obtain ⟨d1, g1, g2, r1, r2, hF⟩ := H {X}
    obtain ⟨h1, e⟩ := hF X (by simp)
    rw [e]
    exact IntermediateField.mul_mem _ ((r1.1 X (h1 hX)).1) ((r2.1 X hX).1)
  · obtain ⟨d1, g1, g2, r1, r2, hF⟩ := H {X, X + y}
    obtain ⟨h1, e⟩ := hF X (by simp)
    obtain ⟨-, e'⟩ := hF (X + y) (by simp)
    rw [e, e', (r1.1 X (h1 hX)).2.1 y hy, (r2.1 X hX).2.1 y hy]
  · obtain ⟨d1, g1, g2, r1, r2, hF⟩ := H {X, σ • X}
    obtain ⟨h1, e⟩ := hF X (by simp)
    obtain ⟨-, e'⟩ := hF (σ • X) (by simp)
    rw [e, e', (r1.1 X (h1 hX)).2.2 σ hσ, (r2.1 X hX).2.2 σ hσ, map_mul]
  · obtain ⟨d1, g1, g2, r1, r2, hF⟩ := H {X, T.red s X}
    obtain ⟨-, e⟩ := hF X (by simp)
    obtain ⟨h1', e'⟩ := hF (T.red s X) (by simp)
    rw [e, e']
    exact SpecializationComposition.to_mul s (r1.2 s X hs (h1' hd)) (r2.2 s X hs hd)

theorem regular_const₂ (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (d : T.M → Ω) (c : Ω) (hc : c ∈ L) :
    T.IsRationalPeriodicFunction L d (fun _ => c) := by
  refine ⟨fun X _ => ⟨(le_sup_left : L ≤ L ⊔ T.fl X) hc, fun _ _ => rfl, fun σ hσ => (hσ c hc).symm⟩,
    fun s X hs _ => hs c hc⟩

theorem regular_mono_field (T : ThetaVarietyData K Ω) {L L' : IntermediateField K Ω} (hLL : L ≤ L') {d g : T.M → Ω}
    (r : T.IsRationalPeriodicFunction L d g) : T.IsRationalPeriodicFunction L' d g := by
  refine ⟨fun X hX => ⟨(sup_le_sup_right hLL _) (r.1 X hX).1, (r.1 X hX).2.1,
    fun σ hσ => (r.1 X hX).2.2 σ (fun c hc => hσ c (hLL hc))⟩,
    fun s X hs hd => r.2 s X (fun c hc => hs c (hLL hc)) hd⟩

theorem regular_mul₂ (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) {d g g' : T.M → Ω} (r : T.IsRationalPeriodicFunction L d g)
    (r' : T.IsRationalPeriodicFunction L d g') : T.IsRationalPeriodicFunction L d (fun X => g X * g' X) := by
  refine ⟨fun X hX => ⟨IntermediateField.mul_mem _ (r.1 X hX).1 (r'.1 X hX).1, fun y hy => ?_,
    fun σ hσ => ?_⟩, fun s X hs hd => SpecializationComposition.to_mul s (r.2 s X hs hd) (r'.2 s X hs hd)⟩
  · simp only [(r.1 X hX).2.1 y hy, (r'.1 X hX).2.1 y hy]
  · simp only [(r.1 X hX).2.2 σ hσ, (r'.1 X hX).2.2 σ hσ, map_mul]

end RegularFunctionClosure

end PadicSections.G.ThetaVarieties
