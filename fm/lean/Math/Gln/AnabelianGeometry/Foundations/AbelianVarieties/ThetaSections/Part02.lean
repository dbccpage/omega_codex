import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaVarietyData

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)

theorem specializesTo_mul₄ {s : Sp Ω} {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') :
    s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨ha', rfl⟩ := h'
  exact ⟨mul_mem ha ha', by rw [← map_mul]; rfl⟩

theorem specializesTo_add₂ {s : Sp Ω} {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') :
    s.SpecializesTo₂ (a + a') (b + b') := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨ha', rfl⟩ := h'
  exact ⟨add_mem ha ha', by rw [← map_add]; rfl⟩

theorem specializesTo_zero₂ (s : Sp Ω) : s.SpecializesTo₂ 0 0 := ⟨s.w.zero_mem, by
  have : (⟨0, s.w.zero_mem⟩ : s.w) = 0 := rfl
  rw [this, map_zero]⟩

theorem specializesTo_inv₂ {s : Sp Ω} {a b : Ω} (h : s.SpecializesTo₂ a b) (hb : b ≠ 0) : s.SpecializesTo₂ a⁻¹ b⁻¹ := by
  obtain ⟨ha, rfl⟩ := h
  have := s.loc
  have hu : IsUnit (⟨a, ha⟩ : s.w) := IsUnit.of_map s.ρ _ (isUnit_iff_ne_zero.2 hb)
  obtain ⟨u, hu⟩ := hu
  have key : ((u⁻¹ : s.wˣ) : s.w) * (u : s.w) = 1 := u.inv_mul
  have hua : ((u : s.w) : Ω) = a := by rw [hu]
  have e1 : a⁻¹ = (((u⁻¹ : s.wˣ) : s.w) : Ω) := by
    rw [← hua]
    symm
    apply eq_inv_of_mul_eq_one_left
    have := congrArg Subtype.val key
    exact_mod_cast this
  have e2 : ∀ h' : a⁻¹ ∈ s.w, (⟨a⁻¹, h'⟩ : s.w) = ((u⁻¹ : s.wˣ) : s.w) := fun h' => Subtype.ext e1
  refine ⟨by rw [e1]; exact ((u⁻¹ : s.wˣ) : s.w).2, ?_⟩
  rw [e2]
  have h3 : s.ρ ((u⁻¹ : s.wˣ) : s.w) * s.ρ (u : s.w) = 1 := by rw [← map_mul, key, map_one]
  rw [hu] at h3
  exact eq_inv_of_mul_eq_one_left h3

theorem specializesTo_div₂ {s : Sp Ω} {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') (hb : b' ≠ 0) :
    s.SpecializesTo₂ (a / a') (b / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact specializesTo_mul₄ h (specializesTo_inv₂ h' hb)

theorem isRationalPeriodicFunction_of_locally {L : IntermediateField K Ω} {d g : T.M → Ω}
    (H : ∀ F : Finset T.M, ∃ d' g' : T.M → Ω, T.IsRationalPeriodicFunction L d' g' ∧
      ∀ X ∈ F, g X = g' X ∧ (d X ≠ 0 → d' X ≠ 0)) :
    T.IsRationalPeriodicFunction L d g := by
  refine ⟨fun X hX => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨d', g', hR, hF⟩ := H {X}
    obtain ⟨e1, e2⟩ := hF X (by simp)
    rw [e1]; exact (hR.1 X (e2 hX)).1
  · intro y hy
    obtain ⟨d', g', hR, hF⟩ := H {X, X + y}
    obtain ⟨e1, e2⟩ := hF X (by simp)
    rw [e1, (hF (X + y) (by simp)).1]; exact (hR.1 X (e2 hX)).2.1 y hy
  · intro σ hσ
    obtain ⟨d', g', hR, hF⟩ := H {X, σ • X}
    obtain ⟨e1, e2⟩ := hF X (by simp)
    rw [e1, (hF (σ • X) (by simp)).1]; exact (hR.1 X (e2 hX)).2.2 σ hσ
  · intro s X hs hX
    obtain ⟨d', g', hR, hF⟩ := H {X, T.red s X}
    rw [(hF X (by simp)).1, (hF (T.red s X) (by simp)).1]
    exact hR.2 s X hs ((hF _ (by simp)).2 hX)

theorem isRationalPeriodicFunction_congr {L : IntermediateField K Ω} {d g d' g' : T.M → Ω} (hR : T.IsRationalPeriodicFunction L d g)
    (hd : ∀ X, d' X ≠ 0 → d X ≠ 0) (hg : ∀ X, g X = g' X) : T.IsRationalPeriodicFunction L d' g' := by
  have : g = g' := funext hg
  subst this
  exact ⟨fun X hX => hR.1 X (hd X hX), fun s X hs hX => hR.2 s X hs (hd _ hX)⟩

theorem isRationalPeriodicFunction_mul {L : IntermediateField K Ω} {d1 g1 d2 g2 : T.M → Ω} (h1 : T.IsRationalPeriodicFunction L d1 g1)
    (h2 : T.IsRationalPeriodicFunction L d2 g2) : T.IsRationalPeriodicFunction L (fun X => d1 X * d2 X) (fun X => g1 X * g2 X) := by
  refine ⟨fun X hX => ?_, fun s X hs hX => ?_⟩
  · have hX1 : d1 X ≠ 0 := left_ne_zero_of_mul hX
    have hX2 : d2 X ≠ 0 := right_ne_zero_of_mul hX
    obtain ⟨a1, b1, c1⟩ := h1.1 X hX1
    obtain ⟨a2, b2, c2⟩ := h2.1 X hX2
    exact ⟨mul_mem a1 a2, fun y hy => by simp only [b1 y hy, b2 y hy],
      fun σ hσ => by simp only [c1 σ hσ, c2 σ hσ, map_mul]⟩
  · exact specializesTo_mul₄ (h1.2 s X hs (left_ne_zero_of_mul hX))
      (h2.2 s X hs (right_ne_zero_of_mul hX))

theorem isRationalPeriodicFunction_div {L : IntermediateField K Ω} {d1 g1 d2 g2 : T.M → Ω} (h1 : T.IsRationalPeriodicFunction L d1 g1)
    (h2 : T.IsRationalPeriodicFunction L d2 g2) : T.IsRationalPeriodicFunction L (fun X => d1 X * d2 X * g2 X) (fun X => g1 X / g2 X) := by
  refine ⟨fun X hX => ?_, fun s X hs hX => ?_⟩
  · have hX12 : d1 X * d2 X ≠ 0 := left_ne_zero_of_mul hX
    have hX1 : d1 X ≠ 0 := left_ne_zero_of_mul hX12
    have hX2 : d2 X ≠ 0 := right_ne_zero_of_mul hX12
    obtain ⟨a1, b1, c1⟩ := h1.1 X hX1
    obtain ⟨a2, b2, c2⟩ := h2.1 X hX2
    exact ⟨div_mem a1 a2, fun y hy => by simp only [b1 y hy, b2 y hy],
      fun σ hσ => by simp only [c1 σ hσ, c2 σ hσ, map_div₀]⟩
  · have hX12 : d1 (T.red s X) * d2 (T.red s X) ≠ 0 := left_ne_zero_of_mul hX
    exact specializesTo_div₂ (h1.2 s X hs (left_ne_zero_of_mul hX12))
      (h2.2 s X hs (right_ne_zero_of_mul hX12)) (right_ne_zero_of_mul hX)

theorem isRationalPeriodicFunction_add {L : IntermediateField K Ω} {d g1 g2 : T.M → Ω} (h1 : T.IsRationalPeriodicFunction L d g1)
    (h2 : T.IsRationalPeriodicFunction L d g2) : T.IsRationalPeriodicFunction L d (fun X => g1 X + g2 X) := by
  refine ⟨fun X hX => ?_, fun s X hs hX => ?_⟩
  · obtain ⟨a1, b1, c1⟩ := h1.1 X hX
    obtain ⟨a2, b2, c2⟩ := h2.1 X hX
    exact ⟨add_mem a1 a2, fun y hy => by simp only [b1 y hy, b2 y hy],
      fun σ hσ => by simp only [c1 σ hσ, c2 σ hσ, map_add]⟩
  · exact specializesTo_add₂ (h1.2 s X hs hX) (h2.2 s X hs hX)

theorem isRationalPeriodicFunction_zero (L : IntermediateField K Ω) (d : T.M → Ω) : T.IsRationalPeriodicFunction L d (fun _ => 0) :=
  ⟨fun X _ => ⟨zero_mem _, fun _ _ => rfl, fun σ _ => by simp⟩,
    fun s _ _ _ => specializesTo_zero₂ s⟩

theorem isRationalPeriodicFunction_const_mul {L : IntermediateField K Ω} {d g : T.M → Ω} (c : Ω) (hc : c ∈ L)
    (h1 : T.IsRationalPeriodicFunction L d g) : T.IsRationalPeriodicFunction L d (fun X => c * g X) := by
  refine ⟨fun X hX => ?_, fun s X hs hX => ?_⟩
  · obtain ⟨a1, b1, c1⟩ := h1.1 X hX
    exact ⟨mul_mem ((le_sup_left : L ≤ L ⊔ T.fl X) hc) a1, fun y hy => by simp only [b1 y hy],
      fun σ hσ => by simp only [c1 σ hσ, map_mul, hσ c hc]⟩
  · exact specializesTo_mul₄ (hs c hc) (h1.2 s X hs hX)

theorem isRationalPeriodicFunction_mono {L L' : IntermediateField K Ω} (hLL : L ≤ L') {d g : T.M → Ω}
    (h1 : T.IsRationalPeriodicFunction L d g) : T.IsRationalPeriodicFunction L' d g := by
  refine ⟨fun X hX => ?_, fun s X hs hX => ?_⟩
  · obtain ⟨a1, b1, c1⟩ := h1.1 X hX
    exact ⟨(sup_le_sup_right hLL _) a1, b1, fun σ hσ => c1 σ (fun c hc => hσ c (hLL hc))⟩
  · exact h1.2 s X (fun c hc => hs c (hLL hc)) hX

theorem fixed_mono_intermediateField {L L' : IntermediateField K Ω} (hLL : L ≤ L') {X : T.M}
    (hX : T.IsFixedOverSubfield L X) : T.IsFixedOverSubfield L' X := fun σ hσ => hX σ (fun c hc => hσ c (hLL hc))

theorem fixed_add_intermediateField {L : IntermediateField K Ω} {X Y : T.M} (hX : T.IsFixedOverSubfield L X)
    (hY : T.IsFixedOverSubfield L Y) : T.IsFixedOverSubfield L (X + Y) := fun σ hσ => by rw [smul_add, hX σ hσ, hY σ hσ]

theorem fixed_sub_intermediateField {L : IntermediateField K Ω} {X Y : T.M} (hX : T.IsFixedOverSubfield L X)
    (hY : T.IsFixedOverSubfield L Y) : T.IsFixedOverSubfield L (X - Y) := fun σ hσ => by rw [smul_sub, hX σ hσ, hY σ hσ]

theorem fixed_neg_intermediateField {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X) :
    T.IsFixedOverSubfield L (-X) := fun σ hσ => by rw [smul_neg, hX σ hσ]

theorem fixed_zero_intermediateField (L : IntermediateField K Ω) : T.IsFixedOverSubfield L (0 : T.M) := fun σ _ => smul_zero σ

theorem fixed_zsmul_intermediateField {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X) (n : ℤ) :
    T.IsFixedOverSubfield L (n • X) := fun σ hσ => by rw [smul_comm, hX σ hσ]

end ThetaVarietyData

end PadicSections.G.ThetaVarieties
