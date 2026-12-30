import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Defs
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Ihara
open Function SurfaceGroup
open PadicSections.GrothendieckTeichmullerTheory (Hat F2 fx fy ev zp lp act sg IsGrothendieckTeichmullerPair)

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P] {m : Completion (Multiplicative ℤ)} {f : Tripod} {φ : Aut Tripod}

theorem ev_first_generator (u v : P) : ev u v fx = u := (Hat.lift_of ..).trans (by simp)

theorem ev_second_generator (u v : P) : ev u v fy = v := (Hat.lift_of ..).trans (by simp)

theorem profinitePower_eq_power (u : P) : zp u m = power u m := rfl

theorem ev_word (u v : P) (w : Tripod) : ev u v (word fx fy w) = word u v w := by
  rw [map_word, ev_first_generator, ev_second_generator]

def toTripod : F2 →ₜ* Tripod := ev (η (c 0)) (η (c 1))

theorem toTripod_word : LeftInverse toTripod (word fx fy) := fun w => (ev_word ..).trans (word_self w)

theorem word_toTripod : LeftInverse (word fx fy) toTripod := by
  have : (((word fx fy).comp toTripod).1.comp Hat.of) = Hat.of := FreeGroup.ext_hom _ _ <|
    Fin.forall_fin_two.2 ⟨(congrArg (word fx fy) (ev_first_generator ..)).trans (word_x ..),
      (congrArg (word fx fy) (ev_second_generator ..)).trans (word_y ..)⟩
  exact congrFun (Hat.dense.equalizer ((word fx fy).comp toTripod).continuous continuous_id congr(⇑$this))

theorem act_eq (h : IsDrinfeldPair m f φ) : act m (word fx fy f) = word fx fy ∘ φ ∘ toTripod := by
  refine funext (word_toTripod.surjective.forall.2 fun w => ?_)
  rw [comp_apply, comp_apply, toTripod_word]
  conv_rhs => rw [← word_self w, map_word, map_word, h.apply_x, h.apply_y]
  simp only [map_mul, map_inv, sq, map_power, word_x, word_y]
  exact ev_word ..

theorem isGT (h : IsDrinfeldPair m f φ) : IsGrothendieckTeichmullerPair m (word fx fy f) where
  der := map_mem_closure (word fx fy).continuous h.commutator fun w hw =>
    map_derivedSeries_le_derivedSeries (word fx fy).1 1 ⟨w, hw, rfl⟩
  two := by simpa [ev_first_generator, ev_second_generator] using congr(word fx fy $h.twoCycle)
  three := by
    simpa [ev_first_generator, ev_second_generator, profinitePower_eq_power] using
      congr(word fx fy $(h.hexagon (η (c 0)) (η (c 1)) _ (mul_inv_cancel _)))
  five := by
    have relation {x y} (h : x * y⁻¹ ∈ PadicSections.GrothendieckTeichmullerTheory.artinBraidRelations 3) :=
      congrArg Hat.of (PresentedGroup.mk_eq_mk_of_mul_inv_mem h)
    have h₁ := relation ⟨0, 1, .inl ⟨rfl, rfl⟩⟩
    have h₂ := relation ⟨1, 2, .inl ⟨rfl, rfl⟩⟩
    have h₃ := relation ⟨0, 2, .inr ⟨by decide, rfl⟩⟩
    simp only [map_mul] at h₁ h₂ h₃
    simp only [ev_word]
    exact h.pentagon (.of _) (sg 0) (sg 1) (sg 2) h₁ h₂ h₃
  bij := act_eq h ▸ .comp ⟨toTripod_word.injective, word_toTripod.surjective⟩
    ((EquivLike.bijective φ).comp ⟨word_toTripod.injective, toTripod_word.surjective⟩)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Ihara
