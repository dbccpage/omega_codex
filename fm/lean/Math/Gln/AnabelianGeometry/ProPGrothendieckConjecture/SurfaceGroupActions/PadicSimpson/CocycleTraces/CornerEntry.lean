import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.GermFilter

namespace ProPGrothendieck.PadicSimpsonCocycles
theorem corner_entry_of_fieldNaturality (hf : FieldNaturality) : CornerRules := fun _ _ _ hp _ _ _ _ hV => ⟨fun _ _ _ => ⟨th_congr_germ, fun h _ hs e => th_smul_mul_eq_mul_th hf hp hV h hs e⟩, fun _ _ _ =>
  ⟨fun h h' => ⟨by (have := cr_coboundary hf hp hV (rc_character_of_affine h) 1; simp only [one_mul] at this; exact this), fun a => by (have := cr_linear_combination hf hp hV h h' a 1; simp only [one_mul] at this; exact this)⟩,
    fun h => ⟨_, th_lower_unipotent_three hf hp hV h⟩, fun h => ⟨_, th_upper_unipotent_three hf hp hV h⟩⟩⟩
theorem corner_entry_of_base_of_fieldNaturality : W0 → FieldNaturality → CornerRules := fun _ => corner_entry_of_fieldNaturality
end ProPGrothendieck.PadicSimpsonCocycles
