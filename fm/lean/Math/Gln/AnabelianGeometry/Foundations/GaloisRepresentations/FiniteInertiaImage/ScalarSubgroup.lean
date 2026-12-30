import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Defs

namespace PadicSections
namespace G
open Matrix

theorem exists_eq_smul_one_iff_entries_fin_two {E : Type} [Field E] (M : Matrix (Fin 2) (Fin 2) E) :
    (∃ c : E, M = c • (1 : Matrix (Fin 2) (Fin 2) E)) ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  constructor
  · rintro ⟨c, rfl⟩; simp
  · rintro ⟨h1, h2, h3⟩
    refine ⟨M 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]

def scalarActingSubgroup {G E : Type} [Group G] [Field E] (V : G →* Matrix.GeneralLinearGroup (Fin 2) E) :
    Subgroup G where
  carrier := {g | ∃ c : E, (V g : Matrix (Fin 2) (Fin 2) E) = c • 1}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [map_mul, Units.val_mul, hc, hd, smul_mul_smul, Matrix.one_mul]
  inv_mem' := by
    rintro g ⟨c, hc⟩
    have e : (V g⁻¹ : Matrix (Fin 2) (Fin 2) E) * (V g : Matrix (Fin 2) (Fin 2) E) = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    rw [hc, Matrix.mul_smul, Matrix.mul_one] at e
    have hc0 : c ≠ 0 := by rintro rfl; simp at e
    refine ⟨c⁻¹, ?_⟩
    have := congrArg (fun M => c⁻¹ • M) e
    simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
    exact this

theorem scalarActingSubgroup_normal {G E : Type} [Group G] [Field E]
    (V : G →* Matrix.GeneralLinearGroup (Fin 2) E) : (scalarActingSubgroup V).Normal := by
  refine ⟨fun g ⟨c, hc⟩ h => ⟨c, ?_⟩⟩
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hc, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

theorem scalarActingSubgroup_closed {G E : Type} [Group G] [Field E] [TopologicalSpace G] [TopologicalSpace E]
    [T2Space E] (V : G →* Matrix.GeneralLinearGroup (Fin 2) E)
    (hV : ∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) :
    IsClosed (scalarActingSubgroup V : Set G) := by
  have : (scalarActingSubgroup V : Set G) = {g | (V g : Matrix (Fin 2) (Fin 2) E) 0 1 = 0} ∩
      ({g | (V g : Matrix (Fin 2) (Fin 2) E) 1 0 = 0} ∩
        {g | (V g : Matrix (Fin 2) (Fin 2) E) 0 0 = (V g : Matrix (Fin 2) (Fin 2) E) 1 1}) := by
    ext g; exact exists_eq_smul_one_iff_entries_fin_two _
  rw [this]
  exact (isClosed_eq (hV 0 1) continuous_const).inter
    ((isClosed_eq (hV 1 0) continuous_const).inter (isClosed_eq (hV 0 0) (hV 1 1)))

theorem tau_mul_eq_of_scalar {C E : Type} [Field C] [Field E]
    (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) (g h : HE.GK C) (c : E)
    (hc : (W h : Matrix (Fin 2) (Fin 2) E) = c • 1) : HE.tau W (g * h) = HE.tau W g := by
  have hc0 : c ≠ 0 := by
    intro h0
    have := (W h).isUnit
    rw [hc, h0, zero_smul] at this
    exact not_isUnit_zero this
  have hdet : Matrix.det (W g : Matrix (Fin 2) (Fin 2) E) ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (W g).isUnit).ne_zero
  unfold HE.tau
  rw [map_mul, Units.val_mul, hc, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    Matrix.det_smul]
  simp only [Fintype.card_fin, smul_eq_mul]
  field_simp

end G
end PadicSections
