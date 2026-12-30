import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.LinearSystems.BaseDivisorDegree

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem transcendental_ratio_of_linearIndependent {r : ℕ} (f : Fin (r + 1) → F) (hr : 1 ≤ r) (hf : LinearIndependent k f) :
    Transcendental k (f ⟨1, by omega⟩ / f 0) := fun ha => by
  obtain ⟨c, hc⟩ := const_of_algebraic ha
  have h0 := hf.ne_zero 0
  have h1 : c • f 0 = (1 : k) • f ⟨1, by omega⟩ := by
    rw [one_smul, Algebra.smul_def, ← hc]; field_simp
  have h2 : (0 : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact h2 (hf.eq_of_smul_apply_eq_smul_apply 1 c _ _ one_ne_zero h1.symm).symm

theorem degs : DegreeLowerBound k F := by
  intro r f E hr hf hE
  have hm : ∀ i, f i / f 0 ∈ E := fun i => hE ▸ IntermediateField.subset_adjoin _ _ ⟨i, 0, rfl⟩
  obtain ⟨hfin, A, h1, h2, -⟩ := subfield_functionField_of_nonconstant_mem E (hm _) (transcendental_ratio_of_linearIndependent f hr hf)
  let g : Fin (r + 1) → E := fun i => ⟨f i / f 0, hm i⟩
  have h0 := hf.ne_zero 0
  have hg : LinearIndependent k g := by
    refine LinearIndependent.of_comp (LinearMap.mulRight k (f 0) ∘ₗ E.val.toLinearMap) ?_
    have e : (LinearMap.mulRight k (f 0) ∘ₗ E.val.toLinearMap) ∘ g = f := funext fun i => div_mul_cancel₀ (f i) h0
    rw [e]
    exact hf
  have h3 : sysDeg k f = Module.finrank E F * sysDeg k g := by
    rw [← sysDeg_algebraMap_eq_finrank_mul (F' := F) g, ← sysDeg_div_eq f hf.ne_zero h0]
    rfl
  obtain ⟨h4, h5⟩ := le_sysDeg_and_rational_of_eq g hg hr
  have h6 : (0 : ℤ) < Module.finrank E F := by exact_mod_cast Module.finrank_pos
  refine ⟨hfin, ⟨_, h3⟩, ?_, fun h => ?_⟩
  · rw [h3]
    exact mul_le_mul_of_nonneg_left h4 h6.le
  · obtain ⟨u, hu⟩ := h5 (mul_left_cancel₀ h6.ne' (h.trans h3))
    exact ⟨u, by rw [← IntermediateField.lift_adjoin_simple, hu, IntermediateField.lift_top]⟩

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
