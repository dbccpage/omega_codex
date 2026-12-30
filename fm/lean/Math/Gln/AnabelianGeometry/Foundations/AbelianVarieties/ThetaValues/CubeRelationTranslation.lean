import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.MultiplicationByPInseparable

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace CharacterQuadraticProduct

theorem char_prod {G Ω : Type} [AddCommGroup G] [Field Ω] (D : G → Ω) (hD0 : D 0 ≠ 0)
    (hmul : ∀ w w', D (w + w') * D 0 = D w * D w') :
    ∀ (m : ℕ) (y : Fin m → G), (∏ t, D (y t)) = D 0 ^ m * (D (∑ t, y t) / D 0) := by
  intro m
  induction m with
  | zero => intro y; simp [hD0]
  | succ m ih =>
    intro y
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun t : Fin m => y t.succ)]
    have := hmul (y 0) (∑ t : Fin m, y t.succ)
    rw [pow_succ]
    field_simp
    linear_combination (-1 : Ω) * this

theorem prod_translation_ratio_eq_of_sum_eq {G Ω : Type} [AddCommGroup G] [Field Ω] (Q : G → Ωˣ) (hQ : IsQuadraticUnitsFunction Q) (x τ : G) {n : ℕ}
    (z z' : Fin n → G) (hs : ∑ t, z t = ∑ t, z' t) :
    (∏ t, (Q (x + τ + z t) : Ω) / Q (x + z t)) = ∏ t, (Q (x + τ + z' t) : Ω) / Q (x + z' t) := by
  let D : G → Ω := fun w => (Q (x + τ + w) : Ω) / Q (x + w)
  have hD0 : D 0 ≠ 0 := by simp [D]
  have hmul : ∀ w w', D (w + w') * D 0 = D w * D w' := by
    intro w w'
    have h := hQ x τ w w'
    have h' : ((Q (x + τ + w + w') * Q (x + τ) * Q (x + w) * Q (x + w') : Ωˣ) : Ω) =
        ((Q (x + τ + w) * Q (x + τ + w') * Q (x + w + w') * Q x : Ωˣ) : Ω) := by rw [h]
    simp only [Units.val_mul] at h'
    simp only [D, add_zero, ← add_assoc]
    have u1 := (Q (x + τ + w + w')).ne_zero
    have u2 := (Q (x + w + w')).ne_zero
    have u3 := (Q x).ne_zero
    have u4 := (Q (x + w)).ne_zero
    have u5 := (Q (x + w')).ne_zero
    have u6 := (Q (x + τ)).ne_zero
    field_simp
    linear_combination h'
  have hprod := char_prod D hD0 hmul
  have e1 := hprod n z
  have e2 := hprod n z'
  show (∏ t, D (z t)) = ∏ t, D (z' t)
  rw [e1, e2, hs]

end CharacterQuadraticProduct

end PadicSections.G.Mv
