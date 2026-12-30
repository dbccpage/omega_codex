import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntermediateStatements

namespace AbsoluteGrothendieck.WittFrames.IsometricExtension
noncomputable section
open Polynomial

theorem ex_fac : FactorisationProperty := by
  intro F _ _ K₁ K₂ _ _ a b y y' hab hy P
  let φ₁ : F[X] →* ℝ := (normHom : K₁ →*₀ ℝ).toMonoidHom.comp (eval₂RingHom a y).toMonoidHom
  let φ₂ : F[X] →* ℝ := (normHom : K₂ →*₀ ℝ).toMonoidHom.comp (eval₂RingHom b y').toMonoidHom
  have h₁ : ∀ Q : F[X], φ₁ Q = ‖Q.eval₂ a y‖ := fun Q => rfl
  have h₂ : ∀ Q : F[X], φ₂ Q = ‖Q.eval₂ b y'‖ := fun Q => rfl
  have hC : ∀ c : F, φ₁ (C c) = φ₂ (C c) := by
    intro c; rw [h₁, h₂, eval₂_C, eval₂_C]; exact hab c
  have hL : ∀ r : F, φ₁ (X - C r) = φ₂ (X - C r) := by
    intro r; rw [h₁, h₂, eval₂_sub, eval₂_sub, eval₂_X, eval₂_X, eval₂_C, eval₂_C]; exact hy r
  have hP : C P.leadingCoeff * (P.roots.map fun r => X - C r).prod = P :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  rw [← h₁, ← h₂, ← hP, map_mul, map_mul, map_multiset_prod, map_multiset_prod,
    Multiset.map_map, Multiset.map_map, hC]
  congr 1
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => hL r)

end
end AbsoluteGrothendieck.WittFrames.IsometricExtension
