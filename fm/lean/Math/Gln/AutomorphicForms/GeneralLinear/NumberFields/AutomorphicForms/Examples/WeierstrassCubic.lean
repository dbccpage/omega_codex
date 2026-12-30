import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.Steps
import Gln.GaussianModel.Cohomology.Weil.Examples

open MvPolynomial WeierstrassCurve

namespace GeneralLinearForms.Examples₂
namespace Cubic
variable {F : Type} [Field F] (V : WeierstrassCurve F)

theorem image {R S : Type} [CommRing R] [CommRing S] (W : WeierstrassCurve R) (φ : R →+* S) : MvPolynomial.map φ '' cubic W = cubic (W.map φ) := by
  rw [cubic, cubic, Set.image_singleton, ← Projective.map_polynomial]

theorem homogeneous {R : Type} [CommRing R] (W : WeierstrassCurve R) : W.toProjective.polynomial.IsHomogeneous 3 := by
  have x (i : Fin 3) := isHomogeneous_X R i
  have c (a : R) := isHomogeneous_C (Fin 3) a
  exact ((((x 1).pow 2).mul (x 2)).add ((((c _).mul (x 0)).mul (x 1)).mul (x 2))).add (((c _).mul (x 1)).mul ((x 2).pow 2)) |>.sub
    (((((x 0).pow 3).add (((c _).mul ((x 0).pow 2)).mul (x 2))).add (((c _).mul (x 0)).mul ((x 2).pow 2))).add ((c _).mul ((x 2).pow 3)))

theorem eq_zero (h : V.Δ ≠ 0) (x : Fin 3 → F) (e : V.toProjective.Equation x) (d : ∀ j, eval x (pderiv j V.toProjective.polynomial) = 0) : x = 0 := by
  by_cases z : x 2 = 0
  · have x0 := Projective.X_eq_zero_of_Z_eq_zero e z
    have y := (Projective.eval_polynomialZ (W' := V.toProjective) x).symm.trans (d 2)
    simp only [x0, z, mul_zero, zero_mul, add_zero, sub_zero, zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero] at y
    funext i; fin_cases i
    exacts [x0, y, z]
  · have := ((Projective.nonsingular_of_Z_ne_zero z).2 ((Affine.equation_iff_nonsingular_of_Δ_ne_zero h).1 ((Projective.equation_of_Z_ne_zero z).1 e))).2
    exact absurd this (not_or.2 ⟨fun t => t (d 0), not_or.2 ⟨fun t => t (d 1), fun t => t (d 2)⟩⟩)

theorem smooth (h : V.Δ ≠ 0) : GaussianCohomology.Weil.SmoothEquations (cubic V) 1 := by
  refine GaussianCohomology.Weil.smoothEquations_hypersurface (homogeneous V) fun x e d => eq_zero (V.map (algebraMap F (AlgebraicClosure F))) ?_ x ?_ fun j => ?_
  · rw [map_Δ]; exact (map_ne_zero _).2 h
  · rwa [Projective.Equation, Projective.map_polynomial (W' := V.toProjective), eval_map, ← aeval_def]
  · rw [Projective.map_polynomial (W' := V.toProjective), pderiv_map, eval_map, ← aeval_def, d]

theorem rep_mk (v : Fin 3 → F) (h : v ≠ 0) : V.toProjective.Equation (Projectivization.mk F v h).rep ↔ V.toProjective.Equation v := by
  obtain ⟨a, e⟩ := Projectivization.exists_smul_eq_mk_rep F v h
  rw [← e, Units.smul_def, Projective.equation_smul _ a.isUnit]

def point : Option {P : F × F // V.toAffine.Equation P.1 P.2} → Projectivization F (Fin 3 → F)
  | none => .mk F ![0, 1, 0] fun h => one_ne_zero (congrFun h 1)
  | some P => .mk F ![P.1.1, P.1.2, 1] fun h => one_ne_zero (congrFun h 2)

theorem injective : (point V).Injective := by
  rintro (_ | P) (_ | Q) h
  · rfl
  all_goals
    obtain ⟨a, e⟩ := (Projectivization.mk_eq_mk_iff' ..).1 h
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    simp at e0 e1 e2
  · simp [e2] at e1
  · rw [e2, one_mul] at e0 e1
    exact congrArg some (Subtype.ext (Prod.ext e0.symm e1.symm))

theorem range : Set.range (point V) = {x | V.toProjective.Equation x.rep} := by
  ext x
  constructor
  · rintro ⟨_ | P, rfl⟩
    · exact (rep_mk V _ _).2 Projective.equation_zero
    · exact (rep_mk V _ _).2 ((Projective.equation_some _ _).2 P.2)
  · intro e
    rw [← x.mk_rep]
    by_cases z : x.rep 2 = 0
    · have x0 := Projective.X_eq_zero_of_Z_eq_zero e z
      refine ⟨none, Eq.symm ((Projectivization.mk_eq_mk_iff' ..).2 ⟨x.rep 1, ?_⟩)⟩
      funext i; fin_cases i <;> simp [x0, z]
    · refine ⟨some ⟨(_, _), (Projective.equation_of_Z_ne_zero z).1 e⟩, Eq.symm ((Projectivization.mk_eq_mk_iff' ..).2 ⟨x.rep 2, ?_⟩)⟩
      funext i; fin_cases i <;> simp [mul_div_cancel₀ _ z]

end Cubic
open GeneralLinearForms.Examples₂.Cubic

theorem s_cubic : St_cubic := by
  intro R F _ _ W φ
  refine ⟨fun h => by rw [image]; exact smooth _ (by rwa [map_Δ]), fun _ => ?_⟩
  have : Link.solutions (cubic W) φ = Set.range (point (W.map φ)) := by
    rw [range]; ext x
    simp only [Link.solutions, cubic, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
    rw [Projective.Equation, Projective.map_polynomial (W' := W.toProjective), eval_map]
  rw [this, Set.ncard_range_of_injective (injective _), Finite.card_option, weierstrassFrobeniusTrace]
  push_cast; ring

end GeneralLinearForms.Examples₂
