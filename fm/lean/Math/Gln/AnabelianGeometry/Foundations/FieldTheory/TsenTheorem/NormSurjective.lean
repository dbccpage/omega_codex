import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TsenTheorem.FractionField

noncomputable section

namespace PadicSections
namespace G
namespace NormFormSurjective

open MvPolynomial

def normFormInCoordinates {F F' : Type} [Field F] [Field F'] [Algebra F F'] {m : ℕ} (β : Module.Basis (Fin m) F F') :
    MvPolynomial (Fin m) F :=
  (Matrix.of fun a b => ∑ i, C (Algebra.leftMulMatrix β (β i) a b) * X i).det

theorem normFormInCoordinates_eval {F F' : Type} [Field F] [Field F'] [Algebra F F'] {m : ℕ}
    (β : Module.Basis (Fin m) F F') (a : Fin m → F) :
    eval a (normFormInCoordinates β) = Algebra.norm F (∑ i, a i • β i) := by
  rw [Algebra.norm_eq_matrix_det β, normFormInCoordinates, RingHom.map_det]
  congr 1
  ext p q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, eval_C,
    eval_X, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem normFormInCoordinates_isHom {F F' : Type} [Field F] [Field F'] [Algebra F F'] {m : ℕ}
    (β : Module.Basis (Fin m) F F') : (normFormInCoordinates β).IsHomogeneous m := by
  rw [normFormInCoordinates, Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ _
  have hP : (∏ i, Matrix.of (fun a b => ∑ i, C (Algebra.leftMulMatrix β (β i) a b) * X i) (σ i) i :
      MvPolynomial (Fin m) F).IsHomogeneous m := by
    have := IsHomogeneous.prod (Finset.univ : Finset (Fin m))
      (fun i => (Matrix.of (fun a b => ∑ i, C (Algebra.leftMulMatrix β (β i) a b) * X i) (σ i) i :
        MvPolynomial (Fin m) F)) (fun _ => 1) (fun i _ => by
          simp only [Matrix.of_apply]
          exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)
    simpa using this
  intro d hd
  apply hP
  intro h
  apply hd
  rw [Units.smul_def, coeff_smul, h, smul_zero]


theorem exists_ne_zero_algebraNorm_eq (k K F F' : Type) [Field k] [IsAlgClosed k] [Field K] [Field F] [Field F']
    [Algebra K F] [FiniteDimensional K F] [Algebra F F'] [FiniteDimensional F F']
    (j : Polynomial k →+* K) (hj : Function.Injective j)
    (hfrac : ∀ a : K, ∃ p q : Polynomial k, j q ≠ 0 ∧ a = j p / j q)
    (f : F) (hf : f ≠ 0) : ∃ h : F', h ≠ 0 ∧ Algebra.norm F h = f := by
  classical
  set m := Module.finrank F F' with hmdef
  let β : Module.Basis (Fin m) F F' := Module.finBasis F F'
  set d := Module.finrank K F with hddef
  let α : Module.Basis (Fin d) K F := Module.finBasis K F
  let G : MvPolynomial (Option (Fin m)) F := rename some (normFormInCoordinates β) - C f * X none ^ m
  have hG : G.IsHomogeneous m :=
    ((normFormInCoordinates_isHom β).rename_isHomogeneous).sub (isHomogeneous_C_mul_X_pow _ _ _)
  let gs : Option (Fin m) → MvPolynomial (Option (Fin m) × Fin d) F :=
    fun o => ∑ e, C (α e) * X (o, e)
  have hgs : ∀ o, (gs o).IsHomogeneous 1 := fun o =>
    IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_C_mul_X _ _
  let G' := aeval gs G
  have hG' : G'.IsHomogeneous m := by
    have := hG.aeval gs hgs
    rwa [one_mul] at this
  let Q : Fin d → MvPolynomial (Option (Fin m) × Fin d) K :=
    fun e => HomogeneousCoefficientMap.mvPolynomialMapFunctional (α.coord e) G'
  have hQ : ∀ e, (Q e).IsHomogeneous m := fun e => HomogeneousCoefficientMap.isHom_mapR _ hG'
  have hm : 0 < m := Module.finrank_pos
  have hd : 0 < d := Module.finrank_pos
  have hcard : Fintype.card (Fin d) * m < Fintype.card (Option (Fin m) × Fin d) := by
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_option]
    nlinarith
  obtain ⟨y, hy, hyz⟩ := TsenFractionField.tsen_fractionField_polynomial k K j hj hfrac Q m hm hQ hcard
  let w : Option (Fin m) → F := fun o => ∑ e, y (o, e) • α e
  have hw : eval (fun i => algebraMap K F (y i)) G' = eval w G := by
    simp only [G']
    rw [TsenPolynomialRing.mvPolynomial_eval_aeval_eq]
    exact congrArg (fun v => eval v G) (funext fun o => by
      simp only [gs, w, map_sum, map_mul, eval_C, eval_X, Algebra.smul_def]
      exact Finset.sum_congr rfl fun e _ => mul_comm _ _)
  have hG0 : eval w G = 0 := by
    rw [← hw]
    apply α.ext_elem
    intro e
    rw [map_zero, Finsupp.zero_apply, ← α.coord_apply, HomogeneousCoefficientMap.map_eval_eq_eval_mvPolynomialMapFunctional]
    exact hyz e
  set x : F' := ∑ i, w (some i) • β i with hx
  have hN : Algebra.norm F x = f * w none ^ m := by
    have := hG0
    simp only [G, map_sub, map_mul, map_pow, eval_rename, eval_C, eval_X] at this
    rw [normFormInCoordinates_eval] at this
    exact sub_eq_zero.mp this
  obtain ⟨⟨o, e⟩, hoe⟩ := Function.ne_iff.mp hy
  have hwo : w o ≠ 0 := by
    intro h0
    exact hoe (Fintype.linearIndependent_iff.mp α.linearIndependent (fun e => y (o, e)) h0 e)
  have hw0 : w none ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by
      rw [← Algebra.norm_eq_zero_iff (R := F), hN, h0, zero_pow hm.ne', mul_zero]
    have hsome : ∀ i, w (some i) = 0 := fun i =>
      Fintype.linearIndependent_iff.mp β.linearIndependent (fun i => w (some i)) hx0.symm.symm i
    apply hwo
    cases o with
    | none => exact h0
    | some i => exact hsome i
  refine ⟨x * algebraMap F F' (w none)⁻¹, ?_, ?_⟩
  · intro h0
    have : x = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exfalso; rw [map_eq_zero] at h; exact inv_ne_zero hw0 h
    have h2 := hN
    rw [this, Algebra.norm_zero] at h2
    exact hf (by
      have := (mul_eq_zero.mp h2.symm).resolve_right (pow_ne_zero _ hw0)
      exact this)
  · rw [map_mul, Algebra.norm_algebraMap, ← hmdef, hN, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hw0), mul_one]

end NormFormSurjective
end G
end PadicSections
