import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k}

open MvPolynomial in
def bivariateToTrivariate (Ψ : Polynomial (Polynomial k)) : MvPolynomial (Fin 3) k := Polynomial.aevalAeval (X 0) (X 1) Ψ

omit [CharZero k] [IsAlgClosed k] in
theorem pderiv_aeval_X_zero_eq_zero (i : Fin 3) (hi : i ≠ 0) (p : Polynomial k) : MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) p) = 0 := by
  rw [Derivation.map_aeval, MvPolynomial.pderiv_X_of_ne hi.symm, smul_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem aff_T (Ψ : Polynomial (Polynomial k)) : MvPolynomial.pderiv 1 (bivariateToTrivariate Ψ) = bivariateToTrivariate (Polynomial.derivative Ψ) ∧ MvPolynomial.pderiv 2 (bivariateToTrivariate Ψ) = 0 := by
  unfold bivariateToTrivariate
  induction Ψ using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp.1, hp.2, hq.1, hq.2, add_zero, and_self]
  | monomial n a =>
    rw [Polynomial.derivative_monomial]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalAeval_C, Polynomial.aevalAeval_Y,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, pderiv_aeval_X_zero_eq_zero 1 (by decide), pderiv_aeval_X_zero_eq_zero 2 (by decide), MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide), map_natCast]
    constructor <;> ring

omit [CharZero k] [IsAlgClosed k] in
theorem aff_x (p : Polynomial k) : Polynomial.aeval M.x p = algebraMap (RatFunc k) M.F (algebraMap _ _ p) := by
  unfold CoordinatisedFunctionField.x
  rw [Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]

omit [CharZero k] [IsAlgClosed k] in
theorem aff_x_ne {p : Polynomial k} (hp : p ≠ 0) : Polynomial.aeval M.x p ≠ 0 := by
  rw [aff_x, map_ne_zero]; exact RatFunc.algebraMap_ne_zero hp

omit [CharZero k] [IsAlgClosed k] in
theorem aeval_bivariateToTrivariate (u : Fin 3 → M.F) (hu : u 0 = M.x) (Ψ : Polynomial (Polynomial k)) :
    MvPolynomial.aeval u (bivariateToTrivariate Ψ) = Polynomial.aeval (u 1) (Ψ.map (algebraMap (Polynomial k) (RatFunc k))) := by
  unfold bivariateToTrivariate
  induction Ψ using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalAeval_C, Polynomial.aevalAeval_Y,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply, hu, aff_x]

omit [CharZero k] [IsAlgClosed k] in
theorem aff_clear (p : Polynomial (RatFunc k)) : ∃ (Ψ : Polynomial (Polynomial k)) (g : Polynomial k), g ≠ 0 ∧
    Ψ.map (algebraMap (Polynomial k) (RatFunc k)) = Polynomial.C (algebraMap _ _ g) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial k)) p
  refine ⟨_, b, nonZeroDivisors.ne_zero hb, h.trans ?_⟩
  rw [← Polynomial.smul_eq_C_mul, algebraMap_smul]

omit [IsAlgClosed k] in
theorem aff_prim : ∃ (y : M.F) (Ψ : Polynomial (Polynomial k)), (∀ t : M.F, ∃ p : Polynomial (RatFunc k), Polynomial.aeval y p = t) ∧
    Polynomial.aeval y (Ψ.map (algebraMap (Polynomial k) (RatFunc k))) = 0 ∧
    Polynomial.aeval y ((Polynomial.derivative Ψ).map (algebraMap (Polynomial k) (RatFunc k))) ≠ 0 := by
  let pb := Field.powerBasisOfFiniteOfSeparable (RatFunc k) M.F
  obtain ⟨Ψ, g, hg, h⟩ := aff_clear (minpoly (RatFunc k) pb.gen)
  refine ⟨pb.gen, Ψ, fun t => ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := pb.exists_eq_aeval' t
    exact ⟨p, hp.symm⟩
  · rw [h, map_mul, minpoly.aeval, mul_zero]
  · rw [← Polynomial.derivative_map, h, Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C, ← aff_x]
    exact mul_ne_zero (aff_x_ne hg)
      ((Algebra.IsSeparable.isSeparable (RatFunc k) pb.gen).aeval_derivative_ne_zero (minpoly.aeval _ _))

open MvPolynomial in
theorem aff_model (E : Set M.F) (hE : E.Finite) : ∃ (u : Fin 3 → M.F) (Φ Ψ : MvPolynomial (Fin 3) k), u 0 = M.x ∧
    (∀ t ∈ E, t ∈ (aeval (R := k) u).range) ∧ (∀ j, dx k M.F (u j) ∈ (aeval (R := k) u).range) ∧
    (∀ t : M.F, ∃ a ∈ (aeval (R := k) u).range, ∃ b ∈ (aeval (R := k) u).range, b ≠ 0 ∧ t * b = a) ∧
    aeval u Φ = 0 ∧ aeval u Ψ = 0 ∧ pderiv 2 Φ = 0 ∧ (∃ a ∈ (aeval (R := k) u).range, aeval u (pderiv 1 Φ) * a = 1) ∧
    ∃ a ∈ (aeval (R := k) u).range, aeval u (pderiv 2 Ψ) * a = 1 := by
  obtain ⟨y, Φ, hy, h0, h1⟩ := aff_prim (M := M)
  have cl : ∀ t : M.F, ∃ g : Polynomial k, g ≠ 0 ∧ ∀ u : Fin 3 → M.F, u 0 = M.x → u 1 = y →
      t * Polynomial.aeval M.x g ∈ (aeval (R := k) u).range := by
    intro t
    obtain ⟨p, rfl⟩ := hy t
    obtain ⟨Ψ, g, hg, h⟩ := aff_clear p
    refine ⟨g, hg, fun u u0 u1 => ⟨bivariateToTrivariate Ψ, ?_⟩⟩
    change aeval u (bivariateToTrivariate Ψ) = _
    rw [aeval_bivariateToTrivariate u u0, h, map_mul, Polynomial.aeval_C, ← aff_x, u1, mul_comm]
  choose g g0 hg using cl
  set w := Polynomial.aeval y ((Polynomial.derivative Φ).map (algebraMap (Polynomial k) (RatFunc k))) with hw
  let E' : Finset M.F := insert w⁻¹ (insert (dx k M.F y) hE.toFinset)
  let G : Polynomial k := ∏ t ∈ E', g t
  have G0 : Polynomial.aeval M.x G ≠ 0 := aff_x_ne (Finset.prod_ne_zero_iff.mpr fun t _ => g0 t)
  let u : Fin 3 → M.F := ![M.x, y, (Polynomial.aeval M.x G)⁻¹]
  have px : ∀ p : Polynomial k, aeval u (Polynomial.aeval (X 0 : MvPolynomial (Fin 3) k) p) = Polynomial.aeval M.x p := by
    intro p
    rw [← Polynomial.aeval_algHom_apply, aeval_X]; rfl
  have mx : ∀ p : Polynomial k, Polynomial.aeval M.x p ∈ (aeval (R := k) u).range := fun p => ⟨_, px p⟩
  have mG : (Polynomial.aeval M.x G)⁻¹ ∈ (aeval (R := k) u).range := ⟨X 2, aeval_X u 2⟩
  have mE : ∀ t ∈ E', t ∈ (aeval (R := k) u).range := by
    intro t ht
    obtain ⟨r, hr⟩ : g t ∣ G := Finset.dvd_prod_of_mem _ ht
    have : t = t * Polynomial.aeval M.x (g t) * Polynomial.aeval M.x r * (Polynomial.aeval M.x G)⁻¹ := by
      rw [mul_assoc t, ← map_mul, ← hr, mul_assoc, mul_inv_cancel₀ G0, mul_one]
    rw [this]
    exact mul_mem (mul_mem (hg t u rfl rfl) (mx r)) mG
  refine ⟨u, bivariateToTrivariate Φ, X 2 * Polynomial.aeval (X 0) G - 1, rfl, fun t ht => mE t (by simp [E', ht]), ?_,
    fun t => ⟨_, hg t u rfl rfl, _, mx _, aff_x_ne (g0 t), rfl⟩, ?_, ?_, (aff_T Φ).2, ⟨w⁻¹, mE _ (by simp [E']), ?_⟩, _, mG, ?_⟩
  · intro j
    fin_cases j
    · change dx k M.F M.x ∈ _
      rw [dx_coordinate_eq_one]; exact one_mem _
    · exact mE _ (by simp [E', u])
    · change dx k M.F (Polynomial.aeval M.x G)⁻¹ ∈ _
      rw [Derivation.leibniz_inv, Derivation.map_aeval, dx_coordinate_eq_one, smul_eq_mul, smul_eq_mul, mul_one]
      exact mul_mem (neg_mem (pow_mem mG 2)) (mx _)
  · rw [aeval_bivariateToTrivariate u rfl]; exact h0
  · rw [map_sub, map_mul, px, aeval_X, map_one]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ G0)
  · rw [(aff_T Φ).1, aeval_bivariateToTrivariate u rfl]
    exact mul_inv_cancel₀ h1
  · rw [map_sub, pderiv_mul, pderiv_aeval_X_zero_eq_zero 2 (by decide), pderiv_one, pderiv_X_self, one_mul, mul_zero, add_zero, sub_zero, px]
    exact mul_inv_cancel₀ G0

end ProPGrothendieck.NodalCurveReduction
