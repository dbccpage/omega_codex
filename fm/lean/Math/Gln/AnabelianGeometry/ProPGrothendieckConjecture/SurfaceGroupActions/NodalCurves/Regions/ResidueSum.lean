import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.PrincipalParts

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Classical
theorem finsum_cond_add_finsum_not {ι F : Type} [AddCommGroup F] {f : ι → F} (h : (Function.support f).Finite) {P Q : ι → Prop} (e : ∀ x, Q x ↔ ¬ P x) :
    ∑ᶠ (x) (_ : P x), f x + ∑ᶠ (x) (_ : Q x), f x = ∑ᶠ x, f x := by
  simp only [finsum_eq_if, e]
  rw [← finsum_add_distrib (h.subset fun x m q => m (by simp [q])) (h.subset fun x m q => m (by simp [q]))]
  exact finsum_congr fun x => by split_ifs <;> simp
variable {F : Type} [Field F] [CharZero F]
theorem residue_div_eq_zero_of_eval_ne_zero (A B : F[X]) {x : F} (h : B.eval x ≠ 0) : rs (algebraMap _ (RatFunc F) A / algebraMap _ _ B) (some x) = 0 :=
  res_eq_zero_of_not_dvd_thm (monic_X_sub_C x) (irreducible_X_sub_C x) _ fun d => h (dvd_iff_isRoot.1 (d.trans (RatFunc.denom_div_dvd A B)))
theorem finsum_residue_add_eq_resInfty (h : ∀ u : RatFunc F, (Function.support (rs u)).Finite ∧ ∑ᶠ x, rs u x = 0) {P Q : Option F → Prop} (e : ∀ x, Q x ↔ ¬ P x) (n : ¬ P none) {f g : RatFunc F}
    (a : ∀ x, ¬ P (some x) → rs f (some x) = 0) (b : ∀ x, P (some x) → rs g (some x) = 0) :
    ∑ᶠ (x) (_ : P x), rs (f + g) x = -resInfty f ∧ ∑ᶠ (x) (_ : Q x), rs (f + g) x = resInfty f := by
  have e1 : ∑ᶠ (x) (_ : P x), rs (f + g) x = ∑ᶠ (x) (_ : P x), rs f x := finsum_congr fun x => finsum_congr fun m => by
    cases x with
    | none => exact (n m).elim
    | some x => exact (principal_res_add (monic_X_sub_C x) (irreducible_X_sub_C x) f g).trans ((congrArg _ (b x m)).trans (add_zero _))
  have e2 : ∑ᶠ (x) (_ : Q x), rs f x = resInfty f := by
    rw [finsum_eq_single _ none fun x m => ?_, finsum_eq_if, if_pos ((e _).2 n)]; · rfl
    cases x with
    | none => exact (m rfl).elim
    | some x => exact finsum_eq_if.trans (ite_eq_right_iff.2 fun q => a x ((e _).1 q))
  have e3 := (finsum_cond_add_finsum_not (h f).1 e).trans (h f).2
  have e4 := (finsum_cond_add_finsum_not (h (f + g)).1 e).trans (h (f + g)).2
  exact ⟨by linear_combination e1 + e3 - e2, by linear_combination e4 - e1 - e3 + e2⟩
theorem finsum_residue_eq_coeff (h : ∀ u : RatFunc F, (Function.support (rs u)).Finite ∧ ∑ᶠ x, rs u x = 0) {P Q : Option F → Prop} (e : ∀ x, Q x ↔ ¬ P x) (n : ¬ P none) (c : F) {ρ : F} (r : ρ ≠ 0)
    {u : RatFunc F} {A₁ A₂ B₁ B₂ : F[X]} (m : B₁.Monic) (d : A₁.degree < B₁.degree) (n2 : B₂ ≠ 0)
    (hu : RatFunc.C ρ * u * aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) (B₁ * B₂) = aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) (A₁ * B₂ + A₂ * B₁))
    (a : ∀ x, B₁.eval ((x - c) / ρ) = 0 → P (some x)) (b : ∀ x, P (some x) → B₂.eval ((x - c) / ρ) ≠ 0) :
    ∑ᶠ (x) (_ : P x), rs u x = A₁.coeff (B₁.natDegree - 1) ∧ ∑ᶠ (x) (_ : Q x), rs u x = -A₁.coeff (B₁.natDegree - 1) := by
  obtain ⟨L, hL⟩ : ∃ L : F[X], L = C ρ⁻¹ * (X - C c) := ⟨_, rfl⟩
  have l1 : L.degree = 1 := by rw [hL, degree_C_mul (inv_ne_zero r), degree_X_sub_C]
  have l2 : L.natDegree = 1 := natDegree_eq_of_degree_eq_some l1
  have l3 : L.leadingCoeff = ρ⁻¹ := by rw [hL, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]
  have l4 : ∀ x, L.eval x = (x - c) / ρ := fun x => by simp [hL, div_eq_inv_mul]
  have l5 : (RatFunc.X - RatFunc.C c) / RatFunc.C ρ = algebraMap _ (RatFunc F) L := by simp [hL, div_eq_inv_mul]
  have dc : ∀ A : F[X], (A.comp L).degree = A.degree := fun A => by rw [degree_comp (by rw [l1]; exact one_pos), l1, mul_one]
  have nz : ∀ A : F[X], A ≠ 0 → algebraMap _ (RatFunc F) (A.comp L) ≠ 0 := fun A q => principal_alg_ne_zero (by rwa [← degree_ne_bot, dc, degree_ne_bot])
  have r' : RatFunc.C ρ ≠ 0 := (_root_.map_ne_zero _).2 r
  simp only [l5, aeval_algebraMap_apply, ← comp_eq_aeval, map_mul, map_add] at hu
  have q : u = algebraMap _ (RatFunc F) (C (ρ ^ B₁.natDegree * ρ⁻¹) * A₁.comp L) / algebraMap _ _ (C (ρ ^ B₁.natDegree) * B₁.comp L) +
      algebraMap _ (RatFunc F) (C ρ⁻¹ * A₂.comp L) / algebraMap _ _ (B₂.comp L) := by
    have z1 := nz _ m.ne_zero
    have z2 := nz _ n2
    simp only [map_mul, map_pow, RatFunc.algebraMap_C, map_inv₀]
    field_simp
    linear_combination hu
  have p0 := pow_ne_zero B₁.natDegree r
  have := finsum_residue_add_eq_resInfty h e n (fun x k => residue_div_eq_zero_of_eval_ne_zero (C (ρ ^ B₁.natDegree * ρ⁻¹) * A₁.comp L) (C (ρ ^ B₁.natDegree) * B₁.comp L) (by
    rw [eval_mul, eval_C, eval_comp, l4]; exact mul_ne_zero p0 fun z => k (a x z))) fun x k => residue_div_eq_zero_of_eval_ne_zero (C ρ⁻¹ * A₂.comp L) (B₂.comp L) (by rw [eval_comp, l4]; exact b x k)
  rw [← q, principal_resInfty_eq _ 0 (C (ρ ^ B₁.natDegree * ρ⁻¹) * A₁.comp L) (C (ρ ^ B₁.natDegree) * B₁.comp L) (by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by omega), m, l3, one_mul, inv_pow, mul_inv_cancel₀ p0])
    (by rwa [degree_C_mul p0, degree_C_mul (mul_ne_zero p0 (inv_ne_zero r)), dc, dc]) (by rw [map_zero, zero_add]), neg_neg, natDegree_C_mul p0, natDegree_comp, l2, mul_one, coeff_C_mul] at this
  suffices ρ ^ B₁.natDegree * ρ⁻¹ * (A₁.comp L).coeff (B₁.natDegree - 1) = A₁.coeff (B₁.natDegree - 1) by rwa [← this]
  rcases eq_or_ne A₁ 0 with rfl | z
  · simp
  have lt := natDegree_lt_natDegree z d
  rcases (Nat.le_sub_one_of_lt lt).eq_or_lt with s | s
  · have := coeff_comp_degree_mul_degree (p := A₁) (q := L) (by omega)
    rw [l2, mul_one, l3] at this
    rw [← s, this, show B₁.natDegree = A₁.natDegree + 1 by omega, coeff_natDegree, inv_pow, pow_succ]
    field_simp
  · rw [coeff_eq_zero_of_natDegree_lt s, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_comp, l2, mul_one]), mul_zero]
end ProPGrothendieck.NodalCurveReduction
