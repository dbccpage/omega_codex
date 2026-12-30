import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSlices
set_option autoImplicit false
open scoped Classical
open Polynomial MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.UnramifiedGammaFactor₂

variable {Ω : Type} [MeasurableSpace Ω] {N : ℕ} (e : Ω → Fin N → ℂ)

theorem natDegree_prod_X_sub_C_fin₂ (a : Fin N → ℂ) : (∏ i, (X - C (a i))).natDegree = N := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))]
  simp

theorem meas_prod_sub (hS : ∀ j : ℕ, Measurable fun o => (∏ i, (X - C (e o i))).coeff j) (β : ℂ) :
    Measurable fun o => ∏ i, (e o i - β) := by
  have h1 : ∀ o, ∏ i, (e o i - β) = (-1) ^ N * ∑ j ∈ Finset.range (N + 1), (∏ i, (X - C (e o i))).coeff j * β ^ j := by
    intro o
    rw [← eval_eq_sum_range' (by rw [natDegree_prod_X_sub_C_fin₂]; omega), eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [show (-1 : ℂ) ^ N = ∏ _i : Fin N, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  simp_rw [h1]
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ => (hS j).mul_const _)

theorem meas_prod_multiset (hS : ∀ j : ℕ, Measurable fun o => (∏ i, (X - C (e o i))).coeff j) (m : Multiset ℂ) :
    Measurable fun o => ∏ i, (m.map fun β => e o i - β).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Finset.prod_mul_distrib]
    exact (meas_prod_sub e hS b).mul ih

theorem meas_prod_eval (hS : ∀ j : ℕ, Measurable fun o => (∏ i, (X - C (e o i))).coeff j) (p : ℂ[X]) :
    Measurable fun o => ∏ i, p.eval (e o i) := by
  have hp := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have h1 : ∀ o, ∏ i, p.eval (e o i) = p.leadingCoeff ^ N * ∏ i, (p.roots.map fun β => e o i - β).prod := by
    intro o
    conv_lhs => rw [← hp]
    simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [h1]
  exact measurable_const.mul (meas_prod_multiset e hS _)

theorem meas_prod_inv_sub (hS : ∀ j : ℕ, Measurable fun o => (∏ i, (X - C (e o i))).coeff j)
    (he : ∀ o i, e o i ≠ 0) (β : ℂ) : Measurable fun o => ∏ i, ((e o i)⁻¹ - β) := by
  by_cases hb : β = 0
  · subst hb
    simp only [sub_zero, Finset.prod_inv_distrib]
    have := meas_prod_sub e hS 0
    simp only [sub_zero] at this
    exact this.inv
  · have h1 : ∀ o, ∏ i, ((e o i)⁻¹ - β) = (∏ i, (e o i - 0))⁻¹ * ((-β) ^ N * ∏ i, (e o i - β⁻¹)) := by
      intro o
      rw [show (-β) ^ N = ∏ _i : Fin N, (-β) by simp, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := he o i
      field_simp
      ring
    simp_rw [h1]
    exact (meas_prod_sub e hS 0).inv.mul (measurable_const.mul (meas_prod_sub e hS _))

theorem meas_prod_multiset_inv (hS : ∀ j : ℕ, Measurable fun o => (∏ i, (X - C (e o i))).coeff j)
    (he : ∀ o i, e o i ≠ 0) (m : Multiset ℂ) :
    Measurable fun o => ∏ i, (m.map fun β => (e o i)⁻¹ - β).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Finset.prod_mul_distrib]
    exact (meas_prod_inv_sub e hS he b).mul ih

theorem meas_prod_eval_inv (hS : ∀ j : ℕ, Measurable fun o => (∏ i, (X - C (e o i))).coeff j)
    (he : ∀ o i, e o i ≠ 0) (p : ℂ[X]) : Measurable fun o => ∏ i, p.eval (e o i)⁻¹ := by
  have hp := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have h1 : ∀ o, ∏ i, p.eval (e o i)⁻¹ = p.leadingCoeff ^ N * ∏ i, (p.roots.map fun β => (e o i)⁻¹ - β).prod := by
    intro o
    conv_lhs => rw [← hp]
    simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [h1]
  exact measurable_const.mul (meas_prod_multiset_inv e hS he _)

end ArtinGaloisProofs.UnramifiedGammaFactor₂
