import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.ElementaryExponentials
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

def xe {B : Base} (p : B.P) (v : ℂ) : ℂ := exp (-((Real.log (nm p) : ℝ) : ℂ) * v)

section grp
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)
  (p : B.P) (u : ℂ) (t : LineParameters h) (e₂ s : ℝ) (z : W.Pt i)

theorem localExponent_mixed_quadratic_sum :
    ∑ k, ∑ j : Fin 3, cc W c i ψ e₂ s z (p, (Sum.inl k : ElementaryTermShape h), j) * ev W i (fr (p, (Sum.inl k : ElementaryTermShape h), j)) u t =
      (if s < (nm p : ℝ) then 1 else 2 * xe p (lα W i t) - xe p (lα W i t) ^ 2) *
        (W.φ p * ∑ k, st (off W.S (dt B (ψ k))) (bar p) * xe p (lz W i t k)) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_three]
  simp only [ev1, cc, ind, bs, pc, xe]
  (split_ifs <;> simp) <;> ring

theorem localExponent_linear_phi_sum :
    ∑ a : Unit, ∑ j : Fin 3, cc W c i ψ e₂ s z (p, (Sum.inr (Sum.inl a) : ElementaryTermShape h), j) *
        ev W i (fr (p, (Sum.inr (Sum.inl a) : ElementaryTermShape h), j)) u t =
      (if (nm p : ℝ) ≤ s then 1 else 0) *
        (-(WeightExpansionGrouping.ell W c i e₂ z p * W.φ p * xe p (u + lυ W i u t) * xe p (lα W i t))) := by
  rw [Fintype.sum_unique, Fin.sum_univ_three]
  simp only [ev2, cc, ind, bs, pc, xe]
  (split_ifs <;> simp) <;> ring

theorem localExponent_linear_psi_sum :
    ∑ k, ∑ j : Fin 3, cc W c i ψ e₂ s z (p, (Sum.inr (Sum.inr (Sum.inl k)) : ElementaryTermShape h), j) *
        ev W i (fr (p, (Sum.inr (Sum.inr (Sum.inl k)) : ElementaryTermShape h), j)) u t =
      (if (nm p : ℝ) ≤ s then 1 else 0) * (WeightExpansionGrouping.ell W c i e₂ z p *
        (∑ k, st (off W.S (dt B (ψ k))) p * xe p (lz W i t k)) * xe p (-(u + lυ W i u t)) * (1 - xe p (lα W i t))) := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_three]
  simp only [ev3, cc, ind, bs, pc, xe]
  (split_ifs <;> simp) <;> ring

theorem localExponent_quadratic_phi_sum :
    ∑ a : Unit, ∑ j : Fin 3, cc W c i ψ e₂ s z (p, (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))) : ElementaryTermShape h), j) *
        ev W i (fr (p, (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))) : ElementaryTermShape h), j)) u t =
      (if (nm p : ℝ) ≤ s then 1 else 0) * (W.φ p * W.φ (bar p) * xe p (u + lυ W i u t) ^ 2 *
        (xe p (lα W i t) - xe p (lα W i t) ^ 2 / 2)) := by
  rw [Fintype.sum_unique, Fin.sum_univ_three]
  simp only [ev4, cc, ind, bs, pc, xe]
  (split_ifs <;> simp) <;> ring

theorem localExponent_quadratic_psi_sum :
    ∑ x : Fin h × Fin h, ∑ j : Fin 3, cc W c i ψ e₂ s z (p, (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))) : ElementaryTermShape h), j) *
        ev W i (fr (p, (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))) : ElementaryTermShape h), j)) u t =
      (if (nm p : ℝ) ≤ s then 1 else 0) * (-(1 / 2) * ((∑ k, st (off W.S (dt B (ψ k))) p * xe p (lz W i t k)) *
        (∑ k, st (off W.S (dt B (ψ k))) (bar p) * xe p (lz W i t k))) * xe p (-(u + lυ W i u t)) ^ 2 *
          (1 - xe p (lα W i t)) ^ 2) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [Fin.sum_univ_three]
  simp only [ev5, cc, ind, bs, pc, xe]
  (split_ifs <;> simp) <;> ring
end grp


section place2
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)
  (p : B.P) (u : ℂ) (t : LineParameters h) (e₂ s : ℝ) (z : W.Pt i)

theorem place_sum (hn : 2 ≤ nm p) (hb : nm (bar p) = nm p) :
    ∑ q : ElementaryTermShape h × Fin 3, cc W c i ψ e₂ s z (p, q) * ev W i (fr (p, q)) u t = LocalExponent W c i ψ e₂ s z u t p := by
  have hn1 : 1 ≤ nm p := by omega
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type]
  rw [localExponent_mixed_quadratic_sum, localExponent_linear_phi_sum, localExponent_linear_psi_sum, localExponent_quadratic_phi_sum, localExponent_quadratic_psi_sum]
  have hXX : xe p (u + lυ W i u t) * xe p (-(u + lυ W i u t)) = 1 := by
    simp only [xe]; rw [← exp_add]; ring_nf; simp
  simp only [LocalExponent, Θφ, Θψ, az, Finset.sum_apply, Pi.add_apply, Pi.sub_apply, shift_eq_mul_exp _ _ p hn1, shift_conjPlace_eq_mul_exp _ _ p hn1 hb]
  simp only [xe] at hXX ⊢
  by_cases hs : (nm p : ℝ) ≤ s
  · simp only [hs, if_true, not_lt.2 hs, if_false]
    linear_combination (W.φ p * (∑ k, st (off W.S (dt B (ψ k))) (bar p) *
      exp (-((Real.log (nm p) : ℝ) : ℂ) * lz W i t k)) * (1 - exp (-((Real.log (nm p) : ℝ) : ℂ) * lα W i t)) ^ 2) * hXX
  · simp only [hs, if_false, lt_of_not_ge hs, if_true]
    ring
end place2

end ArtinGaloisProofs.WeightFactorizationAssembly
