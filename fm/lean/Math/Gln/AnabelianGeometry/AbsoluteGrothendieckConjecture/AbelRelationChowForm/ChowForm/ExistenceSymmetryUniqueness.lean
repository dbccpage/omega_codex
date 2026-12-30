import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Basic

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial AbsoluteGrothendieck.L0
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem sum_mul_smul_apply {CC : Type} [Field CC] {n : ℕ} (w z : Fin n → CC) (μ : CC) :
    ∑ j, w j * (μ • z) j = μ * ∑ j, w j * z j := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem chowForm_vanishes_on_hyperplane {R CC : Type} [CommRing R] [Field CC] [Algebra R CC] {n δ : ℕ} (θ : Fin n → CC)
    (y : Fin δ → Fin n → CC) (Ch : MvPolynomial (Fin n ⊕ Fin n) R) (c : CC)
    (hCh : substFirstVars Ch θ = C c * ∏ i, pointLinearForm (y i)) (z : Fin n → CC) (hz : z ≠ 0) (k : Fin δ) (μ : CC)
    (hzk : z = μ • y k) (w : Fin n → CC) (hw : ∑ j, w j * z j = 0) : aeval (Sum.elim θ w) Ch = 0 := by
  have hμ : μ ≠ 0 := by rintro rfl; rw [zero_smul] at hzk; exact hz hzk
  rw [hzk, sum_mul_smul_apply] at hw
  have hw' := (mul_eq_zero.mp hw).resolve_left hμ
  rw [← eval_substFirstVars, hCh, eval_prod_lin]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) hw')

theorem eq_of_point_eq_smul {CC : Type} [Field CC] {n δ : ℕ} (V : (Fin n → CC) → Prop) (y : Fin δ → Fin n → CC)
    (hyV : ∀ i, V (y i)) (hyu : ∀ y', V y' → ∃! i, ∃ la : CC, y' = la • y i) :
    ∀ (i i' : Fin δ) (la : CC), y i = la • y i' → i = i' := by
  intro i i' la h
  exact (hyu (y i) (hyV i)).unique ⟨1, (one_smul _ _).symm⟩ ⟨la, h⟩

theorem isChowForm_unique {CC : Type} [Field CC] [IsAlgClosed CC] [Algebra ℂ_[p] CC] {n δ δ' : ℕ} (θ : Fin n → CC)
    (hθ : AlgebraicIndependent ℂ_[p] θ) (V : (Fin n → CC) → Prop) (hV0 : ∀ y, V y → y ≠ 0)
    (Ch Ch' : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) (h : IsChowForm p θ V δ Ch) (h' : IsChowForm p θ V δ' Ch') :
    δ' = δ ∧ ∃ c : ℂ_[p], Ch' = C c * Ch := by
  obtain ⟨hb, hpr, c, y, hc, hyV, hyu, hCh⟩ := h
  obtain ⟨hb', hpr', c', y', hc', hyV', hyu', hCh'⟩ := h'
  have hCh1 : substFirstVars Ch θ = C c * ∏ i, pointLinearForm (y i) := hCh
  have hCh1' : substFirstVars Ch' θ = C c' * ∏ i, pointLinearForm (y' i) := hCh'
  have hy0 : ∀ i, y i ≠ 0 := fun i => hV0 _ (hyV i)
  have hy0' : ∀ i, y' i ≠ 0 := fun i => hV0 _ (hyV' i)
  have d1 : Ch ∣ Ch' := chowForm_dvd_of_vanishes θ hθ y hy0 (eq_of_point_eq_smul V y hyV hyu) c hc Ch hCh1 hpr Ch' (fun i w hw => by
    obtain ⟨k, ⟨μ, hμ⟩, -⟩ := hyu' (y i) (hyV i)
    rw [eval_substFirstVars]; exact chowForm_vanishes_on_hyperplane θ y' Ch' c' hCh1' (y i) (hy0 i) k μ hμ w hw)
  have d2 : Ch' ∣ Ch := chowForm_dvd_of_vanishes θ hθ y' hy0' (eq_of_point_eq_smul V y' hyV' hyu') c' hc' Ch' hCh1' hpr' Ch (fun i w hw => by
    obtain ⟨k, ⟨μ, hμ⟩, -⟩ := hyu (y' i) (hyV' i)
    rw [eval_substFirstVars]; exact chowForm_vanishes_on_hyperplane θ y Ch c hCh1 (y' i) (hy0' i) k μ hμ w hw)
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd d1 d2
  obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hEq : Ch' = C r * Ch := by rw [← hu, hr, mul_comm]
  refine ⟨?_, r, hEq⟩
  have h0 : Ch' ≠ 0 := ne_zero_of_substFirstVars_eq_prod θ y' hy0' c' hc' Ch' hCh1'
  have := hb'.inj_right h0 (hEq ▸ hb.C_mul r)
  exact (Prod.mk.inj this).1

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
