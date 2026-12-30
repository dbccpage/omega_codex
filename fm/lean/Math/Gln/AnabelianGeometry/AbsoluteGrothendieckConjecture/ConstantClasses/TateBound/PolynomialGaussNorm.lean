import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.PolynomialNormAttained

namespace AbsoluteGrothendieck.ConstantClassPlane.Tf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem MvPolynomial

noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {C' : Subfield CC} {g : ℕ}

theorem norm_coeff_le_mvPolynomialGaussNorm₄ (P : MvPolynomial (Fin g) C') (m : Fin g →₀ ℕ) :
    ‖((P.coeff m : C') : CC)‖ ≤ mvPolynomialGaussNorm P := by
  by_cases hm : m ∈ P.support
  · unfold mvPolynomialGaussNorm
    have := Finset.le_sup (f := fun m => ‖((P.coeff m : C') : CC)‖₊) hm
    exact_mod_cast this
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hm]
    simp only [ZeroMemClass.coe_zero, norm_zero]
    unfold mvPolynomialGaussNorm
    exact NNReal.coe_nonneg _

theorem mvPolynomialGaussNorm_nonneg (P : MvPolynomial (Fin g) C') : 0 ≤ mvPolynomialGaussNorm P := by
  unfold mvPolynomialGaussNorm; exact NNReal.coe_nonneg _

theorem norm_eval_le_mvPolynomialGaussNorm (P : MvPolynomial (Fin g) C') (w : Fin g → CC) (hw : ∀ k, ‖w k‖ ≤ 1) :
    ‖eval₂ C'.subtype w P‖ ≤ mvPolynomialGaussNorm P := by
  rw [CompatibilityTheory.MvPolynomial.eval₂_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mvPolynomialGaussNorm_nonneg P) fun u _ => ?_
  rw [norm_mul, norm_prod]
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_)) (norm_coeff_le_mvPolynomialGaussNorm₄ P u)
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw i)

theorem exists_eq_eval_div_eval_of_mem_closure (θ : Fin g → CC) {b : CC}
    (hb : b ∈ Subfield.closure ((C' : Set CC) ∪ Set.range θ)) :
    ∃ P Q : MvPolynomial (Fin g) C', eval₂ C'.subtype θ Q ≠ 0 ∧
      b = eval₂ C'.subtype θ P / eval₂ C'.subtype θ Q := by
  set ev := MvPolynomial.eval₂Hom C'.subtype θ with hev
  have hle : Subring.closure ((C' : Set CC) ∪ Set.range θ) ≤ ev.range := by
    rw [Subring.closure_le]
    rintro z (hz | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨z, hz⟩, by simp [hev]⟩
    · exact ⟨MvPolynomial.X i, by simp [hev]⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Subfield.mem_closure_iff.1 hb
  obtain ⟨P, rfl⟩ := hle hu
  obtain ⟨Q, rfl⟩ := hle hv
  by_cases hQ : ev Q = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hQ, div_zero]; simp
  · exact ⟨P, Q, hQ, rfl⟩

variable [CompleteSpace CC] [IsAlgClosed CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MulSemiringAction Γ CC]

theorem exists_norm_eval_eq_mvPolynomialGaussNorm (S : W4Base p CC Γ) (P : MvPolynomial (Fin g) C') (hP : P ≠ 0) :
    ∃ w : Fin g → CC, (∀ k, w k ∈ S.K' ∧ ‖w k‖ ≤ 1) ∧ ‖eval₂ C'.subtype w P‖ = mvPolynomialGaussNorm P := by
  classical
  obtain ⟨m0, hm0, hsup⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP)
    (fun m => ‖((P.coeff m : C') : CC)‖₊)
  set c0 : CC := ((P.coeff m0 : C') : CC) with hc0
  have hgn : mvPolynomialGaussNorm P = ‖c0‖ := by
    unfold mvPolynomialGaussNorm; rw [hsup]; rfl
  have hyp375 : c0 ≠ 0 := by
    rw [hc0]; intro h
    exact (CompatibilityTheory.MvPolynomial.mem_support_iff.mp hm0) (Subtype.ext (by simpa using h))
  have hc0pos : 0 < ‖c0‖ := norm_pos_iff.mpr hyp375
  set Q' : MvPolynomial (Fin g) CC := MvPolynomial.C c0⁻¹ * map C'.subtype P with hQ'
  have hcoef : ∀ J, coeff J Q' = c0⁻¹ * ((P.coeff J : C') : CC) := fun J => by
    rw [hQ', CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_map]; rfl
  obtain ⟨w, hw, hwQ⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.R.exists_norm_mvPolynomial_eval_eq_one S g Q' (fun J => by
      rw [hcoef, norm_mul, norm_inv, inv_mul_le_iff₀ hc0pos, mul_one, ← hgn]
      exact norm_coeff_le_mvPolynomialGaussNorm₄ P J)
    m0 (by rw [hcoef, ← hc0, inv_mul_cancel₀ hyp375, norm_one])
  refine ⟨w, hw, ?_⟩
  have : eval w Q' = c0⁻¹ * eval₂ C'.subtype w P := by rw [hQ', map_mul, eval_C, eval_map]
  rw [this, norm_mul, norm_inv, inv_mul_eq_iff_eq_mul₀ hc0pos.ne', mul_one] at hwQ
  rw [hwQ, hgn]

end

end AbsoluteGrothendieck.ConstantClassPlane.Tf
