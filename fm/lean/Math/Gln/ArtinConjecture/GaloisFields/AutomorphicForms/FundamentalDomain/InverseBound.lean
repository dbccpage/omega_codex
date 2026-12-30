import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Matrix Complex ArtinGalois.Z
open scoped ComplexOrder

namespace ArtinGaloisProofs.PosDefFormDomain
variable {N : ℕ}

theorem qf (x : Fin N → Fin N → ℝ) (a b : Fin N) (w : ℂ) :
    (star (Pi.single a 1 + Pi.single b w : Fin N → ℂ) ⬝ᵥ (hm x *ᵥ (Pi.single a 1 + Pi.single b w))).re =
    x a a + (w.re * ((x b a + x a b) / 2) + w.im * ((x b a - x a b) / 2)) +
      (w.re * ((x a b + x b a) / 2 + w.re * x b b) - w.im * ((x a b - x b a) / 2 + -(w.im * x b b))) := by
  simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hm]

theorem posDef_diag_pos {x : Fin N → Fin N → ℝ} (h : (hm x).PosDef) (a : Fin N) : 0 < x a a := by
  have := (Complex.pos_iff.1 (h.diag_pos (i := a))).1
  simpa [hm] using this

theorem posDef_abs_entry_le_diag_add {x : Fin N → Fin N → ℝ} (h : (hm x).PosDef) (a b : Fin N) : |x a b| ≤ x a a + x b b := by
  have h1 := (Complex.nonneg_iff.1 (h.posSemidef.dotProduct_mulVec_nonneg (Pi.single a 1 + Pi.single b (1 - I)))).1
  have h2 := (Complex.nonneg_iff.1 (h.posSemidef.dotProduct_mulVec_nonneg (Pi.single a 1 + Pi.single b (-(1 - I))))).1
  rw [qf] at h1 h2
  norm_num at h1 h2
  have := posDef_diag_pos h a
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem norm_hermitianMatrix_entry_le_of_abs_le (x : Fin N → Fin N → ℝ) {s : ℝ} (h : ∀ a b, |x a b| ≤ s) (a b : Fin N) : ‖hm x a b‖ ≤ 2 * s := by
  simp only [hm, Matrix.of_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  obtain ⟨h1, h2⟩ := abs_le.1 (h a b)
  obtain ⟨h3, h4⟩ := abs_le.1 (h b a)
  have e1 : |(x a b + x b a) / 2| ≤ s := abs_le.2 ⟨by linarith, by linarith⟩
  have e2 : |(x a b - x b a) / 2| ≤ s := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

theorem det_bd (A : Matrix (Fin N) (Fin N) ℂ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ N.factorial * c ^ N := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have : ∀ σ : Equiv.Perm (Fin N), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ ≤ c ^ N := fun σ => by
    rw [norm_mul]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    rw [hs, one_mul, norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin N, c := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
      _ = c ^ N := by simp
  refine (Finset.sum_le_sum fun σ _ => this σ).trans ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]

theorem adj_bd (A : Matrix (Fin N) (Fin N) ℂ) {c : ℝ} (hc : 1 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) (i j : Fin N) :
    ‖A.adjugate i j‖ ≤ N.factorial * c ^ N := by
  rw [Matrix.adjugate_apply]
  refine det_bd _ (by linarith) fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp <;> linarith
  · exact h k l

theorem posDef_det_re_pos {x : Fin N → Fin N → ℝ} (hx : (hm x).PosDef) : 0 < (hm x).det.re ∧ ‖(hm x).det‖ = (hm x).det.re := by
  have hp := Complex.pos_iff.1 hx.det_pos
  refine ⟨hp.1, ?_⟩
  have hz : (hm x).det = (((hm x).det.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hp.2])
  rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by simpa using hp.1)]
  simp

theorem inv_bd {x : Fin N → Fin N → ℝ} (hx : (hm x).PosDef) {c : ℝ} (hc : 1 ≤ c) (h : ∀ i j, ‖hm x i j‖ ≤ c)
    (i j : Fin N) : ‖(hm x)⁻¹ i j‖ ≤ N.factorial * c ^ N / (hm x).det.re := by
  obtain ⟨hp, hn⟩ := posDef_det_re_pos hx
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv, hn, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (adj_bd _ hc h i j) (inv_nonneg.2 hp.le)

end ArtinGaloisProofs.PosDefFormDomain
