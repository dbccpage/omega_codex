import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.TorusSmallBall
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Real Matrix ArtinGalois.AW
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate

theorem det_norm_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M.det‖ ≤ k.factorial * B ^ k := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin k), ‖σ.sign • ∏ i, M (σ i) i‖ ≤ ∑ _σ : Equiv.Perm (Fin k), B ^ k := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, norm_mul]
        have h1 : ‖((σ.sign : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
        rw [h1, one_mul, norm_prod]
        calc ∏ i, ‖M (σ i) i‖ ≤ ∏ _i : Fin k, B := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hB _ _
          _ = B ^ k := by simp
    _ = k.factorial * B ^ k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem diagonal_snocInvProd_mem_grp (n : ℕ) (sp : Prop) (hsp : sp) (x : Fin (2 * n) → ℂ) (hx : ∀ j, ‖x j‖ = 1) :
    ∃ hU : Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd x) ∈ ArtinGalois.AW.OddUnitaryGroup n, (⟨Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd x), hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ grp n sp := by
  have hx0 : ∀ j, x j ≠ 0 := fun j h => by have := hx j; rw [h, norm_zero] at this; exact zero_ne_one this
  have hd : ∀ a, ‖ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd x a‖ = 1 := by
    intro a
    unfold ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd
    refine Fin.lastCases ?_ (fun j => ?_) a
    · rw [Fin.snoc_last, norm_inv, norm_prod]; simp [hx]
    · rw [Fin.snoc_castSucc]; exact hx j
  have hU : Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd x) ∈ ArtinGalois.AW.OddUnitaryGroup n := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a
    rw [Pi.star_apply, show star (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd x a) = conj (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd x a) from rfl, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hd a]
    norm_num
  refine ⟨hU, ?_⟩
  show if sp then _ else _
  rw [if_pos hsp]
  show (Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd x)).det = 1
  rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
  unfold ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => hx0 j)]


theorem re_mul_sum_pow_eq_torusTracePowRealPart {n : ℕ} (m : ℕ) (κ : ℂ) (hκ : ‖κ‖ = 1) (θ : Fin (2 * n) → ℝ) :
    (κ * ∑ a, (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (tpt θ) a) ^ m).re = torusTracePowRealPart (Complex.arg κ) m θ := by
  set φ := Complex.arg κ with hφ
  have hκe : κ = Complex.exp ((φ : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I κ, hκ]
    simp [hφ]
  clear_value φ
  rw [Fin.sum_univ_castSucc]
  unfold ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hprod : ∏ i, tpt θ i = Complex.exp (2 * π * Complex.I * ∑ i, (θ i : ℂ)) := by
    unfold tpt; rw [← Complex.exp_sum, Finset.mul_sum]
  rw [hprod, mul_add, Finset.mul_sum, Complex.add_re, Complex.re_sum]
  unfold torusTracePowRealPart
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold tpt
    rw [hκe, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show (φ : ℂ) * Complex.I + (m : ℂ) * (2 * π * Complex.I * θ j) =
      ((2 * π * m * θ j + φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  · rw [hκe, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show (φ : ℂ) * Complex.I + (m : ℂ) * -(2 * π * Complex.I * ∑ i, (θ i : ℂ)) =
      ((φ - 2 * π * m * ∑ j, θ j : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _


theorem polynomial_eval_re_trace_pow_mem_tracePolynomials (n : ℕ) (sp : Prop) (m : ℕ) (κ : ℂ) (r : ℝ) (q : Polynomial ℝ) :
    (fun g : grp n sp => ((q.eval (((κ * (g.val.val ^ m).trace).re - r) ^ 2) : ℝ) : ℂ)) ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := by
  set T : grp n sp → ℂ := fun g => (g.val.val ^ m).trace with hT
  set Ts : grp n sp → ℂ := fun g => star (g.val.val ^ m).trace with hTs
  have hT1 : T ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := Algebra.subset_adjoin ⟨m, Or.inl rfl⟩
  have hT2 : Ts ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := Algebra.subset_adjoin ⟨m, Or.inr rfl⟩
  set G : grp n sp → ℂ := (κ / 2) • T + (conj κ / 2) • Ts - (r : ℂ) • (1 : grp n sp → ℂ) with hG
  have hGmem : G ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp :=
    Subalgebra.sub_mem _ (Subalgebra.add_mem _ (Subalgebra.smul_mem _ hT1 _) (Subalgebra.smul_mem _ hT2 _))
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
  have hGv : ∀ g, G g = (((κ * (g.val.val ^ m).trace).re - r : ℝ) : ℂ) := fun g => by
    simp only [hG, hT, hTs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [show star (g.val.val ^ m).trace = conj (g.val.val ^ m).trace from rfl]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have e : (fun g : grp n sp => ((q.eval (((κ * (g.val.val ^ m).trace).re - r) ^ 2) : ℝ) : ℂ)) =
      ∑ k ∈ Finset.range (q.natDegree + 1), ((q.coeff k : ℝ) : ℂ) • (G ^ 2) ^ k := by
    funext g
    rw [Polynomial.eval_eq_sum_range, Finset.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, Pi.pow_apply, hGv, smul_eq_mul]
    push_cast; ring
  rw [e]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Subalgebra.pow_mem _ hGmem 2) k) _

end ArtinGaloisProofs.TraceWeightEstimate
