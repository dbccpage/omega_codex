import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.LeftWhittakerBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.SquareIntegrals.LeftIntegrand
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.SquareIntegrals.RightInequality

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightSquareIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LeftTriangularIntegral GeneralLinearForms.Proofs₂.LeftSquareIntegral

variable {r : ℕ}

theorem gW (T : Fin r → ℝˣ) (o : GL (Fin r) ℝ) : up r.le_succ (dg T * o) = 1 * dg (TT (r + 1) T) * up r.le_succ o := by
  rw [map_mul, upperLeftEmbedding_diagonalUnit, one_mul]

theorem prodL (T : Fin r → ℝˣ) (N : ℕ) :
    ∏ i : Fin (r + 1), (if i.val + 1 < r + 1 then (1 + ‖(rt (TT (r + 1) T) i).val‖) ^ N else 1) = (∏ i ∈ range (r + 1), gq (r + 1) (uu T) i) ^ N := by
  rw [← Fin.prod_univ_eq_prod_range, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  unfold gq
  by_cases h : i.val + 1 < r + 1
  · rw [if_pos h, if_pos h, norm_rt_TT_eq_uu_div T i h]
  · rw [if_neg h, if_neg h, one_pow]

theorem prod_modulus_TT_rpow (T : Fin r → ℝˣ) (e : ℕ → ℝ) :
    ∏ i : Fin (r + 1), md (TT (r + 1) T i).val ^ (e i.val + (((r + 1 : ℕ) : ℝ) - 1) / 2 - i.val) =
      ∏ i : Fin r, ‖(T i).val‖ ^ (e i.val + (r : ℝ) / 2 - i.val) := by
  rw [Fin.prod_univ_castSucc]
  have : md (TT (r + 1) T (Fin.last r)).val = 1 := by simp [modulus_real_eq_norm, TT]
  rw [this, Real.one_rpow, mul_one]
  refine prod_congr rfl fun i _ => ?_
  have e1 : TT (r + 1) T i.castSucc = T i := by simp [TT]
  rw [e1, modulus_real_eq_norm]
  congr 1
  simp only [Fin.val_castSucc]
  push_cast; ring

theorem lastRow_le_bound (hiw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (T : Fin r → ℝˣ) (o : GL (Fin r) ℝ) (ho : IsUnitaryGL o) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ∀ j, ‖(T j).val‖ ≤ ρ) :
    ‖ArchimedeanWhittaker.lastRow₃ (dg T * o)‖ ≤ ρ := by
  refine (pi_norm_le_iff_of_nonneg hρ0).2 fun b => ?_
  unfold ArchimedeanWhittaker.lastRow₃
  have key : ∀ a : Fin r, ‖(dg T * o).val a b‖ ≤ ρ := fun a => by
    have e2 : (dg T).val = diagonal fun i => (T i).val := rfl
    rw [Units.val_mul, e2, diagonal_mul, norm_mul]
    have b1 : ‖o.val a b‖ ≤ 1 := (((hiw ℝ r).2.2.1 o ho).1 a b).1
    calc _ ≤ ‖(T a).val‖ * 1 := mul_le_mul_of_nonneg_left b1 (norm_nonneg _)
      _ ≤ ρ := by rw [mul_one]; exact hρ a
  have hr : 0 < r := b.pos
  rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin r)]
  · rw [if_pos (by simp; omega)]; exact key _
  · intro a _ ha
    rw [if_neg]
    intro h; apply ha; exact Fin.ext (by simp; omega)
  · intro h; exact absurd (mem_univ _) h

theorem norm_right_integrand_eq (W : GL (Fin (r + 1)) ℝ → ℂ) (W' : GL (Fin r) ℝ → ℂ) (s : ℂ) (o : GL (Fin r) ℝ) (ho : IsUnitaryGL o) (T : Fin r → ℝˣ) :
    ‖inI (archZetaIntegrand r.le_succ W W' s) o (fun i => (T i).val)‖ = ‖W (up r.le_succ (dg T * o))‖ * ‖W' (dg T * o)‖ * ∏ i : Fin r, ‖(T i).val‖ ^ (s.re - 1 / 2 + 2 * i.val - r) := by
  rw [iwasawaIntegrand_units, archZetaIntegrand, mul_assoc, norm_mul, norm_mul, LeftMajorant.nrm_prod T o ho]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [dd1, pow_one]
  congr 1
  simp
  ring

theorem xform (W' : GL (Fin r) ℝ → ℂ) (ε : ℝ) (A : ℕ) (o : GL (Fin r) ℝ) (ho : IsUnitaryGL o) (T : Fin r → ℝˣ) :
    ‖inI (fun x => ((‖W' x‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ x‖) ^ A : ℝ) : ℂ) * mp x.val.det (1 - ε)) o (fun i => (T i).val)‖ =
      ‖W' (dg T * o)‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ (dg T * o)‖) ^ A * ∏ i : Fin r, ‖(T i).val‖ ^ ((1 - ε) + 2 * i.val - r) := by
  rw [iwasawaIntegrand_units, mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), LeftMajorant.nrm_prod T o ho]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [dd1, pow_one]
  congr 1
  simp
  ring

end GeneralLinearForms.Proofs₂.RightSquareIntegral
