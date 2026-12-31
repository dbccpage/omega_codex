import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelZetaIntegral.TriangularDiagonal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] {n : ℕ}

def borelZetaIntegrand (χ : ℕ → Kˣ → ℂ) (Ψ : Mx n K → ℂ) (s : ℂ) (b : Tri n → K) : ℂ := Ψ (tri b) * ∏ i : Fin n,
  (if h : b (dgT i) = 0 then 0 else χ i (Units.mk0 _ h)) * exp ((s - 1) * Real.log ‖b (dgT i)‖)
def GG (f : GL (Fin n) K → ℂ) (Ψ : Mx n K → ℂ) (s : ℂ) (x : Mx n K) : ℂ :=
  ex0 f x * Ψ x * exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)

theorem fac (x : K) (hx : x ≠ 0) (i : Fin n) (s u : ℂ) :
    ((‖x‖ ^ i.val : ℝ) : ℂ) * (u * ((‖x‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)) * exp ((s - (n + 1) / 2) * Real.log ‖x‖) =
      u * exp ((s - 1) * Real.log ‖x‖) := by
  have hp : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ‖x‖ ^ i.val = Real.exp (i.val * Real.log ‖x‖) := by rw [Real.exp_nat_mul, Real.exp_log hp]
  rw [h1, Real.rpow_def_of_pos hp, Complex.ofReal_exp, Complex.ofReal_exp]
  rw [show ∀ a b c d : ℂ, a * (u * b) * c = u * (a * b * c) from fun a b c d => by ring, ← Complex.exp_add, ← Complex.exp_add]
  · congr 2; push_cast; ring
  · exact 0

theorem pw {χ : ℕ → Kˣ → ℂ} {f : GL (Fin n) K → ℂ} (hI : Ind χ f) (κ : GL (Fin n) K) (hκ : ‖κ.val.det‖ = 1)
    (b : Tri n → K) (hb : ∀ i, b (dgT i) ≠ 0) (Ψ : Mx n K → ℂ) (s : ℂ) :
    ((∏ i : Fin n, ‖b (dgT i)‖ ^ i.val : ℝ) : ℂ) * GG f Ψ s (of.symm (tri b * κ.val)) =
      (∏ i : Fin n, χ i (tu b hb i) * exp ((s - 1) * Real.log ‖b (dgT i)‖)) * (f κ * Ψ (of.symm (tri b * κ.val))) := by
  obtain ⟨y, hy, hyt⟩ := tri_dec b hb
  have hu : IsUnit (of (of.symm (tri b * κ.val))) := (tri_unit b hb).mul κ.isUnit
  have hun : hu.unit = y * dg (tu b hb) * κ := Units.ext (by rw [IsUnit.unit_spec, Units.val_mul, hyt]; rfl)
  have hdet : Real.log ‖(of (of.symm (tri b * κ.val))).det‖ = ∑ i, Real.log ‖b (dgT i)‖ := by
    rw [Equiv.apply_symm_apply, Matrix.det_mul, norm_mul, hκ, mul_one]
    rw [show (tri b).det = (of (tri b)).det from rfl, tri_det, norm_prod, Real.log_prod]
    exact fun i _ => norm_ne_zero_iff.2 (hb i)
  unfold GG ex0
  rw [dif_pos hu, hun, hI y _ κ hy, hdet, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, Complex.ofReal_prod]
  have hn : ∀ i, ‖((tu b hb i : Kˣ) : K)‖ = ‖b (dgT i)‖ := fun i => by simp [tu]
  have key : ∏ i : Fin n, χ i (tu b hb i) * exp ((s - 1) * Real.log ‖b (dgT i)‖) =
      (∏ i : Fin n, ((‖b (dgT i)‖ ^ i.val : ℝ) : ℂ)) * (∏ i : Fin n, χ i (tu b hb i) *
        ((‖((tu b hb i : Kˣ) : K)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)) *
        ∏ i : Fin n, exp ((s - (n + 1) / 2) * Real.log ‖b (dgT i)‖) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hn i]; exact (fac _ (hb i) i s _).symm
  rw [key]; ring

theorem pe {χ : ℕ → Kˣ → ℂ} (hχ : IsModerateCharacterFamily χ) (b : Tri n → K) (hb : ∀ i, b (dgT i) ≠ 0) (y : GL (Fin n) K) (t : Fin n → Kˣ)
    (hy : Uni y) (ht : ∀ i, ‖(t i).val‖ = 1) (b' : Tri n → K) (he : tri b' = tri b * (y * dg t).val) (Ψ : Mx n K → ℂ) (s : ℂ) :
    borelZetaIntegrand χ Ψ s b' = (∏ i : Fin n, χ i (t i)) * ((∏ i : Fin n, χ i (tu b hb i) * exp ((s - 1) * Real.log ‖b (dgT i)‖)) *
      Ψ (tri b * (y * dg t).val)) := by
  have hd : ∀ i, b' (dgT i) = b (dgT i) * t i := fun i => by rw [← tri_diag b' i, he, diag_mul b y t hy]
  have hne : ∀ i, b' (dgT i) ≠ 0 := fun i => by rw [hd]; exact mul_ne_zero (hb i) (t i).ne_zero
  have hm : ∀ i, Units.mk0 _ (hne i) = tu b hb i * t i := fun i => Units.ext (by simp [tu, hd])
  have hnorm : ∀ i, ‖b' (dgT i)‖ = ‖b (dgT i)‖ := fun i => by rw [hd, norm_mul, ht, mul_one]
  unfold borelZetaIntegrand
  simp only [dif_neg (hne _), hm, (hχ.2 _).2.2, hnorm]
  rw [he]
  have : ∏ i : Fin n, χ i (tu b hb i) * χ i (t i) * exp ((s - 1) * Real.log ‖b (dgT i)‖) =
      (∏ i : Fin n, χ i (t i)) * ∏ i : Fin n, χ i (tu b hb i) * exp ((s - 1) * Real.log ‖b (dgT i)‖) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring
  rw [this]; ring

theorem pz0 {f : GL (Fin n) K → ℂ} (b : Tri n → K) (hb : ¬ ∀ i, b (dgT i) ≠ 0) (κ : GL (Fin n) K) (Ψ : Mx n K → ℂ) (s : ℂ) :
    GG f Ψ s (of.symm (tri b * κ.val)) = 0 := by
  unfold GG ex0; rw [dif_neg (tri_of_diag_zero b hb κ), zero_mul, zero_mul]

theorem pz1 {χ : ℕ → Kˣ → ℂ} (b : Tri n → K) (hb : ¬ ∀ i, b (dgT i) ≠ 0) (y : GL (Fin n) K) (t : Fin n → Kˣ)
    (hy : Uni y) (b' : Tri n → K) (he : tri b' = tri b * (y * dg t).val) (Ψ : Mx n K → ℂ) (s : ℂ) : borelZetaIntegrand χ Ψ s b' = 0 := by
  push Not at hb
  obtain ⟨i, hi⟩ := hb
  have hd : b' (dgT i) = 0 := by rw [← tri_diag b' i, he, diag_mul b y t hy, hi, zero_mul]
  unfold borelZetaIntegrand
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [dif_pos hd, zero_mul]), mul_zero]
end

end GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
