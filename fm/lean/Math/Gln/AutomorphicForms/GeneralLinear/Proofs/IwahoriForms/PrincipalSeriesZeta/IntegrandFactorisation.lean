import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.PrincipalSeriesZeta.AdditiveCharacterSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def PrincipalSeriesZetaIntegrand (χ : v.adicCompletion k → ℂ) (f : GL (Fin n) (v.adicCompletion k) → ℂ) (R : ℝ) (s : ℂ) (x : Mx n (v.adicCompletion k)) : ℂ :=
  ex0 f x * (if ‖x‖ ≤ R then χ (of x).trace else 0) * exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)

theorem fac (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (hχ : Chr χ ρ) {α : List ℂ} {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : Ind (chU v α) f)
    {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) (hdet : ‖κ.val.det‖ = 1) {R : ℝ} (R0 : 0 ≤ R) (s : ℂ) (b : Tri n → v.adicCompletion k) :
    PrincipalSeriesZetaIntegrand χ f R s (of.symm (tri b * κ.val)) * ((∏ i : Fin n, ‖b (dgT i)‖ ^ i.val : ℝ) : ℂ) = f κ * ∏ p, ph χ α R s κ p (b p) := by
  unfold PrincipalSeriesZetaIntegrand
  by_cases hR : ∀ p, ‖b p‖ ≤ R
  swap
  · rw [if_neg (fun h => hR ((nrm_iff Bs C hκ b R0).1 h))]
    obtain ⟨p, hp⟩ := not_forall.1 hR
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (by rw [ph, if_neg hp])]
    simp
  rw [if_pos ((nrm_iff Bs C hκ b R0).2 hR)]
  have ex : (of (of.symm (tri b * κ.val) : Mx n (v.adicCompletion k))) = tri b * κ.val := rfl
  rw [ex, det_mul, det_tri, tr_tri, chi_sum hχ]
  by_cases hd : ∀ i, b (dgT i) ≠ 0
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hd
    have hi : b (dgT i) = 0 := not_not.1 hi
    have e0 : ex0 f (of.symm (tri b * κ.val)) = 0 := by
      rw [ex0, dif_neg]
      intro hu
      have := (Matrix.isUnit_iff_isUnit_det _).1 hu
      rw [ex, det_mul, det_tri, Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul] at this
      exact not_isUnit_zero this
    have hz : ∏ p, ph χ α R s κ p (b p) = 0 := Finset.prod_eq_zero (Finset.mem_univ (dgT i)) (by rw [ph, hi]; simp [dgT, IwahoriForms.dE])
    rw [e0, hz]
    simp
  · obtain ⟨y, hy, hyb⟩ := tri_fac b hd
    have e0 : ex0 f (of.symm (tri b * κ.val)) = f (y * (dg fun i => Units.mk0 _ (hd i)) * κ) := by
      have hu : IsUnit (of (of.symm (tri b * κ.val) : Mx n (v.adicCompletion k))) := ⟨y * (dg fun i => Units.mk0 _ (hd i)) * κ, by rw [Units.val_mul, hyb]; rfl⟩
      rw [ex0, dif_pos hu]
      congr 1
      exact Units.ext (by rw [IsUnit.unit_spec, Units.val_mul, hyb]; rfl)
    rw [e0, hf y _ κ hy]
    simp only [ph, if_pos (hR _)]
    have hP : ∏ p : Tri n, χ (b p * κ.val p.1.2 p.1.1) * (if p.1.1 = p.1.2 then IwahoriForms.dE v (α.getD p.1.1.val 1) s (b p) else 1) =
        (∏ p : Tri n, χ (b p * κ.val p.1.2 p.1.1)) * ∏ i : Fin n, IwahoriForms.dE v (α.getD (dgT i).1.1.val 1) s (b (dgT i)) := by
      rw [Finset.prod_mul_distrib, prod_diag fun p => IwahoriForms.dE v (α.getD p.1.1.val 1) s (b p)]
    have lg : Real.log ‖(∏ i, b (dgT i)) * κ.val.det‖ = ∑ i, Real.log ‖b (dgT i)‖ := by
      rw [norm_mul, hdet, mul_one, norm_prod, Real.log_prod (fun i _ => (norm_pos_iff.2 (hd i)).ne')]
    have hE : ∏ i : Fin n, IwahoriForms.dE v (α.getD (dgT i).1.1.val 1) s (b (dgT i)) = (∏ i : Fin n, chU v α i.val (Units.mk0 _ (hd i)) * ((‖((Units.mk0 _ (hd i) : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)) *
        (∏ i : Fin n, exp ((s - (n + 1) / 2) * Real.log ‖b (dgT i)‖)) * ∏ i : Fin n, ((‖b (dgT i)‖ ^ i.val : ℝ) : ℂ) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (sc (n := n) α s i.val _ (hd i)).symm
    rw [hP, hE, lg, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, Complex.ofReal_prod]
    ring

end GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
