import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GaussianIntegrals.HalfLine

open MeasureTheory Set Complex
open scoped Real

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GaussianMomentIntegrals

theorem sym_split (f : ℝ → ℂ) (h1 : IntegrableOn f (Ioi 0)) (h2 : IntegrableOn (fun x => f (-x)) (Ioi 0)) :
    Integrable f ∧ ∫ x, f x = ∫ x in Ioi (0 : ℝ), (f x + f (-x)) := by
  have hI : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2 h2
  have hU : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]; exact ⟨hI, h1⟩
  refine ⟨hU, ?_⟩
  have e1 : ∫ x, f x = (∫ x in Iic 0, f x) + ∫ x in Ioi 0, f x := by
    have := setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hI h1
    rw [Iic_union_Ioi, Measure.restrict_univ] at this; exact this
  have e2 : ∫ x in Ioi 0, f (-x) = ∫ x in Iic 0, f x := by
    have := integral_comp_neg_Ioi 0 f
    rw [neg_zero] at this; exact this
  rw [e1, ← e2, integral_add h1 h2]
  exact add_comm _ _

def fo (j e : ℕ) (u : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ j * (((SignType.sign t : ℝ) : ℂ) ^ e * cexp ((u - 1) * Real.log |t|) * (Real.exp (-π * t ^ 2) : ℂ))

def PowerGaussianIntegrand (z : ℂ) (x : ℝ) : ℂ := cexp (z * Real.log x) * (Real.exp (-π * x ^ 2) : ℂ)

theorem fpos (j e : ℕ) (u : ℂ) (x : ℝ) (hx : 0 < x) :
    fo j e u x = PowerGaussianIntegrand (u + j - 1) x ∧ fo j e u (-x) = (-1) ^ (e + j) * PowerGaussianIntegrand (u + j - 1) x := by
  have hxe : (x : ℂ) ^ j = cexp (j * Real.log x) := by
    rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hx]
  have hsplit : cexp ((u + j - 1) * Real.log x) = cexp (j * Real.log x) * cexp ((u - 1) * Real.log x) := by
    rw [← Complex.exp_add]; ring_nf
  constructor
  · simp only [fo, PowerGaussianIntegrand, sign_pos hx, abs_of_pos hx, SignType.coe_one, Complex.ofReal_one, one_pow, one_mul]
    rw [hxe, hsplit]; ring
  · simp only [fo, PowerGaussianIntegrand, abs_neg, abs_of_pos hx, sign_neg (neg_neg_of_pos hx), SignType.coe_neg, SignType.coe_one,
      neg_sq, Complex.ofReal_neg, Complex.ofReal_one]
    rw [neg_pow, hxe, hsplit, pow_add]; ring

theorem one_var (j e : ℕ) (u : ℂ) (hu : 0 < u.re) :
    Integrable (fo j e u) ∧ ∫ t, fo j e u t = if Even (e + j) then Gammaℝ (u + j) else 0 := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hz : -1 < (u + j - 1).re := by simp; linarith
  have hF : IntegrableOn (PowerGaussianIntegrand (u + j - 1)) (Ioi 0) := intF _ hz
  have h1 : IntegrableOn (fo j e u) (Ioi 0) :=
    hF.congr_fun (fun x hx => ((fpos j e u x hx).1).symm) measurableSet_Ioi
  have h2' : IntegrableOn (fun x => (-1) ^ (e + j) * PowerGaussianIntegrand (u + j - 1) x) (Ioi 0) := hF.const_mul _
  have h2 : IntegrableOn (fun x => fo j e u (-x)) (Ioi 0) :=
    h2'.congr_fun (fun x hx => ((fpos j e u x hx).2).symm) measurableSet_Ioi
  obtain ⟨hI, hE⟩ := sym_split _ h1 h2
  refine ⟨hI, ?_⟩
  rw [hE]
  have h3 : ∫ x in Ioi (0 : ℝ), (fo j e u x + fo j e u (-x)) = (1 + (-1) ^ (e + j)) * ∫ x in Ioi (0 : ℝ), PowerGaussianIntegrand (u + j - 1) x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [(fpos j e u x hx).1, (fpos j e u x hx).2]; ring
  have h4 : ∫ x in Ioi (0 : ℝ), PowerGaussianIntegrand (u + j - 1) x = Gammaℝ (u + j) / 2 :=
    gam_half (u + j) (by simp; linarith)
  rw [h3, h4]
  split_ifs with h
  · rw [h.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; ring

end GeneralLinearForms.GodementJacquet.GaussianMomentIntegrals
