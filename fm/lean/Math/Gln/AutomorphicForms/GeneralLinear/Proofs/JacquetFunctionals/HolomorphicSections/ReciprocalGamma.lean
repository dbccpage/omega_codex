import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootConstantBol

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReciprocalGammaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

def G (u : ℂ) : ℂ := (Gamma u)⁻¹

lemma G_diff : Differentiable ℂ G := by
  have := Complex.differentiable_one_div_Gamma
  exact this

lemma G_rec (u : ℂ) : G u = u * G (u + 1) := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one u

lemma G_zero (m : ℕ) : G (-(m : ℂ)) = 0 := by unfold G; rw [Complex.Gamma_neg_nat_eq_zero, _root_.inv_zero]

lemma G_der (m : ℕ) : deriv G (-(m : ℂ)) ≠ 0 := by
  have hrec : ∀ u, deriv G u = G (u + 1) + u * deriv G (u + 1) := by
    intro u
    have h1 : HasDerivAt (fun v => v * G (v + 1)) (1 * G (u + 1) + u * deriv G (u + 1)) u := by
      have h2 : HasDerivAt (fun v => G (v + 1)) (deriv G (u + 1)) u := by
        have := (G_diff (u + 1)).hasDerivAt.comp_add_const u 1
        exact this
      exact (hasDerivAt_id u).mul h2
    have e : G = fun v => v * G (v + 1) := funext G_rec
    rw [one_mul] at h1
    conv_lhs => rw [e]
    exact h1.deriv
  induction m with
  | zero =>
    rw [hrec]
    simp [G]
  | succ m ih =>
    rw [hrec]
    have e : -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) := by push_cast; ring
    rw [e, G_zero, zero_add]
    refine mul_ne_zero ?_ ih
    rw [neg_ne_zero]
    exact_mod_cast Nat.succ_ne_zero m

theorem main : ReciprocalGammaFactorSimpleZeros := by
  intro i z h0
  have hd : ¬ dd ℂ = 1 := by
    have : dd ℂ = 2 := Complex.finrank_real_complex
    rw [this]; norm_num
  set w : ℂ := 1 - z + ((wt ℂ (-i) : ℕ) : ℂ) / 2 with hw
  set κ : ℂ := I ^ (-(wt ℂ i : ℤ)) with hκ
  have hκ0 : κ ≠ 0 := zpow_ne_zero _ Complex.I_ne_zero
  have hE0 : ∀ u : ℂ, (2 * (2 * (Real.pi : ℂ)) ^ (-u))⁻¹ ≠ 0 := by
    intro u
    refine inv_ne_zero (mul_ne_zero two_ne_zero ?_)
    rw [Complex.cpow_def_of_ne_zero (by simp [Real.pi_ne_zero])]
    exact Complex.exp_ne_zero _
  have hF : ∀ s : ℂ, iR ℂ (i, z + s) = κ * ((2 * (2 * (Real.pi : ℂ)) ^ (-(w - s)))⁻¹ * G (w - s)) := by
    intro s
    unfold iR iL
    rw [if_neg hd, Complex.Gammaℂ_def, _root_.mul_inv]
    have : (-(i, z + s).1, 1 - (i, z + s).2).2 + ((wt ℂ (-(i, z + s).1, 1 - (i, z + s).2).1 : ℕ) : ℂ) / 2 = w - s := by
      show 1 - (z + s) + ((wt ℂ (-i) : ℕ) : ℂ) / 2 = w - s
      rw [hw]; ring
    rw [this]
    rfl
  have hGw : G w = 0 := by
    have := hF 0
    rw [add_zero, h0, sub_zero] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h hκ0
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (hE0 w)
      · exact h'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, w = -(m : ℂ) := by
    unfold G at hGw
    exact (Complex.Gamma_eq_zero_iff w).mp (inv_eq_zero.mp hGw)
  have hsub : HasDerivAt (fun s : ℂ => w - s) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_sub w
  have hG : HasDerivAt (fun s : ℂ => G (w - s)) (deriv G w * -1) 0 := by
    have h1 : HasDerivAt G (deriv G w) (w - 0) := by rw [sub_zero]; exact (G_diff w).hasDerivAt
    exact h1.comp 0 hsub
  have hEd : DifferentiableAt ℂ (fun s : ℂ => (2 * (2 * (Real.pi : ℂ)) ^ (-(w - s)))⁻¹) 0 := by
    refine DifferentiableAt.inv ?_ (fun h => hE0 (w - 0) (by rw [h, _root_.inv_zero]))
    refine (differentiableAt_const _).mul ?_
    exact (differentiableAt_const _).cpow (hsub.differentiableAt.neg) (Or.inl (by simp [Real.pi_pos]))
  have hP := (hEd.hasDerivAt.mul hG).const_mul κ
  simp only [hF]
  have hP' : deriv (fun s : ℂ => κ * ((2 * (2 * (Real.pi : ℂ)) ^ (-(w - s)))⁻¹ * G (w - s))) 0 = _ := hP.deriv
  rw [hP']
  simp only [sub_zero, hGw, mul_zero, zero_add]
  rw [hm]
  exact mul_ne_zero hκ0 (mul_ne_zero (hE0 _) (mul_ne_zero (G_der m) (by norm_num)))

end GeneralLinearForms.Proofs₂.ReciprocalGammaFunction
