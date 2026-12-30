import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.RankOne

open Filter Complex MeasureTheory Matrix
open scoped Topology ContDiff ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantCharacterSmoothness
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg
open GeneralLinearForms.Proofs₂.MatrixDerivatives (Sm ex U vl smooth_of_contDiffOn co co_apply realDegree_eq_one_add_im_I)
open GeneralLinearForms.Proofs₂.PeelingRankOne (ccH cc_norm character_exp character_mul₅)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem exp_sq0 (Y : Matrix (Fin n) (Fin n) 𝕜) (h : Y * Y = 0) : NormedSpace.exp Y = 1 + Y := by
  rw [NormedSpace.exp_eq_tsum_rat]
  show ∑' m : ℕ, ((m.factorial : ℚ)⁻¹) • Y ^ m = 1 + Y
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro m hm
    have h2 : 2 ≤ m := by
      have : ¬ m < 2 := by simpa using hm
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [pow_add, pow_two, h, zero_mul, smul_zero]

theorem det_ex (a b : Fin n) (c : 𝕜) (t : ℝ) :
    (dt (ex (single a b c) t)).val = NormedSpace.exp ((t : 𝕜) * if a = b then c else 0) := by
  show (NormedSpace.exp ((t : 𝕜) • single a b c)).det = _
  by_cases h : a = b
  · subst h
    have e : (t : 𝕜) • single a a c = diagonal (Pi.single a ((t : 𝕜) * c)) := by
      rw [smul_single, smul_eq_mul, diagonal_single]
    rw [e, Matrix.exp_diagonal, det_diagonal, if_pos rfl, Finset.prod_eq_single a]
    · rw [Pi.exp_def]; simp
    · intro i _ hi
      rw [Pi.exp_def]; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ a) h
  · rw [if_neg h, mul_zero, NormedSpace.exp_zero, smul_single, exp_sq0 _ (single_mul_single_of_ne _ _ _ _ (Ne.symm h) _)]
    exact det_transvection_of_ne a b h _

theorem determinant_mul_generalLinear (g h : GL (Fin n) 𝕜) : dt (g * h) = dt g * dt h := map_mul _ g h

theorem lieDeriv_character_det (x : CharacterEntry) (a b : Fin n) (c : 𝕜) (g : GL (Fin n) 𝕜) :
    lie (MonoidHom.id _) (single a b c) (fun y : GL (Fin n) 𝕜 => ch x (dt y)) g =
      ch x (dt g) * if a = b then (I * x.1 * (RCLike.im c : ℝ) + x.2 * dd 𝕜 * (RCLike.re c : ℝ)) else 0 := by
  set w : ℂ := if a = b then (I * x.1 * (RCLike.im c : ℝ) + x.2 * dd 𝕜 * (RCLike.re c : ℝ)) else 0 with hw
  have e : (fun t : ℝ => ch x (dt (g * (MonoidHom.id _) (Matrix.isUnit_exp ((t : 𝕜) • single a b c)).unit))) =
      fun t : ℝ => ch x (dt g) * cexp ((t : ℂ) * w) := by
    funext t
    show ch x (dt (g * ex (single a b c) t)) = _
    rw [determinant_mul_generalLinear, character_mul₅, character_exp x _ _ (det_ex a b c t)]
    congr 2
    by_cases h : a = b
    · simp only [hw, if_pos h, RCLike.re_ofReal_mul, RCLike.im_ofReal_mul]; push_cast; ring
    · simp [hw, if_neg h]
  have hd : HasDerivAt (fun t : ℝ => ch x (dt g) * cexp ((t : ℂ) * w)) (ch x (dt g) * w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
    have h2 := h1.cexp.const_mul (ch x (dt g))
    simpa using h2
  rw [lie, e, hd.deriv]

theorem elementaryDeriv_character_det (x : CharacterEntry) (a b : Fin n) (g : GL (Fin n) 𝕜) :
    elementaryLieDerivative (MonoidHom.id _) a b (fun y : GL (Fin n) 𝕜 => ch x (dt y)) g = ch x (dt g) * if a = b then rA 𝕜 x else 0 := by
  rw [elementaryLieDerivative, lieDeriv_character_det, lieDeriv_character_det]
  by_cases h : a = b
  · simp only [if_pos h, RCLike.one_re, RCLike.one_im, RCLike.I_re, rA]
    have hd : ((Module.finrank ℝ 𝕜 : ℕ) : ℂ) = 1 + (RCLike.im (RCLike.I : 𝕜) : ℝ) := realDegree_eq_one_add_im_I
    have hd' : (dd 𝕜 : ℂ) = 1 + (RCLike.im (RCLike.I : 𝕜) : ℝ) := realDegree_eq_one_add_im_I
    rw [hd, hd']
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h0
    · simp [h0]
    · rw [h0]
      have : I * I = -1 := Complex.I_mul_I
      push_cast
      field_simp
      have hI : I ^ 2 = -1 := Complex.I_sq
      linear_combination (-2 * (ch x (dt g)) * x.1) * hI
  · simp [if_neg h]

def G (𝕜 : Type) [RCLike 𝕜] (x : CharacterEntry) (z : ℂ) : ℂ := (z / ‖z‖) ^ x.1 * cexp (x.2 * Real.log (‖z‖ ^ dd 𝕜))

theorem contDiffAt_characterFunction (x : CharacterEntry) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (G 𝕜 x) z := by
  have hn : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖) z := contDiffAt_id.norm ℝ hz
  have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hc : ContDiffAt ℝ ∞ (fun y : ℂ => ((‖y‖ : ℝ) : ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hn
  have hq : ContDiffAt ℝ ∞ (fun y : ℂ => y / (‖y‖ : ℝ)) z := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_id.mul (hc.inv (Complex.ofReal_ne_zero.2 hn0))
  have hq0 : z / (‖z‖ : ℝ) ≠ 0 := div_ne_zero hz (Complex.ofReal_ne_zero.2 hn0)
  have hl : ContDiffAt ℝ ∞ (fun y : ℂ => ((Real.log (‖y‖ ^ dd 𝕜) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z ((hn.pow _).log (pow_ne_zero _ hn0))
  refine ContDiffAt.mul ?_ (contDiffAt_const.mul hl).cexp
  rcases x.1 with m | m
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact hq.pow m
  · simp only [zpow_negSucc]; exact (hq.pow (m + 1)).inv (pow_ne_zero _ hq0)

theorem cc_det (y : Mx n 𝕜) : cc (Matrix.of y).det = (Matrix.of fun a b => co a b y).det := by
  have := (ccH 𝕜).map_det (Matrix.of y)
  exact this

theorem contDiff_det_complexEntries : ContDiff ℝ ∞ fun y : Mx n 𝕜 => (Matrix.of fun a b => co a b y).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => (co (𝕜 := 𝕜) (σ i) i).contDiff)

theorem Sm_ch_comp_dt (x : CharacterEntry) : Sm (fun g : GL (Fin n) 𝕜 => ch x (dt g)) := by
  refine smooth_of_contDiffOn (Ψ := fun y => G 𝕜 x (Matrix.of fun a b => co a b y).det) (fun g => ?_) fun y hy => ?_
  · rw [← cc_det (𝕜 := 𝕜)]
    show ch x (dt g) = G 𝕜 x (cc g.val.det)
    simp only [ch, G, md, cc_norm]; rfl
  · have h0 : (Matrix.of fun a b => co (𝕜 := 𝕜) a b y).det ≠ 0 := by
      rw [← cc_det (𝕜 := 𝕜), ← norm_ne_zero_iff, cc_norm (𝕜 := 𝕜)]; exact norm_ne_zero_iff.2 hy
    exact ((contDiffAt_characterFunction (𝕜 := 𝕜) x h0).comp y (contDiff_det_complexEntries (𝕜 := 𝕜)).contDiffAt).contDiffWithinAt

theorem main : PartialDerivativeRulesOnGroup → DetCharacterShiftsDiagonalOperators := by
  intro hp 𝕜 _ n x
  refine ⟨Sm_ch_comp_dt x, fun f hf a b g => ?_⟩
  have hc := hp 𝕜 n _ (Sm_ch_comp_dt (n := n) (𝕜 := 𝕜) x)
  have h1 := (hc.2.2.1 f hf)
  have hm := hp 𝕜 n _ h1.1
  have hk := elementaryDeriv_character_det x a b g
  rw [hc.2.2.2.2.1 a b g] at hk
  rw [hm.2.2.2.2.1 a b g, (hp 𝕜 n f hf).2.2.2.2.1 a b g]
  simp only [(h1.2.2 _ b g).1]
  have e : (if a = b then rA 𝕜 x * f g else 0) = (if a = b then rA 𝕜 x else 0) * f g := by
    split_ifs <;> simp
  rw [e, mul_add, ← mul_assoc, ← hk, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end GeneralLinearForms.Proofs₂.DeterminantCharacterSmoothness
