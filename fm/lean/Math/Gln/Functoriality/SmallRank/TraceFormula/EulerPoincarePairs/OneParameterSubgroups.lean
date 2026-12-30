import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
section
open Matrix Complex
open AutomorphicRepresentationsGL (matrixExpGL lieDerivativeAlong SmoothG)
open AutomorphicRepresentationsGL.CM (LieDerivativeGL mv exp_eq expG_add expG_zero hasDerivAt_lieDerivativeGL)
noncomputable section
namespace QuaternionJacquetLanglands
namespace OneParameterSubgroups
abbrev mH : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
abbrev mX : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
abbrev mW : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
abbrev mN : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
theorem exp_H (t : ℝ) : (matrixExpGL mH t).val = !![Real.exp t, 0; 0, Real.exp (-t)] := by
  refine exp_eq (γ := fun t : ℝ => !![Real.exp t, 0; 0, Real.exp (-t)]) (by simp [one_fin_two]) (fun s a b => ?_) t
  have a2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hasDerivAt_const]
  · exact Real.hasDerivAt_exp s
  · exact a2
theorem exp_X (t : ℝ) : (matrixExpGL mX t).val = !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t] := by
  refine exp_eq (γ := fun t : ℝ => !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t]) (by simp [one_fin_two])
    (fun s a b => ?_) t
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact Real.hasDerivAt_cosh s
  · exact Real.hasDerivAt_sinh s
  · exact Real.hasDerivAt_sinh s
  · exact Real.hasDerivAt_cosh s
theorem exp_W (t : ℝ) : matrixExpGL mW t = rot t := Units.ext (by
  refine exp_eq (γ := fun t : ℝ => !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t]) (by simp [one_fin_two])
    (fun s a b => ?_) t
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact Real.hasDerivAt_cos s
  · exact Real.hasDerivAt_sin s
  · exact (Real.hasDerivAt_sin s).neg
  · exact Real.hasDerivAt_cos s)
theorem exp_N (t : ℝ) : matrixExpGL mN t = nx t := Units.ext (by
  refine exp_eq (γ := fun t : ℝ => !![1, t; 0, 1]) (by simp [one_fin_two]) (fun s a b => ?_) t
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hasDerivAt_const]
  exact hasDerivAt_id s)
theorem exp_D (t : ℝ) : matrixExpGL mH t = dg 0 t := Units.ext (by
  rw [exp_H]; simp [dg])
theorem det_H (t : ℝ) : (matrixExpGL mH t).val.det = 1 := by
  rw [exp_H, det_fin_two_of, ← Real.exp_add]; simp
theorem det_X (t : ℝ) : (matrixExpGL mX t).val.det = 1 := by
  rw [exp_X, det_fin_two_of]; nlinarith [Real.cosh_sq t]
theorem const_of {Φ : RealGL2 → ℂ} (hs : SmoothG Φ) {Y : Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ g, LieDerivativeGL Y Φ g = 0) (g : RealGL2) (t : ℝ) :
    Φ (g * matrixExpGL Y t) = Φ g := by
  have d (s : ℝ) : HasDerivAt (fun t => Φ (g * matrixExpGL Y t)) 0 s := by
    have h1 := hasDerivAt_lieDerivativeGL hs Y (g * matrixExpGL Y s)
    rw [h] at h1
    have h2 : HasDerivAt (fun τ => Φ (g * matrixExpGL Y s * matrixExpGL Y τ)) 0 (s - s) := by simpa using h1
    refine (h2.comp_sub_const s s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    show Φ (g * matrixExpGL Y x) = Φ (g * matrixExpGL Y s * matrixExpGL Y (x - s))
    rw [mul_assoc, ← expG_add]; simp
  have := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  simpa [expG_zero] using this
theorem eq_zero_of_add_I_mul_div_two_eq_zero {A B : ℂ} (h1 : (A + 1 * I * B) / 2 = 0) (h2 : (A + -1 * I * B) / 2 = 0) : A = 0 ∧ B = 0 := by
  have hA : A = 0 := by linear_combination h1 + h2
  have hB : I * B = 0 := by linear_combination h1 - h2
  exact ⟨hA, (mul_eq_zero.1 hB).resolve_left I_ne_zero⟩
theorem det_dec {e : Bool} {x s r θ : ℝ} {h : RealGL2} (hh : h = (if e then eta else 1) * nx x * dg s r * rot θ)
    (hd : h.val.det = 1) : e = false ∧ s = 0 := by
  have d1 : (nx x).val.det = 1 := by simp [nx, det_fin_two_of]
  have d2 : (dg s r).val.det = Real.exp s := by
    simp only [dg, GeneralLinearGroup.val_mkOfDetNeZero, det_fin_two_of, mul_zero, sub_zero, ← Real.exp_add]
    congr 1; ring
  have d3 : (rot θ).val.det = 1 := by
    simp only [rot, GeneralLinearGroup.val_mkOfDetNeZero, det_fin_two_of]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have d4 : (eta).val.det = -1 := by simp [eta, det_fin_two_of]
  subst hh
  cases e
  · simp only [Units.val_mul, det_mul, d1, d2, d3, Bool.false_eq_true, if_false, Units.val_one, det_one] at hd
    exact ⟨rfl, by simpa using hd⟩
  · simp only [Units.val_mul, det_mul, d1, d2, d3, d4, if_true] at hd
    have := Real.exp_pos s
    linarith
end OneParameterSubgroups
open OneParameterSubgroups in
theorem unipotentInvariance_holds (S : RealGL2BasicProperties) : UnipotentInvariance := by
  intro Φ hs hw h1 h2 g h hd
  have hHX (g : RealGL2) : LieDerivativeGL mH Φ g = 0 ∧ LieDerivativeGL mX Φ g = 0 :=
    eq_zero_of_add_I_mul_div_two_eq_zero (congrFun h1 g) (congrFun h2 g)
  have hW (g : RealGL2) : LieDerivativeGL mW Φ g = 0 := by
    have : (fun t : ℝ => Φ (g * (MonoidHom.id RealGL2) (matrixExpGL mW t))) = fun _ => Φ g := funext fun t => by
      have := hw g t
      simpa [exp_W] using this
    show deriv _ 0 = 0
    rw [this]; simp
  have hN (g : RealGL2) : LieDerivativeGL mN Φ g = 0 := by
    obtain ⟨F, hF⟩ := hs
    have hr : AutomorphicRepresentationsGL.CM.Rep Φ F := hF
    have e : mv (g.val * mN) = (1 / 2 : ℝ) • (mv (g.val * mX) + mv (g.val * mW)) := by
      have e0 : mN = (1 / 2 : ℝ) • (mX + mW) := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp <;> norm_num
      rw [e0, Matrix.mul_smul, Matrix.mul_add, map_smul, map_add]
    have a1 := (hHX g).2
    have a2 := hW g
    rw [hr.lieDerivativeGL_eq_fderiv] at a1 a2 ⊢
    rw [e, map_smul, map_add, a1, a2]; simp
  obtain ⟨e, x, s, r, θ, hh⟩ := S.2.2.1 h
  obtain ⟨rfl, rfl⟩ := det_dec hh hd
  have c1 := const_of hs hN g x
  have c2 := const_of hs (fun g => (hHX g).1) (g * nx x) r
  have c3 := hw (g * nx x * dg 0 r) θ
  rw [exp_N] at c1
  rw [exp_D] at c2
  simp only [MonoidHom.id_apply] at c3
  rw [hh]
  simp only [Bool.false_eq_true, if_false, one_mul]
  calc Φ (g * (nx x * dg 0 r * rot θ)) = Φ (g * nx x * dg 0 r * rot θ) := by simp only [mul_assoc]
    _ = Φ g := by rw [c3, c2, c1]; simp
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate
open Matrix Complex MeasureTheory
open AutomorphicRepresentationsGL (matrixExpGL lieDerivativeAlong SmoothG)
noncomputable section
namespace QuaternionJacquetLanglands
namespace OneParameterSubgroups
structure Pth (γ : ℝ → RealGL2) (g : RealGL2) (D : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  z : γ 0 = g
  d : ∀ t, (γ t).val.det = g.val.det
  h : ∀ a b, HasDerivAt (fun t => (γ t).val a b) (D a b) 0
def ud (g : RealGL2) (D : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((g.val 0 0 - g.val 1 1) * (D 0 0 - D 1 1) + (g.val 0 1 + g.val 1 0) * (D 0 1 + D 1 0)) / (2 * g.val.det)
def cd (D : Matrix (Fin 2) (Fin 2) ℝ) : ℂ := (((D 0 0 + D 1 1 : ℝ) : ℂ) - ((D 0 1 - D 1 0 : ℝ) : ℂ) * I) / 2
theorem conj_pp_eq (g : RealGL2) : conj (pp g) =
    (((g.val 0 0 + g.val 1 1 : ℝ) : ℂ) - ((g.val 0 1 - g.val 1 0 : ℝ) : ℂ) * I) / 2 := by
  simp only [pp, map_div₀, map_add, map_mul, conj_ofReal, conj_I, Complex.conj_ofNat]
  simp [sub_eq_add_neg]
theorem nq (g : RealGL2) : ‖qq g‖ ^ 2 = ((g.val 0 0 - g.val 1 1) * (g.val 0 0 - g.val 1 1) +
    (g.val 0 1 + g.val 1 0) * (g.val 0 1 + g.val 1 0)) / 4 := by
  rw [← normSq_eq_norm_sq, qq, normSq_div, normSq_add_mul_I]
  simp [normSq_apply]; ring
theorem np (g : RealGL2) : ‖pp g‖ ^ 2 = ((g.val 0 0 + g.val 1 1) * (g.val 0 0 + g.val 1 1) +
    (g.val 0 1 - g.val 1 0) * (g.val 0 1 - g.val 1 0)) / 4 := by
  rw [← normSq_eq_norm_sq, pp, normSq_div, normSq_add_mul_I]
  simp [normSq_apply]; ring
theorem dt (g : RealGL2) : g.val.det = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := det_fin_two _
theorem norm_pp_sq_eq_det_mul {g : RealGL2} (h : g.val.det ≠ 0) : ‖pp g‖ ^ 2 = g.val.det * (1 + uu g) := by
  rw [uu, mul_add, mul_one, mul_div_cancel₀ _ h, np, nq, dt]; ring
theorem uu_nonneg_of_det_pos {g : RealGL2} (h : 0 < g.val.det) : 0 ≤ uu g := div_nonneg (by positivity) h.le
theorem Pth.du {γ g D} (P : Pth γ g D) : HasDerivAt (fun t => uu (γ t)) (ud g D) 0 := by
  obtain ⟨rfl, d, h⟩ := P
  have e (t) : uu (γ t) = (((γ t).val 0 0 - (γ t).val 1 1) * ((γ t).val 0 0 - (γ t).val 1 1) +
      ((γ t).val 0 1 + (γ t).val 1 0) * ((γ t).val 0 1 + (γ t).val 1 0)) / 4 / (γ 0).val.det := by
    rw [uu, nq, d]
  simp only [e]
  have h1 := (h 0 0).fun_sub (h 1 1)
  have h2 := (h 0 1).fun_add (h 1 0)
  refine ((((h1.fun_mul h1).add (h2.fun_mul h2)).div_const 4).div_const _).congr_deriv ?_
  simp only [ud]
  by_cases h0 : (γ 0).val.det = 0
  · simp [h0]
  · field_simp
    ring
theorem Pth.cp {γ g D} (P : Pth γ g D) : HasDerivAt (fun t => conj (pp (γ t))) (cd D) 0 := by
  obtain ⟨rfl, d, h⟩ := P
  simp only [conj_pp_eq, cd]
  exact ((((h 0 0).add (h 1 1)).ofReal_comp).sub ((((h 0 1).sub (h 1 0)).ofReal_comp).mul_const I)).div_const 2
section G
variable {G : ℝ × ℝ → ℂ}
def PartialDerivSnd (G : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := fderiv ℝ G x (0, 1)
def WeightedTailCombination (G : ℝ × ℝ → ℂ) (s u : ℝ) : ℂ := (G (s, u) + tl G s u / (1 + u)) / (1 + u)
theorem hG1 (hG : ContDiff ℝ (⊤ : ℕ∞) G) : Differentiable ℝ G := hG.differentiable (by simp)
theorem hGu (hG : ContDiff ℝ (⊤ : ℕ∞) G) (s u : ℝ) : HasDerivAt (fun v => G (s, v)) (PartialDerivSnd G (s, u)) u :=
  ((hG1 hG (s, u)).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u s).prodMk (hasDerivAt_id u)))
theorem slice_int (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) (s : ℝ) :
    Integrable fun v => G (s, v) := by
  have c : Continuous fun v => G (s, v) := hG.continuous.comp (by fun_prop)
  refine c.integrable_of_hasCompactSupport (HasCompactSupport.intro (hc.isCompact.image continuous_snd) fun x hx => ?_)
  exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩
theorem hasDerivAt_tl (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) (s u : ℝ) :
    HasDerivAt (tl G s) (-G (s, u)) u := by
  have c : Continuous fun v => G (s, v) := hG.continuous.comp (by fun_prop)
  have i := slice_int hG hc s
  have e : tl G s = fun v => (∫ t in Set.Ioi (0 : ℝ), G (s, t)) - ∫ t in (0 : ℝ)..v, G (s, t) := funext fun v => by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' i.integrableOn i.integrableOn, sub_sub_cancel]; rfl
  rw [e]
  exact (c.integral_hasStrictDerivAt 0 u).hasDerivAt.const_sub _
theorem Wf_d (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (WeightedTailCombination G s) ((PartialDerivSnd G (s, u) - 2 * WeightedTailCombination G s u) / (1 + u)) u := by
  have hD : HasDerivAt (fun v : ℝ => (1 : ℂ) + v) 1 u := (ofRealCLM.hasDerivAt (x := u)).const_add 1
  have h0 : (1 : ℂ) + u ≠ 0 := by
    have : ((1 + u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    simpa using this
  refine (((hGu hG s u).fun_add ((hasDerivAt_tl hG hc s u).fun_div hD h0)).fun_div hD h0).congr_deriv ?_
  simp only [WeightedTailCombination]
  field_simp
  ring
theorem f0_eq {h : RealGL2} (hd : 0 < h.val.det) : fG G false h = G (ls h, uu h) := by simp [fG, hd]
theorem f2_eq {h : RealGL2} (hd : 0 < h.val.det) :
    fG G true h = WeightedTailCombination G (ls h) (uu h) * (conj (pp h) ^ 2 / (h.val.det : ℂ)) := by
  have h1 : ((‖pp h‖ ^ 2 : ℝ) : ℂ) = h.val.det * (1 + uu h) := by rw [norm_pp_sq_eq_det_mul hd.ne']; push_cast; ring
  have h2 : (1 : ℂ) + uu h ≠ 0 := by
    have : ((1 + uu h : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by have := uu_nonneg_of_det_pos hd; positivity)
    simpa using this
  have h3 : (h.val.det : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
  simp only [fG, hd, if_true, WeightedTailCombination, h1]
  field_simp
theorem f_neg {h : RealGL2} (hd : ¬ 0 < h.val.det) (b) : fG G b h = 0 := by simp [fG, hd]
theorem Pth.additiveMap_eq_along_path {γ g D} (P : Pth γ g D) (t) : ls (γ t) = ls g := by simp only [ls, P.d]
theorem Pth.f0 {γ g D} (P : Pth γ g D) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hd : 0 < g.val.det) :
    HasDerivAt (fun t => fG G false (γ t)) ((ud g D : ℂ) * PartialDerivSnd G (ls g, uu g)) 0 := by
  have e (t) : fG G false (γ t) = G (ls g, uu (γ t)) := by
    rw [f0_eq (by rw [P.d]; exact hd), P.additiveMap_eq_along_path]
  simp only [e]
  have : HasDerivAt (fun t => G (ls g, uu (γ t))) (ud g D • PartialDerivSnd G (ls g, uu g)) 0 :=
    (hGu hG (ls g) (uu g)).scomp_of_eq (0 : ℝ) P.du (by rw [P.z])
  simpa only [real_smul] using this
theorem Pth.f2 {γ g D} (P : Pth γ g D) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) (hd : 0 < g.val.det) :
    HasDerivAt (fun t => fG G true (γ t)) ((ud g D : ℂ) * ((PartialDerivSnd G (ls g, uu g) - 2 * WeightedTailCombination G (ls g) (uu g)) / (1 + uu g)) *
      (conj (pp g) ^ 2 / (g.val.det : ℂ)) + WeightedTailCombination G (ls g) (uu g) * (2 * conj (pp g) * cd D / (g.val.det : ℂ))) 0 := by
  have e (t) : fG G true (γ t) = WeightedTailCombination G (ls g) (uu (γ t)) * (conj (pp (γ t)) ^ 2 / (g.val.det : ℂ)) := by
    rw [f2_eq (by rw [P.d]; exact hd), P.additiveMap_eq_along_path, P.d]
  simp only [e]
  have h2 : HasDerivAt (fun t => WeightedTailCombination G (ls g) (uu (γ t)))
      (ud g D • ((PartialDerivSnd G (ls g, uu g) - 2 * WeightedTailCombination G (ls g) (uu g)) / (1 + uu g))) 0 :=
    (Wf_d hG hc (ls g) (uu_nonneg_of_det_pos hd)).scomp_of_eq (0 : ℝ) P.du (by rw [P.z])
  have h3 := (P.cp.fun_mul P.cp).div_const (g.val.det : ℂ)
  refine (h2.fun_mul (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only [sq]))).congr_deriv ?_
  simp only [P.z, real_smul]
  ring
end G
end OneParameterSubgroups
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate
open Matrix Complex
open AutomorphicRepresentationsGL (matrixExpGL lieDerivativeAlong SmoothG)
open AutomorphicRepresentationsGL.CM (mv curve expG_zero expG_val)
noncomputable section
namespace QuaternionJacquetLanglands
namespace OneParameterSubgroups
theorem pR (g : RealGL2) {Y} (hY : ∀ t, (matrixExpGL Y t).val.det = 1) : Pth (fun t => g * matrixExpGL Y t) g (g.val * Y) :=
  ⟨by simp [expG_zero], fun t => by simp [det_mul, hY], fun a b => by
    have := hasDerivAt_pi.1 (hasDerivAt_pi.1 (curve g 1 Y) a) b
    simp only [mul_one, Units.val_one] at this
    exact this⟩
theorem exp_neg' (Y : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : matrixExpGL Y (-t) = matrixExpGL (-Y) t := Units.ext (by
  simp [expG_val])
theorem pL (g : RealGL2) {Y} (hY : ∀ t, (matrixExpGL Y t).val.det = 1) :
    Pth (fun t => matrixExpGL Y (-t) * g) g (-(Y * g.val)) :=
  ⟨by simp [expG_zero], fun t => by simp [det_mul, hY], fun a b => by
    have := hasDerivAt_pi.1 (hasDerivAt_pi.1 (curve 1 g (-Y)) a) b
    simp only [one_mul, Units.val_one, Matrix.neg_mul, ← exp_neg'] at this
    exact this⟩
def uH (g : RealGL2) : ℝ := (-(g.val 0 0 * g.val 0 0) + g.val 1 1 * g.val 1 1 + g.val 1 0 * g.val 1 0 -
  g.val 0 1 * g.val 0 1) / (2 * g.val.det)
def uX (g : RealGL2) : ℝ := -(g.val 0 0 * g.val 1 0 + g.val 0 1 * g.val 1 1) / g.val.det
theorem ud_neg_mH_mul (g : RealGL2) : ud g (-(mH * g.val)) = uH g := by
  simp only [ud, uH, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]; simp; ring
theorem ud_neg_mX_mul (g : RealGL2) : ud g (-(mX * g.val)) = uX g := by
  simp only [ud, uX, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]; simp; ring
theorem ud_mul_mH (g : RealGL2) : ud g (g.val * mH) = (g.val 0 0 * g.val 0 0 - g.val 1 1 * g.val 1 1 - g.val 0 1 * g.val 0 1 +
    g.val 1 0 * g.val 1 0) / (2 * g.val.det) := by
  simp [ud, Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem ud_mul_mX (g : RealGL2) : ud g (g.val * mX) = (g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1) / g.val.det := by
  simp [ud, Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem cd_mul_mH (g : RealGL2) : cd (g.val * mH) = qq g := by
  simp [cd, qq, Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem cd_mul_mX (g : RealGL2) : cd (g.val * mX) = -I * qq g := by
  simp only [cd, qq, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  linear_combination (((g.val 0 1 : ℂ) + g.val 1 0) / 2) * I_sq
theorem idR (a b c d δ : ℝ) : (((((a * a - d * d - b * b + c * c) / (2 * δ) : ℝ)) : ℂ) +
    1 * I * (((a * b + c * d) / δ : ℝ) : ℂ)) / 2 =
    (((a + d : ℝ) : ℂ) + ((b - c : ℝ) : ℂ) * I) / 2 * ((((a - d : ℝ) : ℂ) + ((b + c : ℝ) : ℂ) * I) / 2) / (δ : ℂ) := by
  push_cast
  linear_combination (-((b : ℂ) * b - c * c) / (4 * δ)) * I_sq
theorem idL (a b c d δ : ℝ) : ((((-(a * a) + d * d + c * c - b * b) / (2 * δ) : ℝ) : ℂ) +
    1 * I * ((-(a * c + b * d) / δ : ℝ) : ℂ)) / 2 =
    -((((a - d : ℝ) : ℂ) + ((b + c : ℝ) : ℂ) * I) / 2 * ((((a + d : ℝ) : ℂ) - ((b - c : ℝ) : ℂ) * I) / 2) / (δ : ℂ)) := by
  push_cast
  linear_combination (-((b : ℂ) * b - c * c) / (4 * δ)) * I_sq
theorem alg {p cp q δ D Gv W u1 u2 : ℂ} (hδ : δ ≠ 0) (hD : D ≠ 0) (hpc : p * cp = δ * D)
    (hU : (u1 + 1 * I * u2) / 2 = p * q / δ) :
    (u1 * ((Gv - 2 * W) / D) * (cp ^ 2 / δ) + W * (2 * cp * q / δ) +
      1 * I * (u2 * ((Gv - 2 * W) / D) * (cp ^ 2 / δ) + W * (2 * cp * (-I * q) / δ))) / 2 = cp * q / δ * Gv := by
  have h1 : (u1 * ((Gv - 2 * W) / D) * (cp ^ 2 / δ) + W * (2 * cp * q / δ) +
      1 * I * (u2 * ((Gv - 2 * W) / D) * (cp ^ 2 / δ) + W * (2 * cp * (-I * q) / δ))) / 2 =
      (u1 + 1 * I * u2) / 2 * ((Gv - 2 * W) / D) * (cp ^ 2 / δ) + W * (2 * cp * q / δ) := by
    linear_combination (-(W * cp * q / δ)) * I_sq
  rw [h1, hU]
  field_simp
  linear_combination (q * cp * (Gv - 2 * W)) * hpc
section G
variable {G : ℝ × ℝ → ℂ}
theorem Pth.neg {γ g D} (P : Pth γ g D) (hd : ¬ 0 < g.val.det) (b) : HasDerivAt (fun t => fG G b (γ t)) 0 0 := by
  have : (fun t => fG G b (γ t)) = fun _ => 0 := funext fun t => f_neg (by rw [P.d]; exact hd) b
  rw [this]; exact hasDerivAt_const _ _
theorem dL_fG_false_of_det_pos (hG : ContDiff ℝ (⊤ : ℕ∞) G) {g : RealGL2} (hd : 0 < g.val.det) (ε : ℂ) :
    dL ε (fG G false) g = (uH g + ε * I * uX g) / 2 * PartialDerivSnd G (ls g, uu g) := by
  have a1 : leftLieDerivative mH (fG G false) g = _ := ((pL g det_H).f0 hG hd).deriv
  have a2 : leftLieDerivative mX (fG G false) g = _ := ((pL g det_X).f0 hG hd).deriv
  rw [ud_neg_mH_mul] at a1
  rw [ud_neg_mX_mul] at a2
  simp only [dL, a1, a2]
  ring
theorem dL_fG_false_eq_zero_of_not_det_pos {g : RealGL2} (hd : ¬ 0 < g.val.det) (ε : ℂ) : dL ε (fG G false) g = 0 := by
  have a1 : leftLieDerivative mH (fG G false) g = _ := ((pL g det_H).neg hd false).deriv
  have a2 : leftLieDerivative mX (fG G false) g = _ := ((pL g det_X).neg hd false).deriv
  simp only [dL, a1, a2]
  simp
theorem dS_fG_true_eq_zero_of_not_det_pos {g : RealGL2} (hd : ¬ 0 < g.val.det) : dS (MonoidHom.id _) 1 (fG G true) g = 0 := by
  have a1 : lieDerivativeAlong (MonoidHom.id RealGL2) mH (fG G true) g = _ := ((pR g det_H).neg hd true).deriv
  have a2 : lieDerivativeAlong (MonoidHom.id RealGL2) mX (fG G true) g = _ := ((pR g det_X).neg hd true).deriv
  simp only [dS, a1, a2]
  simp
theorem one_u {g : RealGL2} (hd : 0 < g.val.det) : (1 : ℂ) + uu g ≠ 0 := by
  have : ((1 + uu g : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by have := uu_nonneg_of_det_pos hd; positivity)
  simpa using this
theorem linearPart_mul_conj {g : RealGL2} (hd : 0 < g.val.det) : pp g * conj (pp g) = g.val.det * (1 + uu g) := by
  rw [mul_conj, normSq_eq_norm_sq, norm_pp_sq_eq_det_mul hd.ne']; push_cast; ring
def ee (G : ℝ × ℝ → ℂ) (g : RealGL2) : ℂ :=
  if 0 < g.val.det then -(qq g * conj (pp g) / (g.val.det : ℂ)) * PartialDerivSnd G (ls g, uu g) else 0
theorem dL_one_fG_false (hG : ContDiff ℝ (⊤ : ℕ∞) G) : dL 1 (fG G false) = ee G := funext fun g => by
  by_cases hd : 0 < g.val.det
  · rw [dL_fG_false_of_det_pos hG hd, ee, if_pos hd, uH, uX, idL, conj_pp_eq]
    rfl
  · rw [dL_fG_false_eq_zero_of_not_det_pos hd, ee, if_neg hd]
theorem dS_one_fG_true (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) : dS (MonoidHom.id _) 1 (fG G true) = -ee G := funext fun g => by
  by_cases hd : 0 < g.val.det
  · have a1 : lieDerivativeAlong (MonoidHom.id RealGL2) mH (fG G true) g = _ := ((pR g det_H).f2 hG hc hd).deriv
    have a2 : lieDerivativeAlong (MonoidHom.id RealGL2) mX (fG G true) g = _ := ((pR g det_X).f2 hG hc hd).deriv
    rw [cd_mul_mH] at a1
    rw [cd_mul_mX] at a2
    simp only [dS, a1, a2, Pi.neg_apply, ee, if_pos hd]
    rw [alg (ofReal_ne_zero.2 hd.ne') (one_u hd) (linearPart_mul_conj hd)]
    · ring
    · rw [ud_mul_mH, ud_mul_mX, idR]
      rfl
  · simp [dS_fG_true_eq_zero_of_not_det_pos hd, ee, if_neg hd]
end G
end OneParameterSubgroups
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate
open Matrix Complex
open SimpleTraceFormula (adj)
open AutomorphicRepresentationsGL (matrixExpGL lieDerivativeAlong SmoothG)
open AutomorphicRepresentationsGL.CM (LieDerivativeGL hasDerivAt_lieDerivativeGL expG_zero expG_neg exp_cont)
noncomputable section
namespace QuaternionJacquetLanglands
namespace OneParameterSubgroups
theorem rot_det (θ : ℝ) : (rot θ).val.det = 1 := by
  simp only [rot, GeneralLinearGroup.val_mkOfDetNeZero, det_fin_two_of]
  nlinarith [Real.sin_sq_add_cos_sq θ]
theorem rot_ent (θ : ℝ) : (rot θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl
theorem ex_eq (θ : ℝ) : cexp (θ * I) = Real.cos θ + Real.sin θ * I := by
  rw [exp_mul_I, ofReal_cos, ofReal_sin]
theorem pp_mul_rot₂ (g : RealGL2) (θ : ℝ) : pp (g * rot θ) = cexp (θ * I) * pp g := by
  simp only [pp, ex_eq, Units.val_mul, rot_ent, Matrix.mul_apply, Fin.sum_univ_two]
  generalize Real.cos θ = C, Real.sin θ = D
  simp
  linear_combination (-((g.val 0 1 : ℂ) - g.val 1 0) * D / 2) * I_sq
theorem qq_mul_rot₂ (g : RealGL2) (θ : ℝ) : qq (g * rot θ) = cexp (θ * I) * qq g := by
  simp only [qq, ex_eq, Units.val_mul, rot_ent, Matrix.mul_apply, Fin.sum_univ_two]
  generalize Real.cos θ = C, Real.sin θ = D
  simp
  linear_combination (-((g.val 0 1 : ℂ) + g.val 1 0) * D / 2) * I_sq
theorem pp_rot_mul₂ (g : RealGL2) (θ : ℝ) : pp (rot θ * g) = cexp (θ * I) * pp g := by
  simp only [pp, ex_eq, Units.val_mul, rot_ent, Matrix.mul_apply, Fin.sum_univ_two]
  generalize Real.cos θ = C, Real.sin θ = D
  simp
  linear_combination (-((g.val 0 1 : ℂ) - g.val 1 0) * D / 2) * I_sq
theorem qq_rot_mul₂ (g : RealGL2) (θ : ℝ) : qq (rot θ * g) = cexp (-(θ * I)) * qq g := by
  have : cexp (-(θ * I)) = Real.cos θ - Real.sin θ * I := by
    rw [← neg_mul, ← ofReal_neg, ex_eq]; simp [sub_eq_add_neg]
  rw [this]
  simp only [qq, Units.val_mul, rot_ent, Matrix.mul_apply, Fin.sum_univ_two]
  generalize Real.cos θ = C, Real.sin θ = D
  simp
  linear_combination (((g.val 0 1 : ℂ) + g.val 1 0) * D / 2) * I_sq
section G
variable {G : ℝ × ℝ → ℂ}
theorem ee_rot_mul_mul_rot (a b : ℝ) (g : RealGL2) :
    ee G (rot a * g * rot b) = cexp (-((((2 : ℤ) : ℂ) * a + ((0 : ℤ) : ℂ) * b) * I)) * ee G g := by
  have hdet : (rot a * g * rot b).val.det = g.val.det := by
    simp [Units.val_mul, det_mul, rot_det]
  have hp : pp (rot a * g * rot b) = cexp (b * I) * (cexp (a * I) * pp g) := by rw [pp_mul_rot₂, pp_rot_mul₂]
  have hq : qq (rot a * g * rot b) = cexp (b * I) * (cexp (-(a * I)) * qq g) := by rw [qq_mul_rot₂, qq_rot_mul₂]
  have nrm : ‖qq (rot a * g * rot b)‖ = ‖qq g‖ := by
    rw [hq, norm_mul, norm_mul, norm_exp_ofReal_mul_I, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]; simp
  have hu : uu (rot a * g * rot b) = uu g := by simp only [uu, hdet, nrm]
  have hl : ls (rot a * g * rot b) = ls g := by simp only [ls, hdet]
  have cj (θ : ℝ) : conj (cexp (θ * I)) = cexp (-(θ * I)) := by
    rw [← exp_conj]; simp
  simp only [ee, hdet, hu, hl]
  split_ifs with hd
  · rw [hp, hq, map_mul, map_mul, cj, cj]
    have e1 : cexp (-((((2 : ℤ) : ℂ) * a + ((0 : ℤ) : ℂ) * b) * I)) = cexp (-(a * I)) * cexp (-(a * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : cexp (b * I) * cexp (-(b * I)) = 1 := by rw [← Complex.exp_add]; simp
    rw [e1]
    have e3 : cexp (a * I) * cexp (-(a * I)) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (-(qq g * conj (pp g) / (g.val.det : ℂ)) * PartialDerivSnd G (ls g, uu g) *
      cexp (-(a * I)) * cexp (-(a * I))) * e2
  · simp
theorem continuous_ee₂ (hG : ContDiff ℝ (⊤ : ℕ∞) G) : Continuous (ee G) := by
  have ce (a b) : Continuous fun g : RealGL2 => g.val a b := Units.continuous_val.matrix_elem a b
  have cdt : Continuous fun g : RealGL2 => g.val.det := Units.continuous_val.matrix_det
  have cp : Continuous pp := by
    unfold pp
    exact (((continuous_ofReal.comp ((ce 0 0).add (ce 1 1))).add
      ((continuous_ofReal.comp ((ce 0 1).sub (ce 1 0))).mul continuous_const))).div_const 2
  have cq : Continuous qq := by
    unfold qq
    exact (((continuous_ofReal.comp ((ce 0 0).sub (ce 1 1))).add
      ((continuous_ofReal.comp ((ce 0 1).add (ce 1 0))).mul continuous_const))).div_const 2
  have cG : Continuous (PartialDerivSnd G) := (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  refine continuous_iff_continuousAt.2 fun g => ?_
  rcases lt_or_gt_of_ne (Matrix.GeneralLinearGroup.det_ne_zero g) with hd | hd
  · have : ee G =ᶠ[nhds g] fun _ => 0 := by
      have hd' : g ∈ {h : RealGL2 | h.val.det < 0} := hd
      filter_upwards [(isOpen_lt cdt continuous_const).mem_nhds hd'] with h hh
      exact if_neg (not_lt.2 (le_of_lt hh))
    exact (continuousAt_const).congr this.symm
  · have hn : g.val.det ≠ 0 := hd.ne'
    have hls : ContinuousAt ls g := cdt.continuousAt.log hn
    have huu : ContinuousAt uu g := by
      unfold uu
      exact ((cq.norm.pow 2).continuousAt).div cdt.continuousAt hn
    have hc : ContinuousAt (fun h : RealGL2 => PartialDerivSnd G (ls h, uu h)) g :=
      ContinuousAt.comp (f := fun h : RealGL2 => (ls h, uu h)) cG.continuousAt (hls.prodMk huu)
    have hm : ContinuousAt (fun h : RealGL2 => -(qq h * conj (pp h) / (h.val.det : ℂ)) * PartialDerivSnd G (ls h, uu h)) g :=
      (((cq.mul (continuous_conj.comp cp)).continuousAt.div
        (continuous_ofReal.comp cdt).continuousAt (ofReal_ne_zero.2 hn)).neg).mul hc
    have : ee G =ᶠ[nhds g] fun h : RealGL2 => -(qq h * conj (pp h) / (h.val.det : ℂ)) * PartialDerivSnd G (ls h, uu h) := by
      have hd' : g ∈ {h : RealGL2 | 0 < h.val.det} := hd
      filter_upwards [(isOpen_lt continuous_const cdt).mem_nhds hd'] with h hh
      exact if_pos hh
    exact hm.congr this.symm
theorem lieL_eq_zero_of_notMem_tsupport {f : RealGL2 → ℂ} {g : RealGL2} (h : g ∉ tsupport f) (Y) : leftLieDerivative Y f g = 0 := by
  have c : ContinuousAt (fun t : ℝ => matrixExpGL Y (-t) * g) 0 :=
    (((exp_cont Y).comp continuous_neg).mul continuous_const).continuousAt
  have : (fun t : ℝ => f (matrixExpGL Y (-t) * g)) =ᶠ[nhds 0] fun _ => 0 := by
    have : ∀ᶠ t in nhds (0 : ℝ), matrixExpGL Y (-t) * g ∈ (tsupport f)ᶜ :=
      c.eventually_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds (by simpa [expG_zero] using h))
    exact this.mono fun t ht => image_eq_zero_of_notMem_tsupport ht
  rw [leftLieDerivative, this.deriv_eq]; simp
theorem hasCompactSupport_ee (hG : ContDiff ℝ (⊤ : ℕ∞) G) (h : HasCompactSupport (fG G false)) : HasCompactSupport (ee G) := by
  refine HasCompactSupport.of_support_subset_isCompact h.isCompact fun g hg => ?_
  by_contra hn
  apply hg
  rw [← dL_one_fG_false hG, dL, lieL_eq_zero_of_notMem_tsupport hn, lieL_eq_zero_of_notMem_tsupport hn]
  simp
theorem lieL_adjoint {f : RealGL2 → ℂ} (hs : SmoothG f) (Y) (x : RealGL2) : leftLieDerivative Y (adj f) x = conj (LieDerivativeGL Y f x⁻¹) := by
  have e : (fun t : ℝ => adj f (matrixExpGL Y (-t) * x)) = fun t => star (f (x⁻¹ * matrixExpGL Y t)) := funext fun t => by
    simp only [adj, _root_.mul_inv_rev, expG_neg, inv_inv]; rfl
  rw [leftLieDerivative, e]
  exact (hasDerivAt_lieDerivativeGL hs Y x⁻¹).star.deriv
theorem eta_ent (g : RealGL2) : (eta * g * eta).val = !![g.val 0 0, -g.val 0 1; -g.val 1 0, g.val 1 1] := by
  ext a b
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, eta, GeneralLinearGroup.val_mkOfDetNeZero]
  fin_cases a <;> fin_cases b <;> simp
theorem dL_neg_one_eq_dL_one_eta_conj (hG : ContDiff ℝ (⊤ : ℕ∞) G) (g : RealGL2) : dL (-1) (fG G false) g = dL 1 (fG G false) (eta * g * eta) := by
  have hdet : (eta * g * eta).val.det = g.val.det := by
    rw [eta_ent, dt g, det_fin_two_of]; ring
  have hq : ‖qq (eta * g * eta)‖ ^ 2 = ‖qq g‖ ^ 2 := by
    rw [nq, nq, eta_ent]; simp; ring
  have hu : uu (eta * g * eta) = uu g := by simp only [uu, hdet, hq]
  have hl : ls (eta * g * eta) = ls g := by simp only [ls, hdet]
  by_cases hd : 0 < g.val.det
  · rw [dL_fG_false_of_det_pos hG hd, dL_fG_false_of_det_pos hG (by rwa [hdet]), hu, hl]
    have h1 : uH (eta * g * eta) = uH g := by
      rw [uH, uH, hdet, eta_ent]; simp
    have h2 : uX (eta * g * eta) = -uX g := by
      rw [uX, uX, hdet, eta_ent]; simp; ring
    rw [h1, h2]; push_cast; ring
  · rw [dL_fG_false_eq_zero_of_not_det_pos hd, dL_fG_false_eq_zero_of_not_det_pos (by rwa [hdet])]
end G
end OneParameterSubgroups
open OneParameterSubgroups in
theorem chain (S : RealGL2BasicProperties) : ChainRelation := by
  rintro f ⟨G, hG, hc, hf⟩
  have hCC : IsContinuousCompactSupport₈ G := ⟨hG.continuous, hc⟩
  have hsm : SmoothG (f true) := (S.2.2.2.2.1 f ⟨G, hG, hc, hf⟩).2 true
  rw [hf true] at hsm
  rw [hf false, hf true]
  have hT := S.2.2.2.1 G hCC false
  refine ⟨?_, ?_, ?_, fun g => dL_neg_one_eq_dL_one_eta_conj hG g⟩
  · rw [dL_one_fG_false hG]
    refine ⟨⟨continuous_ee₂ hG, hasCompactSupport_ee hG hT.cc.2⟩, fun g hg => if_neg (not_lt.2 hg.le), fun a b g => ?_⟩
    simpa using ee_rot_mul_mul_rot a b g
  · rw [dL_one_fG_false hG, dS_one_fG_true hG hc, neg_neg]
  · refine funext fun x => ?_
    have h2 : dL 1 (fG G false) x⁻¹ = -dS (MonoidHom.id _) 1 (fG G true) x⁻¹ := by
      rw [dL_one_fG_false hG, dS_one_fG_true hG hc]; simp
    show conj (dL 1 (fG G false) x⁻¹) = -dL (-1) (adj (fG G true)) x
    rw [h2, dL, lieL_adjoint hsm, lieL_adjoint hsm, dS]
    simp only [map_neg, map_div₀, map_add, map_mul, map_one, conj_I, Complex.conj_ofNat]
    ring
end QuaternionJacquetLanglands
end
end
