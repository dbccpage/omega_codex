import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModuleNonzero
import Gln.Functoriality.Statements.ArchimedeanParameters.LocalComparison
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
open Complex Matrix
open scoped ComplexConjugate ContDiff Real
noncomputable section
namespace ArchimedeanWeilGroup.DiscreteSeriesRotationTypes
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc SymplecticTransfer ArchimedeanWeilGroup.DiscreteSeriesFourierRotation ArchimedeanWeilGroup.DiscreteSeriesTriangularConj ArchimedeanWeilGroup.DiscreteSeriesPolynomialVectors ArchimedeanWeilGroup.DiscreteSeriesWeightForm ArchimedeanWeilGroup.StandardModuleNonzero
theorem rG_mem_KK (θ : ℝ) : rG θ ∈ MaximalCompactGL ℝ 2 := mem_unitaryMaximalCompact.2 (by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rG, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;> nlinarith [Real.sin_sq_add_cos_sq θ])
theorem eq_rG_of_val_eq_rotation {θ : ℝ} {r : G2} (h : r.val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]) : r = rG θ := Units.ext h
theorem eq_rG_of_isRot {θ : ℝ} {r : G2} (h : IsRot 0 1 θ r) : r = rG θ := Units.ext (by
  ext i j
  rw [h]
  fin_cases i <;> fin_cases j <;> simp [rG])
variable {χ : Fin 2 → ℝ → ℂ} {e e' κ : ℕ} {u : ℂ}
theorem cB2 (h0 : ∀ x, χ 0 x = chR e (u + κ / 2) x) (h1 : ∀ x, χ 1 x = chR e' (u - κ / 2) x) {b : G2} (hb : b.val.BlockTriangular id) :
    cB χ b = chR e ((u - κ / 2 - 1 / 2) + (κ + 1)) (b.val 0 0) * chR e' (u - κ / 2 - 1 / 2) (b.val 1 1) := by
  rw [cB, Fin.prod_univ_two, h0, h1, realCharacter_mul_norm_cpow (tri_ne hb 0), realCharacter_mul_norm_cpow (tri_ne hb 1)]
  congr 2
  · simp [rhoB]; ring
  · simp [rhoB]; ring
def wS (σ : ℂ) (g : G2) : ℂ := (g.val 1 1 : ℂ) - σ * I * (g.val 1 0 : ℂ)
def dT (g : G2) : ℂ := (g.val.det : ℂ)
def fF (e : ℕ) (σ : ℂ) (N : ℕ) (g : G2) : ℂ := dT g ^ e * wS σ g ^ N
theorem pol_F (e : ℕ) (σ : ℂ) (N : ℕ) : Pol (fF e σ N) := by
  have a : Pol (wS σ) := by
    refine (congrArg Pol (funext fun g => ?_)).mp ((pol_e 1 1).add ((Pol.const (-(σ * I))).mul (pol_e 1 0)))
    simp [wS, sub_eq_add_neg]
  have b : Pol dT := by
    refine (congrArg Pol (funext fun g => ?_)).mp (((pol_e 0 0).mul (pol_e 1 1)).add ((Pol.const (-1)).mul ((pol_e 0 1).mul (pol_e 1 0))))
    simp [dT, Matrix.det_fin_two, sub_eq_add_neg]
  exact (b.pow e).mul (a.pow N)
theorem F_one (e : ℕ) (σ : ℂ) (N : ℕ) : fF e σ N 1 = 1 := by simp [fF, wS, dT]
theorem discreteSeriesVector_mul_rotation {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (N : ℕ) (g : G2) (θ : ℝ) :
    fF e σ N (g * rG θ) = exp (σ * N * θ * I) * fF e σ N g := by
  have d : dT (g * rG θ) = dT g := by simp [dT, Matrix.det_mul, det_rG_eq_one]
  have w : wS σ (g * rG θ) = exp (σ * θ * I) * wS σ g := by
    have x1 : exp (θ * I) = Real.cos θ + Real.sin θ * I := by rw [Complex.exp_mul_I, ofReal_cos, ofReal_sin]
    have x2 : exp (-(θ * I)) = Real.cos θ - Real.sin θ * I := by
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_cos, ofReal_sin]; ring
    have i2 := Complex.I_sq
    rcases hσ with rfl | rfl
    · simp only [one_mul, wS, x1]
      simp [rG, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (Complex.sin θ * (g.val 1 0 : ℂ)) * i2
    · simp only [neg_mul, one_mul, x2, wS]
      simp [rG, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (Complex.sin θ * (g.val 1 0 : ℂ)) * i2
  have x : exp (σ * N * θ * I) = exp (σ * θ * I) ^ N := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp only [fF, d, w, mul_pow, x]; ring
theorem neg_one_pow_eq_of_even_add₂ {a b : ℕ} (h : Even (a + b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  have h1 : (-1 : ℂ) ^ (a + b) = 1 := h.neg_one_pow
  have h2 : ((-1 : ℂ) ^ b) * (-1) ^ b = 1 := by rw [← mul_pow]; simp
  rw [pow_add] at h1
  linear_combination ((-1 : ℂ) ^ b) * h1 - ((-1 : ℂ) ^ a) * h2
theorem exD (h0 : ∀ x, χ 0 x = chR e (u + κ / 2) x) (h1 : ∀ x, χ 1 x = chR e' (u - κ / 2) x) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {p : ℕ}
    (par : Even (e + e' + (2 * p + κ + 1))) : ∃ f ∈ principalSeriesKFinite χ, f ≠ 0 ∧ (∀ (M : ℤ) (μ : G2), |M| ≤ κ →
      ∫ θ in (0 : ℝ)..2 * π, f (rG θ * μ) * exp (-(M * θ * I)) = 0) ∧
      ∀ (θ : ℝ) (g : G2), f (g * rG θ) = exp (σ * (2 * p + κ + 1 : ℕ) * θ * I) * f g := by
  have q0 : χ 0 = chR e (u + κ / 2) := funext h0
  have q1 : χ 1 = chR e' (u - κ / 2) := funext h1
  have qc : ∀ a, IsQuasiCharacter₂ (χ a) := fun a => by
    fin_cases a
    · simpa [q0] using LocalHarmonicAnalysis.Lr.C.qcR _ _
    · simpa [q1] using LocalHarmonicAnalysis.Lr.C.qcR _ _
  set N := 2 * p + κ + 1 with hN
  obtain ⟨f, ev, ek, ep⟩ := exP qc (pol_F e σ N) (fun t ht tt k _ => by
    have s0 := pm_one tt ht 0
    have s1 := pm_one tt ht 1
    have d : dT (t * k) = ((t.val 0 0 : ℂ) * t.val 1 1) * dT k := by
      simp only [dT, Units.val_mul, Matrix.det_mul, tri_det tt, Fin.prod_univ_two]; push_cast; ring
    have w : wS σ (t * k) = (t.val 1 1 : ℂ) * wS σ k := by
      simp only [wS, mul_diag tt ht]; push_cast; ring
    have e3 : (t.val 1 1 : ℂ) ^ e * (t.val 1 1 : ℂ) ^ N = (t.val 1 1 : ℂ) ^ e' := by
      rcases s1 with s | s
      · simp [s]
      · rw [s]; push_cast; rw [← pow_add]
        exact neg_one_pow_eq_of_even_add₂ (by convert par using 1; ring)
    rw [Fin.prod_univ_two, h0, h1, realCharacter_sign s0, realCharacter_sign s1]
    simp only [fF, d, w, mul_pow, ← e3]
    ring)
  have hr : ∀ (θ : ℝ) (g : G2), f (g * rG θ) = exp (σ * (N : ℕ) * θ * I) * f g := fun θ g => by
    obtain ⟨b, k, hk, hb, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g
    rw [mul_assoc, ev _ _ hb, ev _ _ hb, ek _ (mul_mem hk (rG_mem_KK θ)), ek _ hk, discreteSeriesVector_mul_rotation hσ]
    ring
  refine ⟨f, ep, fun z => ?_, fun M μ hM => ?_, hr⟩
  · have := ek 1 (one_mem _)
    rw [z, F_one] at this
    exact zero_ne_one this
  · have hR : ∃ A B : ℂ, ∀ θ : ℝ, f (rG θ) = A * exp (((2 * p + κ + 1 : ℕ) : ℂ) * θ * I) + B * exp (-(((2 * p + κ + 1 : ℕ) : ℂ) * θ * I)) := by
      have e1 : ∀ θ : ℝ, f (rG θ) = exp (σ * (N : ℕ) * θ * I) := fun θ => by
        have := discreteSeriesVector_mul_rotation (e := e) hσ N 1 θ
        rw [one_mul, F_one, mul_one] at this
        rw [ek _ (rG_mem_KK θ), this]
      rcases hσ with rfl | rfl
      · exact ⟨1, 0, fun θ => by rw [e1]; simp [hN]⟩
      · exact ⟨0, 1, fun θ => by rw [e1, hN]; simp; congr 1; ring⟩
    obtain ⟨A, B, hR⟩ := hR
    exact fourier_coeff_rotation_eq_zero (e₁ := e) (e₂ := e') (s := u - κ / 2 - 1 / 2) (fun b g hb => by rw [ev _ _ hb, cB2 h0 h1 hb]) hR M hM μ
theorem isRot_rG (θ : ℝ) : IsRot 0 1 θ (rG θ) := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [rG]
theorem typeD (h0 : ∀ x, χ 0 x = chR e (u + κ / 2) x) (h1 : ∀ x, χ 1 x = chR e' (u - κ / 2) x) {f : G2 → ℂ} (hf : f ∈ principalSeriesKFinite χ) {m : ℤ}
    (hd : ∀ r : ℝ → G2, (∀ θ, IsRot 0 1 θ (r θ)) → ∀ (M : ℤ) g, |M| ≤ (κ : ℤ) →
      ∫ θ in (0 : ℝ)..2 * π, f (r θ * g) * exp (-(M * θ * I)) = 0) (f0 : f ≠ 0)
    (hr : ∀ (θ : ℝ) (g : G2), f (g * rG θ) = exp (m * θ * I) * f g) (par : Odd ((e : ℤ) + e' + κ)) :
    (κ : ℤ) < |m| ∧ Odd (m + κ) := by
  have ev : ∀ b g : G2, b.val.BlockTriangular id → f (b * g) = cB χ b * f g := hf.2.2
  have r1 : ∀ θ : ℝ, f (rG θ) = exp (m * θ * I) * f 1 := fun θ => by rw [← hr, one_mul]
  have z1 : f 1 ≠ 0 := fun z => f0 (funext fun g => by
    obtain ⟨b, hb, e1, -, -⟩ := exists_iwasawa_decomposition_gl_two g
    rw [e1, ev _ _ hb, r1, z]; simp)
  constructor
  · by_contra c
    have hl : |m| ≤ (κ : ℤ) := not_lt.1 c
    have := hd rG isRot_rG m 1 hl
    have e2 : ∀ θ : ℝ, f (rG θ * 1) * exp (-(m * θ * I)) = f 1 := fun θ => by
      rw [mul_one, r1, mul_right_comm, ← Complex.exp_add]; simp
    simp only [e2, intervalIntegral.integral_const] at this
    simp [Real.pi_ne_zero, z1] at this
  · have tt : (rG π).val.BlockTriangular id := fun i j e => by
      have e' : j < i := e
      have : i = 1 ∧ j = 0 := by revert e'; fin_cases i <;> fin_cases j <;> simp
      rw [this.1, this.2]; simp [rG]
    have e3 : f (rG π) = cB χ (rG π) * f 1 := by simpa using ev _ 1 tt
    have c0 : (rG π).val 0 0 = -1 := by simp [rG]
    have c1 : (rG π).val 1 1 = -1 := by simp [rG]
    rw [cB2 h0 h1 tt, c0, c1, realCharacter_sign (.inr rfl), realCharacter_sign (.inr rfl), r1] at e3
    have e4 := mul_right_cancel₀ z1 e3
    have e5 : exp (m * π * I) = (-1) ^ m := by
      rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [e5] at e4
    push_cast at e4
    rw [← pow_add] at e4
    have po := Int.odd_iff.1 par
    rw [Int.odd_iff]
    rcases Int.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd (e + e') with hE | hE
    · have := Int.even_iff.1 hm; have := Nat.even_iff.1 hE; omega
    · rw [hm.neg_one_zpow, hE.neg_one_pow] at e4; norm_num at e4
    · rw [hm.neg_one_zpow, hE.neg_one_pow] at e4; norm_num at e4
    · have := Int.odd_iff.1 hm; have := Nat.odd_iff.1 hE; omega
end ArchimedeanWeilGroup.DiscreteSeriesRotationTypes
namespace ArchimedeanWeilGroup
open ArchimedeanWeilGroup.DiscreteSeriesRotationTypes ArchimedeanWeilGroup.DiscreteSeriesFourierRotation in
theorem discCheck : ArchimedeanLanglandsParameter.DiscCheck := by
  intro k e e' u m hk par
  obtain ⟨κ, rfl⟩ : ∃ κ : ℕ, k = κ := ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
  have hpe := (local_dictionary.1 ℝ 2 ![ArchimedeanLanglandsParameter.realQuasiCharacter e (u + ((κ : ℤ) : ℂ) / 2), ArchimedeanLanglandsParameter.realQuasiCharacter e' (u - ((κ : ℤ) : ℂ) / 2)]).1
  have h0 : ∀ x, (![ArchimedeanLanglandsParameter.realQuasiCharacter e (u + ((κ : ℤ) : ℂ) / 2), ArchimedeanLanglandsParameter.realQuasiCharacter e' (u - ((κ : ℤ) : ℂ) / 2)] : Fin 2 → ℝ → ℂ) 0 x = AutomorphicRepresentationsGL.chR e (u + κ / 2) x :=
    fun x => by simp only [Int.cast_natCast]; rfl
  have h1 : ∀ x, (![ArchimedeanLanglandsParameter.realQuasiCharacter e (u + ((κ : ℤ) : ℂ) / 2), ArchimedeanLanglandsParameter.realQuasiCharacter e' (u - ((κ : ℤ) : ℂ) / 2)] : Fin 2 → ℝ → ℂ) 1 x = AutomorphicRepresentationsGL.chR e' (u - κ / 2) x :=
    fun x => by simp only [Int.cast_natCast]; rfl
  have dl := fun f => local_dictionary.2.2 2 0 1 κ f (by simp)
  rw [hpe]
  constructor
  · rintro ⟨f, hf, hD, f0, hr⟩
    exact typeD h0 h1 hf ((dl f).1 hD) f0 (fun θ g => hr θ (rG θ) g rfl) par
  · rintro ⟨hl, ho⟩
    have po := Int.odd_iff.1 par
    have mo := Int.odd_iff.1 ho
    obtain ⟨p, hp⟩ : ∃ p : ℕ, |m| = 2 * p + κ + 1 := by
      refine ⟨((|m| - κ - 1) / 2).toNat, ?_⟩
      rcases abs_cases m with ⟨c, _⟩ | ⟨c, _⟩ <;> rw [c] at hl ⊢ <;> omega
    have par' : Even (e + e' + (2 * p + κ + 1)) := Nat.even_iff.2 (by omega)
    have hσ : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ σ * ((2 * p + κ + 1 : ℕ) : ℂ) = m := by
      rcases abs_cases m with ⟨c, _⟩ | ⟨c, _⟩
      · refine ⟨1, .inl rfl, ?_⟩
        have : m = 2 * p + κ + 1 := by rw [← c, hp]
        rw [this]; push_cast; ring
      · refine ⟨-1, .inr rfl, ?_⟩
        have : m = -(2 * p + κ + 1) := by rw [← hp, c, neg_neg]
        rw [this]; push_cast; ring
    obtain ⟨σ, s1, s2⟩ := hσ
    obtain ⟨f, f1, f2, f3, f4⟩ := DiscreteSeriesRotationTypes.exD h0 h1 s1 par'
    refine ⟨f, f1, (dl f).2 fun r hr M g hM => ?_, f2, fun θ r g hv => ?_⟩
    · have : r = rG := funext fun θ => eq_rG_of_isRot (hr θ)
      rw [this]; exact f3 M g hM
    · rw [eq_rG_of_val_eq_rotation hv, f4, s2]
end ArchimedeanWeilGroup
end
