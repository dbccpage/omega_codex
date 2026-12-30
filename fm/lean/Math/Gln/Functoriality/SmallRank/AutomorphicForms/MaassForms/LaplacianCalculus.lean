import Gln.Functoriality.SmallRank.Statements.MaassForms.Classical
section
open UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm
def IsSmoothOnUpperHalfPlane (f : ℍ → ℂ) : Prop := ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im}
theorem isOpenU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
theorem coe_ofComplex_of_im_pos {w : ℂ} (h : 0 < w.im) : ((ofComplex w : ℍ) : ℂ) = w := by
  rw [ofComplex_apply_of_im_pos h]
theorem IsSmoothOnUpperHalfPlane.at {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) {w : ℂ} (hw : 0 < w.im) : ContDiffAt ℝ ∞ (f ∘ ofComplex) w :=
  h.contDiffAt (isOpenU.mem_nhds hw)
theorem IsSmoothOnUpperHalfPlane.cont {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) : Continuous f := by
  have : f = (f ∘ ofComplex) ∘ ((↑) : ℍ → ℂ) := by ext z; simp
  rw [this]
  exact h.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos
theorem ev_line (z : ℍ) (u : ℂ) : ∀ᶠ t : ℝ in 𝓝 0, 0 < ((z : ℂ) + t * u).im := by
  have c : Continuous fun t : ℝ => (z : ℂ) + t * u := by fun_prop
  exact c.continuousAt.preimage_mem_nhds (isOpenU.mem_nhds (by simpa using z.im_pos))
theorem directionalDeriv_eq_fderiv {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (u : ℂ) (z : ℍ) :
    dd u f z = fderiv ℝ (f ∘ ofComplex) z u := by
  have d := ((h.at z.im_pos).differentiableAt (by simp)).hasFDerivAt
  have l : HasDerivAt (fun t : ℝ => (z : ℂ) + t * u) u 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u).const_add (z : ℂ)
  exact (d.comp_hasDerivAt_of_eq 0 l (by simp)).deriv
theorem dd_comp_ofComplex_eq_fderiv {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (u : ℂ) {w : ℂ} (hw : 0 < w.im) :
    (dd u f ∘ ofComplex) w = fderiv ℝ (f ∘ ofComplex) w u := by
  simp only [Function.comp_apply, directionalDeriv_eq_fderiv h, coe_ofComplex_of_im_pos hw]
theorem IsSmoothOnUpperHalfPlane.dd {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (u : ℂ) : IsSmoothOnUpperHalfPlane (dd u f) := by
  refine ContDiffOn.congr ?_ fun w hw => dd_comp_ofComplex_eq_fderiv h u hw
  exact ((h.fderiv_of_isOpen isOpenU (m := ∞) (by simp)).clm_apply contDiffOn_const)
theorem directionalDeriv_directionalDeriv {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (u : ℂ) (z : ℍ) :
    dd u (dd u f) z = iteratedFDeriv ℝ 2 (f ∘ ofComplex) z ![u, u] := by
  rw [directionalDeriv_eq_fderiv (h.dd u), iteratedFDeriv_two_apply]
  have e : (dd u f ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] fun w => fderiv ℝ (f ∘ ofComplex) w u :=
    (isOpenU.eventually_mem z.im_pos).mono fun w hw => dd_comp_ofComplex_eq_fderiv h u hw
  have d : DifferentiableAt ℝ (fderiv ℝ (f ∘ ofComplex)) z :=
    ((h.at z.im_pos).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  rw [e.fderiv_eq, fderiv_clm_apply d (differentiableAt_const _)]
  simp
theorem sanLap : LaplacianAgrees := fun f h z => by
  rw [hyperbolicLaplacian, directionalDeriv_directionalDeriv h, directionalDeriv_directionalDeriv h, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]

theorem dd_const_mul (u c : ℂ) (f : ℍ → ℂ) : dd u (fun z => c * f z) = fun z => c * dd u f z := by
  ext z; exact deriv_const_mul_field c
theorem laplacian_const_mul (c : ℂ) (f : ℍ → ℂ) (z : ℍ) : hyperbolicLaplacian (fun z => c * f z) z = c * hyperbolicLaplacian f z := by
  simp only [hyperbolicLaplacian, dd_const_mul]; ring
theorem IsSmoothOnUpperHalfPlane.smooth_const_mul {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (c : ℂ) : IsSmoothOnUpperHalfPlane fun z => c * f z :=
  contDiffOn_const.mul h
theorem IsSmoothOnUpperHalfPlane.add {f g : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (h' : IsSmoothOnUpperHalfPlane g) : IsSmoothOnUpperHalfPlane fun z => f z + g z := ContDiffOn.add h h'
theorem IsSmoothOnUpperHalfPlane.sum {ι : Type} (s : Finset ι) {f : ι → ℍ → ℂ} (h : ∀ i, IsSmoothOnUpperHalfPlane (f i)) :
    IsSmoothOnUpperHalfPlane fun z => ∑ i ∈ s, f i z := ContDiffOn.sum (f := fun i => f i ∘ ofComplex) fun i _ => h i
theorem directionalDeriv_sum {ι : Type} (s : Finset ι) {f : ι → ℍ → ℂ} (h : ∀ i, IsSmoothOnUpperHalfPlane (f i)) (u : ℂ) :
    dd u (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, dd u (f i) z := by
  ext z
  rw [directionalDeriv_eq_fderiv (IsSmoothOnUpperHalfPlane.sum s h)]
  simp only [directionalDeriv_eq_fderiv (h _)]
  have : ((fun z => ∑ i ∈ s, f i z) ∘ ofComplex) = fun w => ∑ i ∈ s, (f i ∘ ofComplex) w := rfl
  rw [this, fderiv_fun_sum fun i _ => ((h i).at z.im_pos).differentiableAt (by simp)]
  simp
theorem lap_sum {ι : Type} (s : Finset ι) {f : ι → ℍ → ℂ} (h : ∀ i, IsSmoothOnUpperHalfPlane (f i)) (z : ℍ) :
    hyperbolicLaplacian (fun z => ∑ i ∈ s, f i z) z = ∑ i ∈ s, hyperbolicLaplacian (f i) z := by
  simp only [hyperbolicLaplacian, directionalDeriv_sum s h, directionalDeriv_sum s fun i => (h i).dd _, ← Finset.sum_add_distrib, Finset.mul_sum]
theorem coe_aff (a : ℝ) (ha : 0 < a) (b : ℝ) (z : ℍ) : (aff a ha b z : ℂ) = a * z + b := rfl
theorem im_aff (a : ℝ) (ha : 0 < a) (b : ℝ) (z : ℍ) : (aff a ha b z).im = a * z.im := by
  rw [← coe_im, coe_aff]; simp
theorem IsSmoothOnUpperHalfPlane.aff {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (a : ℝ) (ha : 0 < a) (b : ℝ) :
    IsSmoothOnUpperHalfPlane fun z => f (aff a ha b z) := by
  have c : ContDiff ℝ ∞ fun w : ℂ => (a : ℂ) * w + b := by fun_prop
  refine (h.comp c.contDiffOn (fun w hw => by simpa using mul_pos ha hw)).congr fun w hw => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [← ofComplex_apply (MaassForm.aff a ha b _), coe_aff, coe_ofComplex_of_im_pos hw]
theorem dd_comp_aff (u : ℂ) (f : ℍ → ℂ) (a : ℝ) (ha : 0 < a) (b : ℝ) :
    dd u (fun z => f (aff a ha b z)) = fun z => a * dd u f (aff a ha b z) := by
  ext z
  have e : (fun t : ℝ => f (aff a ha b (ofComplex (z + t * u)))) =ᶠ[𝓝 0]
      fun t => (fun t : ℝ => f (ofComplex (aff a ha b z + t * u))) (a * t) :=
    (ev_line z u).mono fun t ht => by
      dsimp only
      congr 1
      rw [← ofComplex_apply (MaassForm.aff a ha b _), coe_aff, coe_ofComplex_of_im_pos ht, coe_aff]
      congr 1; push_cast; ring
  rw [dd, e.deriv_eq,
    deriv_comp_mul_left a (fun t : ℝ => f (ofComplex (aff a ha b z + t * u))), mul_zero]
  simp [dd]
theorem lap_aff (f : ℍ → ℂ) (a : ℝ) (ha : 0 < a) (b : ℝ) (z : ℍ) :
    hyperbolicLaplacian (fun z => f (aff a ha b z)) z = hyperbolicLaplacian f (aff a ha b z) := by
  simp only [hyperbolicLaplacian, dd_comp_aff, dd_const_mul, dd_comp_aff _ (dd _ f), im_aff]; push_cast; ring

theorem directionalDeriv_im_cpow (u s : ℂ) :
    dd u (fun z => (z.im : ℂ) ^ s) = fun z => (u.im * s) * (z.im : ℂ) ^ (s - 1) := by
  ext z
  have e : (fun t : ℝ => ((ofComplex (z + t * u)).im : ℂ) ^ s) =ᶠ[𝓝 0]
      fun t => ((z.im : ℂ) + t * u.im) ^ s :=
    (ev_line z u).mono fun t ht => by
      dsimp only
      rw [← coe_im, coe_ofComplex_of_im_pos ht]; simp
  have l : HasDerivAt (fun t : ℂ => ((z.im : ℂ) + t * u.im) ^ s)
      (s * ((z.im : ℂ) + 0 * u.im) ^ (s - 1) * (1 * u.im)) 0 :=
    (((hasDerivAt_id (0 : ℂ)).mul_const (u.im : ℂ)).const_add (z.im : ℂ)).cpow_const
      (by simp [Complex.slitPlane, z.im_pos])
  rw [dd, e.deriv_eq]
  have := (HasDerivAt.comp_ofReal (z := 0) (by simpa using l)).deriv
  simp only [this]; ring
theorem sanPow : PowerEigenfunction := fun s => by
  refine ⟨fun z => ?_, fun N χ p hp z => ?_⟩
  · have hz : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
    simp only [hyperbolicLaplacian, directionalDeriv_im_cpow, dd_const_mul, Complex.cpow_sub _ _ hz]
    simp
    field_simp
    ring
  · have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have h0 : (0 : ℝ) ≤ p := by positivity
    have hs : ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h0]; simp
    have h2 : (p : ℂ) = (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (1 / 2 : ℂ) := by
      rw [← Complex.cpow_add _ _ hp']; norm_num
    have hi : (((p : ℝ)⁻¹ : ℝ) : ℂ) ^ s = ((p : ℂ) ^ s)⁻¹ := by
      rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg h0]; exact Real.pi_ne_zero.symm)]; simp
    have h3 : (p : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [hp']
    have h4 : (p : ℂ) ^ s ≠ 0 := by simp [hp']
    have h5 : ((p : ℂ) * z.im) ^ s = (p : ℂ) ^ s * (z.im : ℂ) ^ s := by
      simpa using Complex.mul_cpow_ofReal_nonneg h0 z.im_pos.le s
    simp only [hecke, im_aff, Complex.ofReal_mul, hs, h5,
      Complex.mul_cpow_ofReal_nonneg (inv_nonneg.2 h0) z.im_pos.le, hi, Complex.cpow_sub _ _ hp',
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_natCast]
    generalize (p : ℂ) ^ (1 / 2 : ℂ) = r at *
    generalize (p : ℂ) ^ s = q at *
    rw [h2]; field_simp

theorem conj_T_pow_mem_Gamma {N : ℕ} (g : SL(2, ℤ)) (k : ℕ) : g * ModularGroup.T ^ (N * k) * g⁻¹ ∈ Gamma N := by
  refine (Gamma_normal N).conj_mem _ ?_ g
  rw [pow_mul]
  refine pow_mem ?_ k
  simpa using ModularGroup_T_pow_mem_Gamma N N dvd_rfl
theorem sanConst : ConstantsNotMaass := fun Γ lam c ⟨N, hN, hΓ⟩ h => by
  have := h.cusp 1 (N * 1) (by omega) (hΓ (conj_T_pow_mem_Gamma 1 1)) I
  simp [hN] at this
  exact h.ne (by ext; simp [this])
end MaassForm
end
end
section
open UpperHalfPlane CongruenceSubgroup Filter Topology Matrix
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm
abbrev IntegerTwoByTwoMatrix := Matrix (Fin 2) (Fin 2) ℤ
def act (M : IntegerTwoByTwoMatrix) (z : ℍ) : ℍ := ofComplex ((M 0 0 * (z : ℂ) + M 0 1) / (M 1 0 * (z : ℂ) + M 1 1))
theorem den_ne {M : IntegerTwoByTwoMatrix} (h : 0 < M.det) (z : ℍ) : (M 1 0 * (z : ℂ) + M 1 1) ≠ 0 := by
  intro e
  have e1 := congrArg Complex.im e
  simp [z.im_pos.ne'] at e1
  rw [e1] at e
  simp at e
  rw [det_fin_two, e1, e] at h
  simp at h
theorem coe_act {M : IntegerTwoByTwoMatrix} (h : 0 < M.det) (z : ℍ) :
    (act M z : ℂ) = (M 0 0 * (z : ℂ) + M 0 1) / (M 1 0 * (z : ℂ) + M 1 1) := by
  refine coe_ofComplex_of_im_pos ?_
  have n := Complex.normSq_pos.2 (den_ne h z)
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ n
  have h' : (0 : ℝ) < M 0 0 * M 1 1 - M 0 1 * M 1 0 := by rw [det_fin_two] at h; exact_mod_cast h
  have := mul_pos h' z.im_pos
  simp
  nlinarith
theorem act_mul {M M' : IntegerTwoByTwoMatrix} (h : 0 < M.det) (h' : 0 < M'.det) (z : ℍ) :
    act (M * M') z = act M (act M' z) := by
  have h2 : 0 < (M * M').det := by rw [det_mul]; positivity
  have d1 := den_ne h' z
  have d2 := den_ne h2 z
  have d3 := den_ne h (act M' z)
  ext1
  rw [coe_act h2, coe_act h, div_eq_div_iff d2 d3, coe_act h']
  simp only [mul_apply, Fin.sum_univ_two]
  push_cast
  field_simp
  ring
theorem act_SL (g : SL(2, ℤ)) (z : ℍ) : act g.1 z = g • z := by
  ext1
  rw [coe_act (by simp), specialLinearGroup_apply]
  simp
theorem act_upper {A E : ℤ} (B : ℤ) (hA : 0 < A) (hE : 0 < E) (z : ℍ) :
    act !![A, B; 0, E] z = aff (A / E) (by positivity) (B / E) z := by
  ext1
  rw [coe_act (by simp [det_fin_two]; positivity), coe_aff]
  simp
  ring
theorem hermite {M : IntegerTwoByTwoMatrix} (h : 0 < M.det) : ∃ (g : SL(2, ℤ)) (A E : ℕ) (B : ℤ), 0 < A ∧ 0 < E ∧
    (A * E : ℤ) = M.det ∧ M = g.1 * !![(A : ℤ), B; 0, E] := by
  have hA : 0 < Int.gcd (M 0 0) (M 1 0) := by
    rw [Int.gcd_pos_iff]
    by_contra! c
    rw [det_fin_two, c.1, c.2] at h
    simp at h
  obtain ⟨a, c, co, ha, hc⟩ := Int.exists_gcd_one hA
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.2 co
  set A := Int.gcd (M 0 0) (M 1 0)
  have hd : M.det = A * (a * M 1 1 - c * M 0 1) := by rw [det_fin_two, ha, hc]; ring
  have hE : 0 < a * M 1 1 - c * M 0 1 := (mul_pos_iff_of_pos_left (by exact_mod_cast hA)).1 (hd ▸ h)
  obtain ⟨E, hE'⟩ := Int.eq_ofNat_of_zero_le hE.le
  refine ⟨⟨!![a, -y; c, x], by simp [det_fin_two]; linarith⟩, A, E, x * M 0 1 + y * M 1 1, hA,
    by omega, by rw [hd, hE'], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, ← hE']
  · exact ha
  · linear_combination (-M 0 1) * hxy
  · exact hc
  · linear_combination (-M 1 1) * hxy
theorem T_pow_smul (h : ℕ) (z : ℍ) : ModularGroup.T ^ h • z = (h : ℝ) +ᵥ z := by
  simpa using modular_T_zpow_smul z h
theorem aff_vadd (a : ℝ) (ha : 0 < a) (b x : ℝ) (z : ℍ) :
    aff a ha b (x +ᵥ z) = (a * x) +ᵥ aff a ha b z := by
  ext1; simp [coe_aff]; ring
theorem IsMaass.cusp_act {Γ : Subgroup SL(2, ℤ)} {lam : ℂ} {f : ℍ → ℂ} (hf : IsMaass Γ lam f) {N : ℕ}
    (hN : 0 < N) (hΓ : Gamma N ≤ Γ) {M : IntegerTwoByTwoMatrix} (h : 0 < M.det) (z : ℍ) :
    Function.Periodic (fun x : ℝ => f (act M (x +ᵥ z))) (N * M.det) ∧
    ∀ k : ℕ, 0 < k → ∫ x in (0 : ℝ)..(N * M.det * k), f (act M (x +ᵥ z)) = 0 := by
  obtain ⟨g, A, E, B, hA, hE, hd, rfl⟩ := hermite h
  have hA' : (0 : ℤ) < A := by exact_mod_cast hA
  have hE' : (0 : ℤ) < E := by exact_mod_cast hE
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hEr : (0 : ℝ) < E := by exact_mod_cast hE
  rw [← hd]
  have e : ∀ x : ℝ, act (g.1 * !![(A : ℤ), B; 0, E]) (x +ᵥ z) =
      g • ((A / E * x : ℝ) +ᵥ act !![(A : ℤ), B; 0, E] z) := fun x => by
    rw [act_mul (by simp) (by simp [det_fin_two]; positivity), act_SL, act_upper B hA' hE',
      act_upper B hA' hE', aff_vadd]
    simp
  simp only [e]
  generalize act !![(A : ℤ), B; 0, E] z = w
  refine ⟨fun x => ?_, fun k hk => ?_⟩
  · have := hf.inv _ (hΓ (conj_T_pow_mem_Gamma g (A * A))) (g • ((A / E * x : ℝ) +ᵥ w))
    rw [smul_smul, inv_mul_cancel_right, mul_smul, T_pow_smul, vadd_vadd] at this
    dsimp only
    rw [← this]
    congr 3
    push_cast; field_simp; ring
  · have := hf.cusp g (N * (A * A * k)) (by positivity) (hΓ (conj_T_pow_mem_Gamma g _)) w
    rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => f (g • (u +ᵥ w))) (by positivity)]
    have e2 : (A : ℝ) / E * (N * ((A : ℤ) * (E : ℤ) : ℤ) * k) = (N * (A * A * k) : ℕ) := by
      push_cast; field_simp
    rw [mul_zero, e2, this, smul_zero]
end MaassForm
end
end
section
open UpperHalfPlane CongruenceSubgroup Filter Topology Matrix
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm
def heckeCosetRep₂ (p : ℕ) : Option (Fin p) → IntegerTwoByTwoMatrix
  | none => !![p, 0; 0, 1]
  | some j => !![1, (j : ℕ); 0, p]
theorem det_bet_eq (p : ℕ) (i) : (heckeCosetRep₂ p i).det = p := by cases i <;> simp [heckeCosetRep₂, det_fin_two]
theorem exists_act_bet_eq_aff {p : ℕ} (hp : 0 < p) (i) : ∃ a ha b, act (heckeCosetRep₂ p i) = aff a ha b := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  cases i
  · exact ⟨_, _, _, funext (act_upper 0 hp' one_pos)⟩
  · exact ⟨_, _, _, funext (act_upper _ one_pos hp')⟩
theorem hecke_eq {N : ℕ} (χ : DirichletCharacter ℂ N) (p : ℕ) (hp : 0 < p) (f : ℍ → ℂ) :
    hecke χ p hp f = fun z =>
      (Real.sqrt p : ℂ)⁻¹ * ∑ i, χ (heckeCosetRep₂ p i 0 0 : ℤ) * f (act (heckeCosetRep₂ p i) z) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  ext z
  simp only [hecke, Fintype.sum_option, heckeCosetRep₂, act_upper _ hp' one_pos, act_upper _ one_pos hp']
  simp
theorem heckeCosetRep_eq_of_eq_mul {p : ℕ} (hp : p.Prime) {i k : Option (Fin p)} {γ : IntegerTwoByTwoMatrix} (h : heckeCosetRep₂ p i = γ * heckeCosetRep₂ p k) :
    i = k := by
  have h1 : ∀ x : ℤ, 1 ≠ x * p := fun x e => hp.one_lt.ne' (by
    have : (p : ℤ) ∣ 1 := ⟨x, by linarith⟩
    exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  have e := fun a b => congrFun (congrFun h a) b
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  rcases i with _ | j <;> rcases k with _ | l <;>
    simp [heckeCosetRep₂, mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11 ⊢
  · rw [← e10] at e11; exact h1 _ (by simpa using e11)
  · exact h1 _ e00
  · rw [← e00, one_mul] at e01
    have d : (p : ℤ) ∣ (j : ℕ) - (l : ℕ) := ⟨γ 0 1, by linarith⟩
    have := Int.eq_zero_of_abs_lt_dvd d (by have := j.2; have := l.2; rw [abs_lt]; omega)
    ext; omega
theorem exists_eq_Gamma0_mul_bet_of_det_eq_prime {N p : ℕ} (hp : p.Prime) (hN : ¬ p ∣ N) {M : IntegerTwoByTwoMatrix} (hd : M.det = p)
    (hc : (N : ℤ) ∣ M 1 0) : ∃ i, ∃ γ ∈ Gamma0 N, M = γ.1 * heckeCosetRep₂ p i := by
  have := Fact.mk hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [det_fin_two] at hd
  by_cases h : (p : ℤ) ∣ M 0 0 ∧ (p : ℤ) ∣ M 1 0
  · obtain ⟨⟨a, ha⟩, c, hc'⟩ := h
    refine ⟨none, ⟨!![a, M 0 1; c, M 1 1], ?_⟩, ?_, ?_⟩
    · rw [ha, hc'] at hd
      refine mul_left_cancel₀ hp0 ?_
      simp [det_fin_two]; linarith
    · refine Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd c N).2 ?_)
      rw [hc'] at hc
      exact IsCoprime.dvd_of_dvd_mul_left
        (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hN).symm) hc
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [heckeCosetRep₂, mul_apply, Fin.sum_univ_two, ha, hc', mul_comm]
  · have hz : (M 0 0 : ZMod p) * M 1 1 - M 0 1 * M 1 0 = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod p) hd
      simpa using this
    obtain ⟨j, h1, h2⟩ : ∃ j : ZMod p, (M 0 1 : ZMod p) = M 0 0 * j ∧ (M 1 1 : ZMod p) = M 1 0 * j := by
      rw [not_and_or, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      rcases h with h | h
      · exact ⟨M 0 1 / M 0 0, by field_simp, by field_simp; linear_combination hz⟩
      · exact ⟨M 1 1 / M 1 0, by field_simp; linear_combination -hz, by field_simp⟩
    obtain ⟨b, hb⟩ : (p : ℤ) ∣ M 0 1 - M 0 0 * j.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [h1]
    obtain ⟨d, hd'⟩ : (p : ℤ) ∣ M 1 1 - M 1 0 * j.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [h2]
    refine ⟨some ⟨j.val, j.val_lt⟩, ⟨!![M 0 0, b; M 1 0, d], ?_⟩, ?_, ?_⟩
    · refine mul_left_cancel₀ hp0 ?_
      simp [det_fin_two]
      linear_combination hd - M 0 0 * hd' + M 1 0 * hb
    · exact Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd (M 1 0) N).2 hc)
    · ext i k
      fin_cases i <;> fin_cases k <;>
        simp [heckeCosetRep₂, mul_apply, Fin.sum_univ_two, -ZMod.natCast_val]
      · linarith
      · linarith
theorem chi_ad {N : ℕ} (χ : DirichletCharacter ℂ N) {γ : SL(2, ℤ)} (h : γ ∈ Gamma0 N) :
    χ (γ 0 0 : ℤ) * χ (γ 1 1 : ℤ) = 1 := by
  have := congrArg (Int.cast : ℤ → ZMod N) γ.det_coe
  rw [det_fin_two] at this
  push_cast at this
  rw [Gamma0_mem.1 h] at this
  rw [← map_mul, ← map_one χ, ← this]; simp
theorem hecke_preserves_nebentypus {N p : ℕ} {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ} (hp : p.Prime) (hN : ¬ p ∣ N)
    (hf : ∀ γ ∈ Gamma0 N, ∀ z, f (γ • z) = χ (γ 1 1 : ℤ) * f z) :
    ∀ γ ∈ Gamma0 N, ∀ z, hecke χ p hp.pos f (γ • z) = χ (γ 1 1 : ℤ) * hecke χ p hp.pos f z := by
  intro γ hγ z
  have c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)
  have db : ∀ i, 0 < (heckeCosetRep₂ p i).det := fun i => by rw [det_bet_eq]; exact_mod_cast hp.pos
  have b10 : ∀ i, heckeCosetRep₂ p i 1 0 = 0 := fun i => by cases i <;> simp [heckeCosetRep₂]
  choose σ g hg e using fun i => exists_eq_Gamma0_mul_bet_of_det_eq_prime hp hN (M := heckeCosetRep₂ p i * γ.1) (by simp [det_bet_eq])
    (by simpa [mul_apply, Fin.sum_univ_two, b10] using c.mul_left _)
  have inj : Function.Injective σ := fun i k h => by
    refine heckeCosetRep_eq_of_eq_mul hp (γ := (g i).1 * (g k)⁻¹.1) ?_
    have h1 : (g k)⁻¹.1 * (heckeCosetRep₂ p k * γ.1) = heckeCosetRep₂ p (σ k) := by
      rw [e k, ← mul_assoc, show (g k)⁻¹.1 * (g k).1 = 1 from congrArg Subtype.val (inv_mul_cancel (g k)),
        one_mul]
    have h2 : ∀ A : IntegerTwoByTwoMatrix, A * γ.1 * γ⁻¹.1 = A := fun A => by
      rw [mul_assoc, show γ.1 * γ⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel γ), mul_one]
    rw [← h2 (heckeCosetRep₂ p i), e i, h, ← h1]
    simp only [← mul_assoc, h2]
  simp only [hecke_eq]
  rw [mul_left_comm, Finset.mul_sum _ _ (χ _),
    ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun i => χ (γ 1 1 : ℤ) * (χ (heckeCosetRep₂ p i 0 0 : ℤ) * f (act (heckeCosetRep₂ p i) z))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← act_SL, ← act_mul (db i) (by simp), e i, act_mul (by simp) (db _), act_SL, hf _ (hg i)]
  have a := congrArg (fun x : ℤ => χ (x : ZMod N)) (congrFun (congrFun (e i) 0) 0)
  simp only [mul_apply, Fin.sum_univ_two, b10, Int.cast_add, Int.cast_mul, Gamma0_mem.1 hγ, mul_zero,
    add_zero, map_mul] at a
  have a1 := chi_ad χ hγ
  have a2 := chi_ad χ (hg i)
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  linear_combination (χ (γ 1 1 : ℤ) * χ (g i 1 1 : ℤ)) * a
    - (χ (heckeCosetRep₂ p i 0 0 : ℤ) * χ (g i 1 1 : ℤ)) * a1 + (χ (γ 1 1 : ℤ) * χ (heckeCosetRep₂ p (σ i) 0 0 : ℤ)) * a2
end MaassForm
end
end
section
open UpperHalfPlane CongruenceSubgroup Filter Topology Matrix
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm
theorem Gamma_le_Gamma1 (N : ℕ) : Gamma N ≤ Gamma1 N := fun γ h => by
  rw [Gamma_mem] at h
  rw [Gamma1_mem]
  exact ⟨h.1, h.2.2.2, h.2.2.1⟩
theorem cont_line {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (g : SL(2, ℤ)) (z : ℍ) :
    Continuous fun x : ℝ => f (g • (x +ᵥ z)) := by
  refine h.cont.comp (isEmbedding_coe.continuous_iff.2 ?_)
  have : (((↑) : ℍ → ℂ) ∘ fun x : ℝ => g • (x +ᵥ z)) = fun x : ℝ =>
      (g.1 0 0 * ((x : ℂ) + z) + g.1 0 1) / (g.1 1 0 * ((x : ℂ) + z) + g.1 1 1) := by
    ext x
    rw [Function.comp_apply, ← act_SL, coe_act (by simp), coe_vadd]
  rw [this]
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  simpa using den_ne (M := g.1) (by simp) (x +ᵥ z)
theorem sanHecke : HeckePreservesMaass := fun N χ lam f p hp hN hpN hf ne => by
  have neb := hecke_preserves_nebentypus hp hpN hf.neb
  have s1 : ∀ i, IsSmoothOnUpperHalfPlane fun z => f (act (heckeCosetRep₂ p i) z) := fun i => by
    obtain ⟨a, ha, b, e⟩ := exists_act_bet_eq_aff hp.pos i
    rw [e]; exact IsSmoothOnUpperHalfPlane.aff hf.smooth a ha b
  have s2 : ∀ i, IsSmoothOnUpperHalfPlane fun z => χ (heckeCosetRep₂ p i 0 0 : ℤ) * f (act (heckeCosetRep₂ p i) z) := fun i => (s1 i).smooth_const_mul _
  have sm : IsSmoothOnUpperHalfPlane (hecke χ p hp.pos f) := by rw [hecke_eq]; exact (IsSmoothOnUpperHalfPlane.sum _ s2).smooth_const_mul _
  have inv : ∀ γ ∈ Gamma1 N, ∀ z, hecke χ p hp.pos f (γ • z) = hecke χ p hp.pos f z := fun γ h z => by
    rw [neb γ (Gamma1_in_Gamma0 N h), ((Gamma1_mem N γ).1 h).2.1, map_one, one_mul]
  refine ⟨⟨sm, inv, fun z => ?_, ?_, fun g h h0 hg z => ?_, ne⟩, neb⟩
  · rw [hecke_eq, laplacian_const_mul, lap_sum _ s2, mul_left_comm, Finset.mul_sum _ _ lam]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨a, ha, b, e⟩ := exists_act_bet_eq_aff hp.pos i
    rw [laplacian_const_mul, e, lap_aff, hf.eig]; ring
  · obtain ⟨C, hC⟩ := hf.bdd
    refine ⟨‖(Real.sqrt p : ℂ)⁻¹‖ * ∑ i, ‖χ (heckeCosetRep₂ p i 0 0 : ℤ)‖ * C, fun z => ?_⟩
    rw [hecke_eq, norm_mul]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    gcongr
    exact hC _
  · have per : Function.Periodic (fun x : ℝ => hecke χ p hp.pos f (g • (x +ᵥ z))) h := fun x => by
      have := inv _ hg (g • (x +ᵥ z))
      rw [smul_smul, inv_mul_cancel_right, mul_smul, T_pow_smul, vadd_vadd, add_comm] at this
      exact this
    have I := per.intervalIntegral_add_zsmul_eq (N * p : ℕ) 0
      fun a b => (cont_line sm g z).intervalIntegrable a b
    have Z : ∫ x in (0 : ℝ)..(N * p * h), hecke χ p hp.pos f (g • (x +ᵥ z)) = 0 := by
      simp only [hecke_eq]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
        fun i _ => (cont_line (s2 i) g z).intervalIntegrable _ _, Finset.sum_eq_zero, mul_zero]
      intro i _
      have db : 0 < (heckeCosetRep₂ p i).det := by rw [det_bet_eq]; exact_mod_cast hp.pos
      have := (hf.toIsMaass.cusp_act (Nat.pos_of_ne_zero hN) (Gamma_le_Gamma1 N)
        (M := heckeCosetRep₂ p i * g.1) (by simpa using db) z).2 h h0
      simp only [act_mul db (show 0 < g.1.det by simp), act_SL, det_mul, det_bet_eq,
        show g.1.det = 1 from g.2, mul_one, Int.cast_natCast] at this
      rw [intervalIntegral.integral_const_mul, this, mul_zero]
    simp only [zero_add, zsmul_eq_mul] at I
    push_cast at I
    rw [Z] at I
    have : (N : ℂ) * p ≠ 0 := by exact_mod_cast mul_ne_zero hN hp.ne_zero
    exact (mul_eq_zero.1 I.symm).resolve_left this
theorem san : PowerEigenfunction ∧ LaplacianAgrees ∧ ConstantsNotMaass ∧ HeckePreservesMaass := ⟨sanPow, sanLap, sanConst, sanHecke⟩
end MaassForm
end
end
