import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FinitePlace
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5x_pole
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SmallParameterLocalFactorBounds
variable {x : LocalCorrespondence.LF} {m n m' n' k k' : ℕ}

theorem scalar_one (V : WD x m) (hV : V.Irr) (Φ : x.W) (hΦ : deg Φ = -1) (hd : ‖(V.ρ Φ).det‖ = 1) :
    ∃ M : ℕ, 0 < M ∧ ∃ c : ℂ, V.ρ Φ ^ M = c • (1 : Mat m) ∧ ‖c‖ = 1 := by
  obtain ⟨M, hM, c, hc⟩ := exists_scalar V hV Φ hΦ
  refine ⟨M, hM, c, hc, ?_⟩
  have e := congrArg (fun A : Mat m => ‖A.det‖) hc
  simp only [Matrix.det_pow, norm_pow, hd, one_pow, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at e
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.pos_iff_ne_zero.1 hV.1)).1 e.symm

theorem bil_norm (V : WD x m) (hV : V.Irr) (V' : WD x m') (hV' : V'.Irr) (Φ : x.W) (hΦ : deg Φ = -1)
    (hd : ‖(V.ρ Φ).det‖ = 1) (hd' : ‖(V'.ρ Φ).det‖ = 1) (γ : (Fin m → ℂ) → (Fin m' → ℂ) → ℂ)
    (hl : ∀ (c : ℂ) a b, γ (c • a) b = c * γ a b) (hr : ∀ (c : ℂ) a b, γ a (c • b) = c * γ a b) (ν : ℂ)
    (hγ : ∀ a b, γ (V.ρ Φ *ᵥ a) (V'.ρ Φ *ᵥ b) = ν * γ a b) (a : Fin m → ℂ) (b : Fin m' → ℂ) (h0 : γ a b ≠ 0) :
    ‖ν‖ = 1 := by
  obtain ⟨M, hM, c, hc, hc1⟩ := scalar_one V hV Φ hΦ hd
  obtain ⟨M', hM', c', hc', hc'1⟩ := scalar_one V' hV' Φ hΦ hd'
  have hp : ∀ i : ℕ, γ ((V.ρ Φ ^ i) *ᵥ a) ((V'.ρ Φ ^ i) *ᵥ b) = ν ^ i * γ a b := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ' (V.ρ Φ), pow_succ' (V'.ρ Φ), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hγ, ih,
        pow_succ' ν, mul_assoc]
  have h := hp (M * M')
  rw [pow_mul (V.ρ Φ), hc, mul_comm M M', pow_mul (V'.ρ Φ), hc', smul_pow, smul_pow, one_pow, one_pow,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, hl, hr, ← mul_assoc] at h
  have e := congrArg (‖·‖) (mul_right_cancel₀ h0 h)
  simp only [norm_mul, norm_pow, hc1, hc'1, one_pow, mul_one] at e
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_ne_zero hM'.ne' hM.ne')).1 e.symm

theorem ess_pair {A : WD x n} {B : WD x n'} (hA : A.IsEssentiallyDiscreteParameter 0) (hB : B.IsEssentiallyDiscreteParameter 0) (Φ : x.W) (hΦ : deg Φ = -1)
    (β : (Fin n → ℂ) →ₗ[ℂ] (Fin n' → ℂ) →ₗ[ℂ] ℂ) (hN : ∀ a b, β (A.N *ᵥ a) b + β a (B.N *ᵥ b) = 0) (μ : ℂ)
    (hρ : ∀ a b, β (A.ρ Φ *ᵥ a) (B.ρ Φ *ᵥ b) = μ * β a b) (hne : β ≠ 0) : 1 ≤ ‖μ‖ := by
  obtain ⟨⟨m, k, V, hV, hn, j, hsp, hj⟩, hdet⟩ := hA
  obtain ⟨⟨m', k', V', hV', hn', j', hsp', hj'⟩, hdet'⟩ := hB
  have hq := qR_one_lt x
  have top := monodromy_pow_mul_eq_zero hV hn hj
  have top' := monodromy_pow_mul_eq_zero hV' hn' hj'
  have hd : ‖(V.ρ Φ).det‖ = 1 :=
    norm_det_base hV hn (comb_bij hn hsp top) hj Φ hΦ (by rw [hdet, norm_nrm]; simp)
  have hd' : ‖(V'.ρ Φ).det‖ = 1 :=
    norm_det_base hV' hn' (comb_bij hn' hsp' top') hj' Φ hΦ (by rw [hdet', norm_nrm]; simp)
  have sh : ∀ (p : ℕ) a b, β ((A.N ^ p) *ᵥ a) b = (-1) ^ p * β a ((B.N ^ p) *ᵥ b) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      intro a b
      rw [pow_succ, ← Matrix.mulVec_mulVec, ih, eq_neg_of_add_eq_zero_left (hN _ _), pow_succ (-1 : ℂ),
        Matrix.mulVec_mulVec, ← pow_succ']
      ring
  obtain ⟨q, a, b, hq0⟩ : ∃ (q : ℕ) (a : Fin m → ℂ) (b : Fin m' → ℂ), β (j *ᵥ a) ((B.N ^ q * j') *ᵥ b) ≠ 0 := by
    by_contra! h
    have h1 : ∀ (p l : ℕ) a b, β ((A.N ^ p * j) *ᵥ a) ((B.N ^ l * j') *ᵥ b) = 0 := by
      intro p l a b
      rw [← Matrix.mulVec_mulVec, sh, Matrix.mulVec_mulVec b, ← Matrix.mul_assoc, ← pow_add, h, mul_zero]
    refine hne (LinearMap.ext fun u => LinearMap.ext fun v => ?_)
    obtain ⟨c, rfl⟩ := (comb_bij hn hsp top).2 u
    obtain ⟨c', rfl⟩ := (comb_bij hn' hsp' top').2 v
    simp only [comb_apply, map_sum, LinearMap.sum_apply, h1, Finset.sum_const_zero, LinearMap.zero_apply]
  have hk' : q ≤ k' := by
    by_contra! c
    apply hq0
    rw [show q = (q - (k' + 1)) + (k' + 1) by omega, pow_add, Matrix.mul_assoc, top', Matrix.mul_zero,
      Matrix.zero_mulVec, map_zero]
  have hk : q ≤ k := by
    by_contra! c
    apply hq0
    have e := sh q (j *ᵥ a) (j' *ᵥ b)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A.N ^ q * j = 0 by
      rw [show q = (q - (k + 1)) + (k + 1) by omega, pow_add, Matrix.mul_assoc, top, Matrix.mul_zero],
      Matrix.zero_mulVec, map_zero, LinearMap.zero_apply] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ (by norm_num))
  set c0 := coef x k 0 Φ with hc0
  set cq := coef x k' q Φ with hcq
  have hne0 : c0 * cq ≠ 0 := mul_ne_zero (Uν_ne Φ _ _) (Uν_ne Φ _ _)
  have e1 : A.ρ Φ * j = c0 • (j * V.ρ Φ) := by rw [hj, hc0, coef, pow_zero, one_mul]
  have e2 : B.ρ Φ * (B.N ^ q * j') = cq • (B.N ^ q * j' * V'.ρ Φ) := WeilDeligneDictionary.WeilDeligneSpecial.B_rel Φ (hj' Φ) q
  have hγ : ∀ a b, β (j *ᵥ (V.ρ Φ *ᵥ a)) ((B.N ^ q * j') *ᵥ (V'.ρ Φ *ᵥ b)) =
      μ / (c0 * cq) * β (j *ᵥ a) ((B.N ^ q * j') *ᵥ b) := by
    intro a b
    have e := hρ (j *ᵥ a) ((B.N ^ q * j') *ᵥ b)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e1, e2, Matrix.smul_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at e
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
    rw [div_mul_eq_mul_div, eq_div_iff hne0, ← e]
    ring
  have hν := bil_norm V hV V' hV' Φ hΦ hd hd' (fun a b => β (j *ᵥ a) ((B.N ^ q * j') *ᵥ b))
    (fun c a b => by simp [Matrix.mulVec_smul]) (fun c a b => by simp [Matrix.mulVec_smul]) _ hγ a b hq0
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne0)] at hν
  rw [hν, norm_mul, norm_coef Φ hΦ, norm_coef Φ hΦ, ← Real.rpow_add (by linarith)]
  refine Real.one_le_rpow hq.le ?_
  have a1 : (q : ℝ) ≤ k := Nat.cast_le.2 hk
  have a2 : (q : ℝ) ≤ k' := Nat.cast_le.2 hk'
  push_cast
  linarith

theorem tensor_monodromy_coker_eigenvalue_norm_gt {N : ℕ} {V : WD x n} {V' : WD x n'} {U : WD x N} (hT : V.IsTensorProductWD V' U) (hV : V.IsTemperedParameter)
    {K : ℕ} {d : Fin K → ℕ} {W : ∀ i, WD x (d i)} {t : Fin K → ℂ} (hW : ∀ i, (W i).IsEssentiallyDiscreteParameter 0)
    (ht : ∀ i, |(t i).re| < 1 / 2) (hS : WD.IsSum W t V') (Φ : x.W) (hΦ : deg Φ = -1) (μ : ℂ) (v : Fin N → ℂ)
    (hv : v ≠ 0) (hvN : U.Nᵀ *ᵥ v = 0) (hvΦ : (U.ρ Φ)ᵀ *ᵥ v = μ • v) : (x.q : ℝ) ^ (-1 / 2 : ℝ) < ‖μ‖ := by
  obtain ⟨L, e, A, hA, -, j, hsp, hj⟩ := hV
  obtain ⟨-, j', hsp', hj'⟩ := hS
  obtain ⟨-, f, hf, hfr⟩ := hT
  have hq := qR_one_lt x
  let β : (Fin n → ℂ) →ₗ[ℂ] (Fin n' → ℂ) →ₗ[ℂ] ℂ := f.compr₂ (dotProductBilin ℂ ℂ v)
  have hβ : ∀ a b, β a b = v ⬝ᵥ f a b := fun a b => rfl
  have hne : β ≠ 0 := by
    intro h
    refine hv (dotProduct_eq_zero v fun y => ?_)
    have hy : y ∈ Submodule.span ℂ {c | ∃ a b, c = f a b} := hf ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem c hc => obtain ⟨a, b, rfl⟩ := hc; rw [← hβ, h]; simp
    | zero => simp
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]
  obtain ⟨i, l, hil⟩ : ∃ (i : Fin L) (l : Fin K), β.compl₁₂ (j i).mulVecLin (j' l).mulVecLin ≠ 0 := by
    by_contra! h
    refine hne (LinearMap.ext fun a => LinearMap.ext fun b => ?_)
    have h1 : ∀ i c, ∀ b, β (j i *ᵥ c) b = 0 := by
      intro i c b
      have hb : b ∈ ⨆ l, LinearMap.range (j' l).mulVecLin := hsp' ▸ Submodule.mem_top
      have : (⨆ l, LinearMap.range (j' l).mulVecLin) ≤ LinearMap.ker (β (j i *ᵥ c)) := iSup_le fun l => by
        rintro _ ⟨c', rfl⟩
        exact LinearMap.congr_fun (LinearMap.congr_fun (h i l) c) c'
      exact this hb
    have : (⨆ i, LinearMap.range (j i).mulVecLin) ≤ LinearMap.ker β := iSup_le fun i => by
      rintro _ ⟨c, rfl⟩
      exact LinearMap.ext (h1 i c)
    exact LinearMap.congr_fun (this (hsp ▸ Submodule.mem_top : a ∈ _)) b
  have bN : ∀ a b, β (V.N *ᵥ a) b + β a (V'.N *ᵥ b) = 0 := by
    intro a b
    rw [hβ, hβ, ← dotProduct_add, ← (hfr a b).1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hvN,
      zero_dotProduct]
  have bΦ : ∀ a b, β (V.ρ Φ *ᵥ a) (V'.ρ Φ *ᵥ b) = μ * β a b := by
    intro a b
    rw [hβ, hβ, ← (hfr a b).2 Φ, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hvΦ, smul_dotProduct,
      smul_eq_mul]
  set z := nrm (t l) Φ with hz
  have z0 : z ≠ 0 := nrm_ne _ _
  have key := ess_pair (hA i) (hW l) Φ hΦ (β.compl₁₂ (j i).mulVecLin (j' l).mulVecLin)
    (fun a b => by
      simp only [LinearMap.compl₁₂_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← (hj i).1, ← (hj' l).1]
      simpa only [Matrix.mulVec_mulVec] using bN (j i *ᵥ a) (j' l *ᵥ b)) (μ / z)
    (fun a b => by
      have e := bΦ (j i *ᵥ a) (j' l *ᵥ b)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hj i).2 Φ, (hj' l).2 Φ, Matrix.smul_mulVec,
        Matrix.smul_mulVec] at e
      simp only [map_smul, LinearMap.smul_apply, Pi.zero_apply, nrm, mul_zero, cpow_zero, one_smul, smul_eq_mul] at e
      simp only [LinearMap.compl₁₂_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [div_mul_eq_mul_div, eq_div_iff z0, ← e, hz, nrm]
      ring) hil
  rw [norm_div, one_le_div (norm_pos_iff.2 z0)] at key
  refine lt_of_lt_of_le ?_ key
  rw [hz, norm_nrm, hΦ]
  refine Real.rpow_lt_rpow_of_exponent_lt hq ?_
  push_cast
  linarith [(abs_lt.1 (ht l)).2]

theorem tensor_dual_lfactor_inv_ne_zero_of_half_le_re {N : ℕ} {V : WD x n} {V' : WD x n'} {U U' : WD x N} (hT : V.IsTensorProductWD V' U) (hV : V.IsTemperedParameter)
    {K : ℕ} {d : Fin K → ℕ} {W : ∀ i, WD x (d i)} {t : Fin K → ℂ} (hW : ∀ i, (W i).IsEssentiallyDiscreteParameter 0)
    (ht : ∀ i, |(t i).re| < 1 / 2) (hS : WD.IsSum W t V') (hd : U.IsDual U') (Φ : x.W) (hΦ : deg Φ = -1)
    (w : ℂ) (hw : 1 / 2 ≤ w.re) : U'.WeilDeligneLFactorInv Φ w ≠ 0 := by
  intro h'
  have hq := qR_one_lt x
  have hpos : 0 < x.q := by linarith [q_one_lt x]
  have hq0 : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  obtain ⟨a', ha', hN', he'⟩ := exists_eigenvector_ker_monodromy_of_inverse_lFactor_zero U' Φ w h'
  obtain ⟨B, hB1, hB2⟩ := hd
  have hb : B.val *ᵥ a' ≠ 0 := by
    intro e
    refine ha' ?_
    have := congrArg (B⁻¹.val *ᵥ ·) e
    simpa [Matrix.mulVec_mulVec] using this
  have hbN : U.Nᵀ *ᵥ (B.val *ᵥ a') = 0 := by
    rw [Matrix.mulVec_mulVec, hB1, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hN', Matrix.mulVec_zero, neg_zero]
  have hbe : (U.ρ Φ)ᵀ *ᵥ (B.val *ᵥ a') = (x.q : ℂ) ^ (-w) • (B.val *ᵥ a') := by
    have e := congrArg (· *ᵥ a') (hB2 Φ)
    simp only [← Matrix.mulVec_mulVec, he', Matrix.mulVec_smul] at e
    conv_rhs => rw [← e]
    rw [smul_smul, ← cpow_add _ _ hq0, neg_add_cancel, cpow_zero, one_smul]
  have l2 := tensor_monodromy_coker_eigenvalue_norm_gt hT hV hW ht hS Φ hΦ _ _ hb hbN hbe
  rw [Complex.norm_natCast_cpow_of_pos hpos, Real.rpow_lt_rpow_left_iff hq] at l2
  simp only [neg_re] at l2
  linarith

end ArtinGaloisProofs.a5x_pole
