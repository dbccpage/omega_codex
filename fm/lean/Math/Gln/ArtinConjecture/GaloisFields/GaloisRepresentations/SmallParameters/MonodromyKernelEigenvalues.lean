import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FrobeniusEigenvalues
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmallParameterLocalFactorBounds
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF} {m n k : ℕ} {V : WD x m} {U : WD x n} {j : Matrix (Fin n) (Fin m) ℂ}

def coef (x : LocalCorrespondence.LF) (k l : ℕ) (Φ : x.W) : ℂ := nrm 1 Φ ^ l * nrm (-k / 2) Φ

theorem norm_coef (Φ : x.W) (hΦ : deg Φ = -1) (k l : ℕ) : ‖coef x k l Φ‖ = (x.q : ℝ) ^ ((k : ℝ) / 2 - l) := by
  have hq : (0 : ℝ) < x.q := by linarith [qR_one_lt x]
  rw [coef, norm_mul, norm_pow, norm_nrm, norm_nrm, hΦ, ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
    ← Real.rpow_add hq]
  congr 1
  simp
  ring

def comb (U : WD x n) (j : Matrix (Fin n) (Fin m) ℂ) (k : ℕ) : (Fin (k + 1) → Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  ∑ i : Fin (k + 1), (U.N ^ i.val * j).mulVecLin ∘ₗ LinearMap.proj i

theorem comb_apply (a : Fin (k + 1) → Fin m → ℂ) : comb U j k a = ∑ i, (U.N ^ i.val * j) *ᵥ a i := by
  simp [comb, LinearMap.sum_apply]

theorem comb_bij (hn : n = (k + 1) * m) (hsp : ⨆ i : ℕ, LinearMap.range (U.N ^ i * j).mulVecLin = ⊤)
    (htop : U.N ^ (k + 1) * j = 0) : Function.Bijective (comb U j k) := by
  have hs : LinearMap.range (comb U j k) = ⊤ := by
    rw [eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    by_cases hi : i ≤ k
    · refine ⟨Pi.single ⟨i, by omega⟩ a, ?_⟩
      rw [comb_apply, Finset.sum_eq_single ⟨i, by omega⟩]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · have : U.N ^ i * j = 0 := by
        rw [show i = (i - (k + 1)) + (k + 1) by omega, pow_add, Matrix.mul_assoc, htop, Matrix.mul_zero]
      simp [this]
  have hs' : Function.Surjective (comb U j k) := LinearMap.range_eq_top.1 hs
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs', hs'⟩
  simp [Module.finrank_pi_fintype, hn]

theorem monodromy_pow_mul_eq_zero (hV : V.Irr) (hn : n = (k + 1) * m) (h : ∀ w, U.ρ w * j = nrm (-k / 2) w • (j * V.ρ w)) :
    U.N ^ (k + 1) * j = 0 :=
  WeilDeligneDictionary.WeilDeligneSpecial.top_zero U.nil hV.1 hn fun l hl a ha =>
    WeilDeligneDictionary.WeilDeligneSpecial.inj_of hV (fun w => nrm (-k / 2) w) (fun w => nrm_ne _ w) h (fun w => nrm_ne _ w) l hl a ha

theorem det_frobenius_tensor_special (hn : n = (k + 1) * m) (hb : Function.Bijective (comb U j k))
    (h : ∀ w, U.ρ w * j = nrm (-k / 2) w • (j * V.ρ w)) (Φ : x.W) :
    (U.ρ Φ).det = (∏ l : Fin (k + 1), coef x k l Φ) ^ m * (V.ρ Φ).det ^ (k + 1) := by
  let e : Fin n ≃ Fin m × Fin (k + 1) :=
    ((finCongr hn).trans finProdFinEquiv.symm).trans (Equiv.prodComm _ _)
  let J : Matrix (Fin m × Fin (k + 1)) (Fin m × Fin (k + 1)) ℂ := Matrix.of fun p c => (U.N ^ c.2.val * j) (e.symm p) c.1
  let A : Matrix (Fin m × Fin (k + 1)) (Fin m × Fin (k + 1)) ℂ := (U.ρ Φ).submatrix e.symm e.symm
  have hJ : IsUnit J.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    have key : ∀ u : Fin m × Fin (k + 1) → ℂ, ∀ p, (J *ᵥ u) p = comb U j k (fun l i => u (i, l)) (e.symm p) := by
      intro u p
      rw [comb_apply, Finset.sum_apply]
      simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    have := hb.1 (a₁ := fun l i => u (i, l)) (a₂ := fun l i => v (i, l)) (funext fun a => by
      have h' := congr_fun huv (e a)
      rwa [key, key, e.symm_apply_apply] at h')
    exact funext fun p => congr_fun (congr_fun this p.2) p.1
  have hrel : A * J = J * Matrix.blockDiagonal fun l : Fin (k + 1) => coef x k l Φ • V.ρ Φ := by
    ext p c
    obtain ⟨i, l⟩ := c
    have e1 := congr_fun (congr_fun (WeilDeligneDictionary.WeilDeligneSpecial.B_rel Φ (h Φ) l.val) (e.symm p)) i
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at e1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [A, J, Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_apply]
    rw [Equiv.sum_comp e.symm fun a => U.ρ Φ (e.symm p) a * ∑ b, (U.N ^ l.val) a b * j b i, e1,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single l (fun o _ ho => by simp [Matrix.blockDiagonal_apply, ho]) (by simp)]
    simp [Matrix.blockDiagonal_apply, Matrix.mul_apply, coef]
    ring
  have := congrArg Matrix.det hrel
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm J.det] at this
  have h2 := hJ.mul_right_cancel this
  rw [show A.det = (U.ρ Φ).det from Matrix.det_submatrix_equiv_self _ _, Matrix.det_blockDiagonal] at h2
  rw [h2]
  simp only [Matrix.det_smul, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
    Finset.card_univ]

theorem norm_det_base (hV : V.Irr) (hn : n = (k + 1) * m) (hb : Function.Bijective (comb U j k))
    (h : ∀ w, U.ρ w * j = nrm (-k / 2) w • (j * V.ρ w)) (Φ : x.W) (hΦ : deg Φ = -1)
    (hd : ‖(U.ρ Φ).det‖ = 1) : ‖(V.ρ Φ).det‖ = 1 := by
  have hq : (0 : ℝ) < x.q := by linarith [qR_one_lt x]
  set p : ℝ := ∏ l : Fin (k + 1), (x.q : ℝ) ^ ((k : ℝ) / 2 - l.val) with hp
  have hrev : p = ∏ l : Fin (k + 1), (x.q : ℝ) ^ ((k : ℝ) / 2 - (Fin.rev l).val) :=
    (Equiv.prod_comp Fin.revPerm fun l : Fin (k + 1) => (x.q : ℝ) ^ ((k : ℝ) / 2 - l.val)).symm
  have hp2 : p * p = 1 := by
    conv_lhs => arg 2; rw [hrev]
    rw [hp, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← Real.rpow_add hq, Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring_nf
    simp
  have hp1 : p = 1 := by nlinarith [show 0 ≤ p by positivity]
  have e := congrArg (‖·‖) (det_frobenius_tensor_special hn hb h Φ)
  simp only [norm_mul, norm_pow, norm_prod, norm_coef Φ hΦ, hd] at e
  rw [← hp, hp1, one_pow, one_mul] at e
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero k)).1 e.symm

theorem Uν_ne (Φ : x.W) (k l : ℕ) : coef x k l Φ ≠ 0 := mul_ne_zero (pow_ne_zero _ (nrm_ne _ _)) (nrm_ne _ _)

theorem frobenius_eigenvalue_bounds_on_ker {U : WD x n} (hU : U.IsEssentiallyDiscreteParameter 0) (Φ : x.W) (hΦ : deg Φ = -1) (μ : ℂ) (a : Fin n → ℂ) (ha : a ≠ 0) :
    (U.N *ᵥ a = 0 → U.ρ Φ *ᵥ a = μ • a → ‖μ‖ ≤ 1) ∧ (U.Nᵀ *ᵥ a = 0 → (U.ρ Φ)ᵀ *ᵥ a = μ • a → 1 ≤ ‖μ‖) := by
  obtain ⟨⟨m, k, V, hV, hn, j, hsp, hρ⟩, hdet⟩ := hU
  have hq := qR_one_lt x
  have htop := monodromy_pow_mul_eq_zero hV hn hρ
  have hb := comb_bij hn hsp htop
  have hd : ‖(V.ρ Φ).det‖ = 1 := norm_det_base hV hn hb hρ Φ hΦ (by rw [hdet, norm_nrm]; simp)
  constructor
  · intro hN he
    obtain ⟨c, hc⟩ := hb.2 a
    rw [comb_apply] at hc
    have h0 : comb U j k (Fin.cons 0 fun l : Fin k => c l.castSucc) = 0 := by
      rw [comb_apply, Fin.sum_univ_succ, Fin.cons_zero, Matrix.mulVec_zero, zero_add]
      have := hN
      rw [← hc, Matrix.mulVec_sum, Fin.sum_univ_castSucc] at this
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', Fin.val_last, htop, Matrix.zero_mulVec,
        add_zero] at this
      simpa using this
    have hc0 : ∀ l : Fin k, c l.castSucc = 0 := fun l => by
      have := congr_fun (hb.1 (h0.trans (map_zero _).symm)) l.succ
      simpa using this
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun l _ => by rw [hc0 l, Matrix.mulVec_zero]), zero_add,
      Fin.val_last] at hc
    have hcl : c (Fin.last k) ≠ 0 := fun h => ha (by rw [← hc, h, Matrix.mulVec_zero])
    rw [← hc, Matrix.mulVec_mulVec, WeilDeligneDictionary.WeilDeligneSpecial.B_rel Φ (hρ Φ), Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at he
    have hi : U.N ^ k * j ≠ 0 := fun h => ha (by rw [← hc, h, Matrix.zero_mulVec])
    have e : coef x k k Φ • (V.ρ Φ *ᵥ c (Fin.last k)) = μ • c (Fin.last k) := sub_eq_zero.1
      (WeilDeligneDictionary.WeilDeligneSpecial.inj_of hV (fun w => nrm (-k / 2) w) (fun w => nrm_ne _ w) hρ (fun w => nrm_ne _ w) k hi _
        (by rw [Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_smul, Matrix.mulVec_smul, coef]; exact he))
    have e' : V.ρ Φ *ᵥ c (Fin.last k) = (μ / coef x k k Φ) • c (Fin.last k) := by
      rw [div_eq_inv_mul, ← smul_smul, ← e, inv_smul_smul₀ (Uν_ne Φ k k)]
    have := norm_eig V hV Φ hΦ hd _ _ hcl (.inl e')
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (Uν_ne Φ k k)), norm_coef Φ hΦ] at this
    rw [this]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  · intro hN he
    have hne : jᵀ *ᵥ a ≠ 0 := by
      intro h0
      refine ha (dotProduct_eq_zero a fun y => ?_)
      obtain ⟨c, rfl⟩ := hb.2 y
      rw [comb_apply, dotProduct_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
        Matrix.transpose_pow]
      rcases Nat.eq_zero_or_pos i.val with hi | hi
      · simp [hi, h0]
      · obtain ⟨l, hl⟩ : ∃ l, i.val = l + 1 := ⟨i.val - 1, by omega⟩
        rw [hl, pow_succ, ← Matrix.mulVec_mulVec, hN]
        simp
    have e := congrArg (fun A : Matrix (Fin n) (Fin m) ℂ => Aᵀ *ᵥ a) (hρ Φ)
    simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, he,
      Matrix.mulVec_smul] at e
    have hc := nrm_ne (-k / 2) Φ
    have e' : (V.ρ Φ)ᵀ *ᵥ (jᵀ *ᵥ a) = (μ / nrm (-k / 2) Φ) • (jᵀ *ᵥ a) := by
      rw [div_eq_inv_mul, ← smul_smul, e, inv_smul_smul₀ hc]
    have := norm_eig V hV Φ hΦ hd _ _ hne (.inr e')
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hc), norm_nrm, hΦ] at this
    rw [this]
    exact Real.one_le_rpow hq.le (by simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

end ArtinGaloisProofs.SmallParameterLocalFactorBounds
