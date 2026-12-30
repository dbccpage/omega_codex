import Mathlib

open Matrix Polynomial IsUltrametricDist

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriMatrixBounds
section
variable {K ι : Type} [NormedField K] [IsUltrametricDist K] [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {M N : Matrix ι ι K} {S T : ℝ} {a b e : ι}

def sz (w : ι → ℝ) (M : Matrix ι ι K) (a b : ι) : ℝ := ‖M a b‖ * (w a / w b)
def Bd (w : ι → ℝ) (T : ℝ) (M : Matrix ι ι K) : Prop := ∀ a b, sz w M a b ≤ T

theorem det_le (u w : ι → ℝ) (h : ∀ a b, ‖M a b‖ ≤ u a * w b) : ‖M.det‖ ≤ ∏ a, u a * w a := by
  rw [det_apply']
  obtain ⟨σ, -, hσ⟩ := exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty fun σ : Equiv.Perm ι => ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i
  refine hσ.trans ?_
  rw [norm_mul, norm_prod, Finset.prod_mul_distrib, ← σ.prod_comp' Finset.univ (fun a _ => u a) (by simp), ← Finset.prod_mul_distrib]
  refine (mul_le_of_le_one_left (by positivity) (norm_intCast_le_one K _)).trans ?_
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => h _ _

variable (hw : ∀ a, 0 < w a)
include hw

theorem sz_nonneg : 0 ≤ sz w M a b := by have := hw a; have := hw b; unfold sz; positivity
theorem sz_le : sz w M a b ≤ T ↔ ‖M a b‖ ≤ T / w a * w b := by
  have := hw a; have := hw b
  rw [sz, ← le_div_iff₀ (by positivity)]; congr! 1; field_simp
theorem sz_term : ‖M a e * N e b‖ * (w a / w b) = sz w M a e * sz w N e b := by
  have := hw e; have := hw b
  rw [sz, sz, norm_mul]; field_simp
theorem sz_mul : ∃ e, sz w (M * N) a b ≤ sz w M a e * sz w N e b := by
  obtain ⟨e, -, h⟩ := exists_norm_finsetSum_le_of_nonempty ⟨a, Finset.mem_univ a⟩ fun e => M a e * N e b
  exact ⟨e, (mul_le_mul_of_nonneg_right h (div_pos (hw a) (hw b)).le).trans_eq (sz_term hw)⟩
theorem bd_one : Bd w 1 (1 : Matrix ι ι K) := fun a b => by
  rw [sz, one_apply]; split_ifs with h
  · simp [h, (hw b).ne']
  · simp
theorem bd_mul (hM : Bd w S M) (hN : Bd w T N) : Bd w (S * T) (M * N) := fun a b =>
  let ⟨e, h⟩ := sz_mul hw; h.trans (mul_le_mul (hM a e) (hN e b) (sz_nonneg hw) ((sz_nonneg hw).trans (hM a e)))
theorem bd_det (hM : Bd w T M) : ‖M.det‖ ≤ T ^ Fintype.card ι := by
  refine (det_le (fun a => T / w a) w fun a b => (sz_le hw).1 (hM a b)).trans_eq ?_
  simp [(hw _).ne']
theorem bd_inv (hM : Bd w T M) (hT : 0 < T) (hd : ‖M.det‖ = T ^ Fintype.card ι) : Bd w T⁻¹ M⁻¹ := fun a b => by
  have := hw a; have := hw b
  have h := det_le (M := M.updateRow b (Pi.single a 1)) (fun c => T / w c * if c = b then w b / w a / T else 1) w fun c d => by
    have := hw d
    rw [updateRow_apply]; split_ifs with h
    · rw [Pi.single_apply, h]; split_ifs with h'
      · rw [h', norm_one]; exact le_of_eq (by field_simp)
      · rw [norm_zero]; positivity
    · rw [mul_one]; exact (sz_le hw).1 (hM c d)
  simp only [mul_right_comm _ _ (w _), div_mul_cancel₀ _ (hw _).ne', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_ite_eq'] at h
  rw [sz_le hw, inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv, norm_smul, norm_inv, hd, inv_mul_le_iff₀ (by positivity)]
  exact h.trans_eq (by field_simp)
theorem bd_coeff (hM : Bd w T M) (h0 : 0 ≤ T) (hT : T < 1) {i : ℕ} (hi : i < Fintype.card ι) : ‖M.charpoly.coeff i‖ < 1 := by
  have h := charpoly_coeff_eq_sum_minors M (Fintype.card ι - i) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hi.le] at h
  rw [h, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine lt_of_le_of_lt (norm_sum_le_of_forall_le_of_nonneg (pow_nonneg h0 _) fun s hs => ?_) (pow_lt_one₀ h0 hT (Nat.sub_ne_zero_of_lt hi))
  refine (bd_det (w := fun a : s => w a) (fun a => hw a) fun a b => hM a b).trans_eq ?_
  rw [Fintype.card_coe, (Finset.mem_powersetCard.1 hs).2]
theorem tight (hM : Bd w S M) (hN : Bd w T N) (hS : 0 < S) (hT : 0 < T) (h : S * T ≤ sz w (M * N) a b) : ∃ e, sz w M a e = S ∧ sz w N e b = T := by
  obtain ⟨e, he⟩ := sz_mul hw (M := M) (N := N) (a := a) (b := b)
  have h1 := hM a e; have h2 := hN e b
  have h3 := sz_nonneg hw (M := M) (a := a) (b := e); have h4 := sz_nonneg hw (M := N) (a := e) (b := b)
  exact ⟨e, h1.antisymm (by nlinarith), h2.antisymm (by nlinarith)⟩
theorem ex_max [Nonempty ι] (h : M.det ≠ 0) : ∃ a b, 0 < sz w M a b ∧ Bd w (sz w M a b) M := by
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : ι × ι => sz w M p.1 p.2
  have hb : Bd w (sz w M p.1 p.2) M := fun a b => hp (a, b)
  refine ⟨p.1, p.2, (sz_nonneg hw).lt_of_ne fun h0 => h ?_, hb⟩
  simpa [← h0] using bd_det hw hb
theorem det_eq (hM : Bd w S M) (hN : Bd w T N) (hS : 0 < S) (hT : 0 < T) (h1 : sz w M a e = S) (h2 : sz w N e b = T)
    (hu : ∀ c, sz w N c b = T → c = e) (h : M * N = 1) : ‖M.det‖ = S ^ Fintype.card ι := by
  have hr := (div_pos (hw a) (hw b)).le
  have hz (c d) : sz w (N.updateRow e 0) c d = if c = e then 0 else sz w N c d := by
    rw [sz, updateRow_apply]; split_ifs <;> simp [sz]
  have e1 : M a e * N e b = (1 : Matrix ι ι K) a b + -(M * N.updateRow e 0) a b := by
    rw [← h, ← sub_eq_add_neg, ← Matrix.sub_apply, ← mul_sub, mul_apply, Finset.sum_eq_single e] <;> simp +contextual [updateRow_apply]
  have e2 := mul_le_mul_of_nonneg_right ((congrArg norm e1).trans_le (norm_add_le_max _ _)) hr
  rw [sz_term hw, h1, h2, max_mul_of_nonneg _ _ hr, norm_neg, le_max_iff] at e2
  have e3 : S * T ≤ 1 := by
    refine e2.elim (·.trans (bd_one hw a b)) fun e2 => ?_
    obtain ⟨c, -, hc⟩ := tight hw hM (N := N.updateRow e 0) (fun c d => by rw [hz]; split_ifs; exacts [hT.le, hN c d]) hS hT e2
    rw [hz] at hc; split_ifs at hc with h'
    exacts [absurd hc hT.ne, absurd (hu c hc) h']
  have e4 : ‖M.det‖ * ‖N.det‖ = 1 := by rw [← norm_mul, ← det_mul, h, det_one, norm_one]
  refine (bd_det hw hM).antisymm ?_
  calc S ^ Fintype.card ι = ‖M.det‖ * (S ^ Fintype.card ι * ‖N.det‖) := by rw [mul_left_comm, e4, mul_one]
    _ ≤ ‖M.det‖ * (S * T) ^ Fintype.card ι := by rw [mul_pow]; gcongr; exact bd_det hw hN
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) e3)
end

variable {K : Type} [Field K] {n : ℕ}

theorem ex_charpoly {p : K[X]} (hp : p.Monic) (hn : p.natDegree = n) : ∃ M : Matrix (Fin n) (Fin n) K, M.charpoly = p := by
  subst hn
  exact ⟨_, (charpoly_leftMulMatrix (AdjoinRoot.powerBasis hp.ne_zero)).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic hp)⟩

theorem companion (hn : 1 ≤ n) (x : GL (Fin n) K) (hx : Irreducible x.val.charpoly) {t : K} (ht : t ≠ 0) : ∃ g : GL (Fin n) K,
    (g⁻¹ * x * g).val = of fun a b : Fin n => if b.val + 1 = n then -x.val.charpoly.coeff a * (t ^ a.val / t ^ b.val) else if a.val = b.val + 1 then t else 0 := by
  classical
  let o : Fin n := ⟨0, hn⟩
  let g : Matrix (Fin n) (Fin n) K := of fun a b => (t ^ b.val)⁻¹ * (x.val ^ b.val) a o
  have hd : x.val.charpoly.natDegree = n := by simp
  have hg : g.det ≠ 0 := fun h0 => by
    obtain ⟨y, hy, h⟩ := exists_mulVec_eq_zero_iff.2 h0
    let f := ofFn n fun b : Fin n => y b * (t ^ b.val)⁻¹
    have hf : f ≠ 0 := fun h => hy (funext fun b => by
      simpa [f, ht] using congrArg (coeff · b) h)
    obtain ⟨u, z, e⟩ := hx.coprime_iff_not_dvd.2 ((charpoly_monic _).not_dvd_of_natDegree_lt hf (hd.symm ▸ ofFn_natDegree_lt hn _))
    have e := congrArg (aeval x.val · o o) e
    have this (a : Fin n) : aeval x.val f a o = 0 := by
      refine Eq.trans ?_ (congrFun h a)
      simp [f, g, ofFn_eq_sum_monomial, mulVec, dotProduct, Matrix.sum_apply, aeval_monomial, ← Algebra.smul_def, mul_comm]
    simp [aeval_self_charpoly, mul_apply, this] at e
  refine ⟨GeneralLinearGroup.mkOfDetNeZero g hg, ?_⟩
  rw [mul_assoc, Units.val_mul, Units.inv_mul_eq_iff_eq_mul]
  ext a b
  have e : (x.val * g) a b = (t ^ b.val)⁻¹ * (x.val ^ (b.val + 1)) a o := by
    simp [g, pow_succ', mul_apply, Finset.mul_sum, mul_left_comm]
  refine e.trans (Eq.trans ?_ (mul_apply (M := g)).symm)
  simp only [of_apply, g]
  split_ifs with h
  · have c := aeval_self_charpoly x.val
    rw [aeval_eq_sum_range, Finset.sum_range_succ, (charpoly_monic _).coeff_natDegree, hd, one_smul, Finset.sum_range, add_eq_zero_iff_neg_eq] at c
    rw [h, ← c]
    simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
    congr! 2; field_simp
  · rw [Finset.sum_eq_single ⟨b.val + 1, by omega⟩ (fun c _ hc => by rw [ite_eq_right fun h => hc (Fin.ext h), mul_zero]) (by simp), ite_eq_left rfl]
    field_simp; ring

end GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriMatrixBounds
