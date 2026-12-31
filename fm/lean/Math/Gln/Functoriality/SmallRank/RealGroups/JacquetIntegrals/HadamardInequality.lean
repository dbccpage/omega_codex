import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.FourierInjectivity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Jac
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem mul_conjTranspose_diag_eq_sum_sq (x : Matrix (Fin n) (Fin n) 𝕜) (a) : (x * xᴴ) a a = ((∑ c, ‖x a c‖ ^ 2 : ℝ) : 𝕜) := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj]
theorem row_eq (b : G 𝕜 n) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : ∑ c, ‖(b * k).val a c‖ ^ 2 = ∑ c, ‖b.val a c‖ ^ 2 := by
  have := congrFun (congrFun (B.gram_mul_maximalCompact b hk) a) a
  rw [Matrix.mul_one, mul_conjTranspose_diag_eq_sum_sq, mul_conjTranspose_diag_eq_sum_sq] at this
  exact RCLike.ofReal_injective this
theorem diag_le (b : G 𝕜 n) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : ‖b.val a a‖ ^ 2 ≤ ∑ c, ‖(b * k).val a c‖ ^ 2 := by
  rw [row_eq b hk]
  exact Finset.single_le_sum (f := fun c => ‖b.val a c‖ ^ 2) (fun c _ => by positivity) (Finset.mem_univ a)
theorem dI_sq_le_sum_norm_sq (g : G 𝕜 n) (a) : dI g a ^ 2 ≤ ∑ c, ‖g.val a c‖ ^ 2 := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  rw [B.dI_triangular_mul_compact hb hk]
  exact diag_le b hk a
theorem K_row {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : ∑ c, ‖k.val a c‖ ^ 2 = 1 := by
  have := congrFun (congrFun (B.K_mul hk) a) a
  rw [mul_conjTranspose_diag_eq_sum_sq, Matrix.one_apply_eq] at this
  exact_mod_cast this
theorem K_det {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : ‖k.val.det‖ = 1 := by
  have := congrArg Matrix.det (B.K_mul hk)
  rw [det_mul, det_conjTranspose, det_one, RCLike.star_def, RCLike.mul_conj] at this
  have h2 : ‖k.val.det‖ ^ 2 = 1 := by exact_mod_cast this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
theorem tri_det' {b : Matrix (Fin n) (Fin n) 𝕜} (hb : b.BlockTriangular id) : b.det = ∏ a, b a a :=
  Matrix.det_of_isUpperTriangular hb
theorem had (N : Matrix (Fin n) (Fin n) 𝕜) (h : ∀ r, ∑ c, ‖N r c‖ ^ 2 ≤ 1) : ‖N.det‖ ≤ 1 := by
  by_cases hd : N.det = 0
  · simp [hd]
  obtain ⟨b, k, hk, hb, e⟩ := iwasawa_decomposition₂ (GeneralLinearGroup.mkOfDetNeZero N hd)
  have hN : N = (b * k).val := by rw [← e]; rfl
  have h1 : ∀ a, ‖b.val a a‖ ≤ 1 := fun a => by
    have := diag_le b hk a
    rw [← hN] at this
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (this.trans (h a))
  rw [hN, Units.val_mul, det_mul, norm_mul, K_det hk, mul_one, tri_det' hb, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => h1 a
theorem minorBound_zero_eq_norm_det (g : G 𝕜 n) : RowExteriorNorm 0 g = ‖g.val.det‖ := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  rw [Units.val_mul, det_mul, norm_mul, K_det hk, mul_one, tri_det' hb, norm_prod, RowExteriorNorm]
  simp [B.dI_triangular_mul_compact hb hk]
theorem norm_det_le_lowerRowsVolume (x : G 𝕜 n) (a : ℕ) (M : Matrix (Fin n) (Fin n) 𝕜) (hr : ∀ r : Fin n, a ≤ r.val → ∀ c, M r c = x.val r c)
    (hu : ∀ r : Fin n, r.val < a → ∑ c, ‖M r c‖ ^ 2 ≤ 1) : ‖M.det‖ ≤ RowExteriorNorm a x := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ x
  let N : Matrix (Fin n) (Fin n) 𝕜 := fun r c => if a ≤ r.val then k.val r c else M r c
  have e : M = B.pad (fun r : Fin n => a ≤ r.val) b.val * N := by
    ext r c
    rw [Matrix.mul_apply]
    by_cases hra : a ≤ r.val
    · rw [hr r hra c, Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : a ≤ d.val
      · simp [B.pad, hra, hd, N]
      · have h0 : b.val r d = 0 := B.tri_P hb a r d hra hd
        have h1 : r ≠ d := fun e => hd (e ▸ hra)
        simp [B.pad, hra, hd, h0, Matrix.one_apply_ne h1]
    · have e1 : ∀ d, B.pad (fun r : Fin n => a ≤ r.val) b.val r d * N d c = (1 : Matrix (Fin n) (Fin n) 𝕜) r d * N d c := fun d => by
        simp [B.pad, hra]
      rw [Finset.sum_congr rfl fun d _ => e1 d, ← Matrix.mul_apply, Matrix.one_mul]
      simp [N, hra]
  have h1 : ‖N.det‖ ≤ 1 := had N fun r => by
    by_cases hra : a ≤ r.val
    · simp only [N, hra, if_true]; exact (K_row hk r).le
    · simp only [N, hra, if_false]; exact hu r (not_le.1 hra)
  have h2 : ‖(B.pad (fun r : Fin n => a ≤ r.val) b.val).det‖ = RowExteriorNorm a (b * k) := by
    rw [B.det_pad_tri hb, norm_prod, RowExteriorNorm]
    simp only [B.dI_triangular_mul_compact hb hk]
  rw [e, det_mul, norm_mul, h2]
  exact mul_le_of_le_one_right (B.zero_lt_rowExteriorNorm _ _).le h1
theorem J_mul (J : G 𝕜 n) (hJ : ∀ r c, J.val r c = if c = r.rev then 1 else 0) (x : G 𝕜 n) (r c) : (J * x).val r c = x.val r.rev c := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single r.rev]
  · rw [hJ]; simp
  · intro d _ h; rw [hJ]; simp [h]
  · simp
def tM (u : G 𝕜 n) (i : Fin n) (s : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) 𝕜 :=
  fun r c => if r ≤ i then u.val r (s c) else (1 : Matrix (Fin n) (Fin n) 𝕜) r c
theorem tri_le (J : G 𝕜 n) (hJ : ∀ r c, J.val r c = if c = r.rev then 1 else 0) (u : G 𝕜 n) (i : Fin n) (s : Equiv.Perm (Fin n))
    (hs : ∀ r c : Fin n, r ≤ i → c < r → u.val r (s c) = 0) : ‖∏ r, tM u i s r r‖ ≤ RowExteriorNorm (n - 1 - i.val) (J * u) := by
  have ht : (tM u i s).BlockTriangular id := fun r c (h : c < r) => by
    unfold tM
    split_ifs with hr
    · exact hs r c hr h
    · exact Matrix.one_apply_ne h.ne'
  let M : Matrix (Fin n) (Fin n) 𝕜 := ((tM u i s).submatrix Fin.rev id).submatrix id s.symm
  have hM : ‖M.det‖ = ‖∏ r, tM u i s r r‖ := by
    have e : (tM u i s).submatrix Fin.rev id = (tM u i s).submatrix (Fin.revPerm) id := rfl
    simp only [M]
    rw [det_permute', e, det_permute, tri_det' ht]
    have hsg : ∀ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := fun σ => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp only [norm_mul, hsg, one_mul]
  rw [← hM]
  have hrev : ∀ r : Fin n, r.rev ≤ i ↔ n - 1 - i.val ≤ r.val := fun r => by
    rw [Fin.le_def, Fin.val_rev]; have := r.2; have := i.2; omega
  refine norm_det_le_lowerRowsVolume _ _ M (fun r hr c => ?_) fun r hr => ?_
  · rw [J_mul J hJ]
    simp [M, tM, (hrev r).2 hr]
  · have h1 : ¬ r.rev ≤ i := fun h => absurd ((hrev r).1 h) (not_le.2 hr)
    have h2 : ∀ c, M r c = (1 : Matrix (Fin n) (Fin n) 𝕜) r.rev (s.symm c) := fun c => by simp [M, tM, h1]
    simp only [h2]
    rw [Finset.sum_eq_single (s r.rev)]
    · rw [Equiv.symm_apply_apply, Matrix.one_apply_eq]; simp
    · intro c _ hc
      have : r.rev ≠ s.symm c := fun e => hc (by rw [e]; simp)
      simp [Matrix.one_apply_ne this]
    · simp
theorem ent_le (J : G 𝕜 n) (hJ : ∀ r c, J.val r c = if c = r.rev then 1 else 0) {u : G 𝕜 n} (hu : UniT u) {i j : Fin n} (hij : i < j) :
    ‖u.val i j‖ ≤ RowExteriorNorm (n - 1 - i.val) (J * u) := by
  have low : ∀ r c : Fin n, c < r → u.val r c = 0 := fun r c h => by
    rw [hu r c h.le]; exact Matrix.one_apply_ne h.ne'
  have hs : ∀ r c : Fin n, r ≤ i → c < r → u.val r (Equiv.swap i j c) = 0 := fun r c hr hc => by
    rw [Equiv.swap_apply_of_ne_of_ne (hc.trans_le hr).ne (hc.trans_le (hr.trans hij.le)).ne]
    exact low r c hc
  have := tri_le J hJ u i (Equiv.swap i j) hs
  have e : ∏ r, tM u i (Equiv.swap i j) r r = u.val i j := by
    rw [Finset.prod_eq_single i]
    · simp [tM]
    · intro r _ hr
      unfold tM
      split_ifs with h
      · have h' : r < i := lt_of_le_of_ne h hr
        rw [Equiv.swap_apply_of_ne_of_ne hr (h'.trans hij).ne, hu r r le_rfl]; simp
      · simp
    · simp
  rwa [e] at this
theorem one_le_lowerRowsVolume_antidiagonal_mul (J : G 𝕜 n) (hJ : ∀ r c, J.val r c = if c = r.rev then 1 else 0) {u : G 𝕜 n} (hu : UniT u) (a : ℕ) :
    1 ≤ RowExteriorNorm a (J * u) := by
  by_cases ha : a < n
  · let i : Fin n := ⟨n - 1 - a, by omega⟩
    have hs : ∀ r c : Fin n, r ≤ i → c < r → u.val r ((1 : Equiv.Perm (Fin n)) c) = 0 := fun r c hr hc => by
      rw [Equiv.Perm.one_apply, hu r c hc.le]; exact Matrix.one_apply_ne hc.ne'
    have := tri_le J hJ u i 1 hs
    have e : ∏ r, tM u i 1 r r = 1 := Finset.prod_eq_one fun r _ => by
      unfold tM
      split_ifs
      · rw [Equiv.Perm.one_apply, hu r r le_rfl]; simp
      · simp
    rw [e, show n - 1 - i.val = a by simp only [i]; omega] at this
    simpa using this
  · have : RowExteriorNorm a (J * u) = 1 := Finset.prod_eq_one fun c hc => absurd (Finset.mem_filter.1 hc).2 (by have := c.2; omega)
    exact this.ge
end ArchimedeanWhittakerTheory.Jac
