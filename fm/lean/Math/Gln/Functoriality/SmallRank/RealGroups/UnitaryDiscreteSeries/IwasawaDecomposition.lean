import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.MatrixGroups
open Matrix Set Topology Function
open scoped InnerProductSpace ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Adm
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.HarishChandraAdmissibility
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} {n : ℕ}
theorem iwasawa_exists_unitary_mul_blockTriangular {g : Matrix (Fin n) (Fin n) ℂ} (hg : g.det ≠ 0) : ∃ k b : Matrix (Fin n) (Fin n) ℂ, kᴴ * k = 1 ∧ g = k * b ∧
    b.BlockTriangular id ∧ ∀ i, ∃ x : ℝ, 0 ≤ x ∧ b i i = x := by
  obtain ⟨U, T, hU, hT, e⟩ := qr g
  have d : ∀ i, (‖T i i‖ : ℂ) ≠ 0 := fun i z => hg (by
    rw [← e, det_mul, det_of_isUpperTriangular hT,
      Finset.prod_eq_zero (f := fun i => T i i) (Finset.mem_univ i) (by simpa using z), mul_zero])
  let p : Fin n → ℂ := fun i => T i i / (‖T i i‖ : ℂ)
  have pp : ∀ i, star (p i) * p i = 1 := fun i => by
    have := d i
    simp only [p, RCLike.star_def, map_div₀, Complex.conj_ofReal]
    rw [div_mul_div_comm, Complex.conj_mul']; field_simp
  refine ⟨U * diagonal p, diagonal (star p) * T, ?_, ?_, fun i j h => by rw [diagonal_mul, hT h, mul_zero],
    fun i => ⟨‖T i i‖, norm_nonneg _, ?_⟩⟩
  · rw [conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ, hU, one_mul, diagonal_conjTranspose, diagonal_mul_diagonal]
    simp only [Pi.star_apply, pp, diagonal_one]
  · rw [mul_assoc, ← mul_assoc (diagonal p), diagonal_mul_diagonal]
    simp only [Pi.star_apply, mul_comm (p _), pp, diagonal_one, one_mul, e]
  · have := d i
    rw [diagonal_mul]
    simp only [p, Pi.star_apply, RCLike.star_def, map_div₀, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, Complex.conj_mul']; field_simp
structure HermitianInvolutionNormalForm (P : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℤ) (ε : ℂ) : Prop where
  mono : Monotone w
  eps : ε = 1 ∨ ε = -1
  anti : ∀ i j, P i j ≠ 0 → w j = -w i
  inj : ∀ i j, w i = w j → i = j ∨ w i = 0
  mid : ∀ i j, w i = 0 → P i j = if i = j then ε else 0
theorem iwasawa_key_unitary_preserves_form {P : Matrix (Fin n) (Fin n) ℂ} {w ε} (h : HermitianInvolutionNormalForm P w ε) (hP : IsHermitianInvolution P) {k b : Matrix (Fin n) (Fin n) ℂ}
    (hk : kᴴ * k = 1) (hb : b.BlockTriangular id) (hd : ∀ i, ∃ x : ℝ, 0 ≤ x ∧ b i i = x)
    (e : k * b * P * (k * b)ᴴ = P) : k * P * kᴴ = P := by
  classical
  have hk' := mul_eq_one_comm.1 hk
  have q : ∀ A, kᴴ * (k * A) = A := fun A => by rw [← mul_assoc, hk, one_mul]
  have q' : ∀ A, k * (kᴴ * A) = A := fun A => by rw [← mul_assoc, hk', one_mul]
  have q'' : ∀ A, P * (P * A) = A := fun A => by rw [← mul_assoc, hP.2, one_mul]
  have e1 : b * (P * bᴴ * P) = kᴴ * P * k * P := by
    have := congrArg (fun A => kᴴ * A * k * P) e
    simpa only [conjTranspose_mul, mul_assoc, q] using this
  have b1 : ∀ i j, b i j ≠ 0 → w i ≤ w j := fun i j z => h.mono (not_lt.1 fun l => z (hb l))
  have c0 : ∀ i j, (P * bᴴ * P) i j = ∑ y, ∑ x, P i x * star (b y x) * P y j := fun i j => by
    simp only [mul_apply, conjTranspose_apply, Finset.sum_mul]
  have c1 : ∀ i j, (P * bᴴ * P) i j ≠ 0 → w i ≤ w j := fun i j z => by
    rw [c0] at z
    obtain ⟨y, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    obtain ⟨x, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    simp only [mul_ne_zero_iff, star_ne_zero] at z
    have := h.anti _ _ z.1.1; have := h.anti _ _ z.2; have := b1 _ _ z.1.2; omega
  set c := P * bᴴ * P
  have u1 : (b * c)ᴴ * (b * c) = 1 := by
    rw [e1]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP.h, mul_assoc, q, q', q'', hP.2]
  have t1 : (b * c).BlockTriangular w := BlockTriangular.mul (fun i j l => not_not.1 fun z => (b1 _ _ z).not_gt l)
    fun i j l => not_not.1 fun z => (c1 _ _ z).not_gt l
  have t2 : (b * c)ᴴ.BlockTriangular w := by
    let := invertibleOfLeftInverse _ _ u1
    rw [← inv_eq_left_inv u1]; exact blockTriangular_inv_of_blockTriangular t1
  let B : Matrix (Fin n) (Fin n) ℂ := of fun i j => if w i = 0 ∧ w j = 0 then b i j else 0
  have ee : ε * ε = 1 := by rcases h.eps with a | a <;> simp [a]
  have dec : b * c = diagonal (fun i => if w i = 0 then 0 else (b * c) i i) + B * Bᴴ := Matrix.ext fun i j => by
    have BB : (B * Bᴴ) i j = if w i = 0 ∧ w j = 0 then ∑ a, if w a = 0 then b i a * star (b j a) else 0 else 0 := by
      simp only [mul_apply, B, conjTranspose_apply, of_apply]
      by_cases a : w i = 0 <;> by_cases a' : w j = 0 <;> simp [a, a', apply_ite star]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    rw [Matrix.add_apply, BB, diagonal_apply]
    by_cases a : w i = 0 ∧ w j = 0
    · rw [if_pos a, if_pos a.1, ite_self, zero_add, mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with z
      · have : ∀ y, P y j = if y = j then ε else 0 := fun y => by
          rw [← hP.h, conjTranspose_apply, h.mid _ _ a.2]
          rcases h.eps with a | a <;> simp [a, eq_comm, apply_ite star]
        rw [c0]
        simp only [h.mid _ _ z, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [mul_right_comm ε, ee, one_mul]
      · by_contra y
        have := b1 _ _ (left_ne_zero_of_mul y); have := c1 _ _ (right_ne_zero_of_mul y); omega
    · rw [if_neg a, add_zero]
      split_ifs with x y
      · exact absurd ⟨y, x ▸ y⟩ a
      · rw [x]
      · rcases lt_trichotomy (w i) (w j) with l | l | l
        · exact star_eq_zero.1 (t2 l)
        · exact absurd ((h.inj _ _ l).resolve_left x) fun z => a ⟨z, l ▸ z⟩
        · exact t1 l
  have psd : (b * c).PosSemidef := by
    rw [dec]
    refine (posSemidef_diagonal_iff.2 fun i => ?_).add (posSemidef_self_mul_conjTranspose B)
    split_ifs with a
    · rfl
    rw [mul_apply]
    refine Finset.sum_nonneg fun x _ => ?_
    by_cases z : b i x * c x i = 0
    · exact z.ge
    obtain rfl : i = x := (h.inj _ _ (le_antisymm (b1 _ _ (left_ne_zero_of_mul z))
      (c1 _ _ (right_ne_zero_of_mul z)))).resolve_right a
    have p : ∀ i, 0 ≤ b i i := fun i => let ⟨x, a, b⟩ := hd i; b ▸ Complex.zero_le_real.2 a
    rw [c0]
    refine mul_nonneg (p i) (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => ?_)
    by_cases z : P i x * star (b y x) * P y i = 0
    · exact z.ge
    simp only [← ne_eq, mul_ne_zero_iff] at z
    have a1 := h.anti _ _ z.1.1
    have a2 := h.anti _ _ z.2
    obtain rfl : x = y := (h.inj x y (by omega)).resolve_right (by omega)
    rw [mul_right_comm, ← hP.1.apply x i]
    exact mul_nonneg (mul_star_self_nonneg _) (star_nonneg_iff.2 (p x))
  have u2 : b * c = 1 := by
    have : (1 + b * c) * (b * c - 1) = 0 := by
      rw [psd.1] at u1; rw [add_mul, mul_sub, mul_sub, u1]; simp
    exact sub_eq_zero.1 ((PosDef.one.add_posSemidef psd).isUnit.mul_right_eq_zero.1 this)
  have := congrArg (fun A => k * A * P * kᴴ) (e1.symm.trans u2)
  simp only [mul_assoc, q', q'', hk', mul_one, one_mul] at this
  rw [mul_assoc, ← this]
theorem nf (hS : IsHermitianInvolution S) : ∃ (U : Matrix ι (Fin (Fintype.card ι)) ℂ) (w : _) (ε : ℂ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    HermitianInvolutionNormalForm (Uᴴ * S * U) w ε := by
  obtain ⟨U, σ, ε, -, u1, -, e1, hσ, u3⟩ := bas hS (X := 0) (by simp) (by simp)
  let e := Fintype.equivFin ι
  let w : ι → ℤ := fun i => if σ i = i then 0 else if (e i : ℕ) < e (σ i) then (e i : ℕ) + 1 else -((e (σ i) : ℕ) + 1)
  let f := (Tuple.sort (w ∘ e.symm)).trans e.symm
  have ei : ∀ i j, (e i : ℕ) = e j → i = j := fun i j h => e.injective (Fin.ext h)
  have k : ∀ A : Matrix ι ι ℂ, (U.submatrix id f)ᴴ * A * U.submatrix id f = (Uᴴ * A * U).submatrix f f := fun A => rfl
  have w0 : ∀ i, w i = 0 → σ i = i := fun i h => by simp only [w] at h; split_ifs at h <;> first | assumption | omega
  refine ⟨U.submatrix id f, w ∘ f, ε, ?_, ?_, Tuple.monotone_sort (w ∘ e.symm), e1, fun i j h => ?_, fun i j h => ?_,
    fun i j h => ?_⟩
  · have := k 1; rw [Matrix.mul_one, Matrix.mul_one, u1, submatrix_one_equiv] at this; exact this
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, mul_eq_one_comm.1 u1]; rfl
  · rw [k, submatrix_apply, u3] at h
    have : f i = σ (f j) := by_contra fun z => h (if_neg z)
    simp only [Function.comp, this, w, hσ (f j)]
    by_cases a : σ (f j) = f j
    · rw [if_pos a, if_pos a.symm, neg_zero]
    · have : (e (f j) : ℕ) ≠ e (σ (f j)) := fun h => a (ei _ _ h).symm
      rw [if_neg a, if_neg (Ne.symm a)]; split_ifs <;> omega
  · refine or_iff_not_imp_right.2 fun z => f.injective ?_
    simp only [Function.comp, w] at h z
    split_ifs at h z <;> first | exact absurd rfl z | omega | exact ei _ _ (by omega) | exact hσ.injective (ei _ _ (by omega))
  · rw [k, submatrix_apply, u3]
    have a := w0 _ h
    by_cases z : i = j
    · subst z; simp [a]
    · rw [if_neg z, if_neg fun y => z (f.injective (hσ.injective (a.trans y)))]
def nU (hS : IsHermitianInvolution S) : Matrix ι (Fin (Fintype.card ι)) ℂ := (nf hS).choose
theorem nU1 (hS : IsHermitianInvolution S) : (nU hS)ᴴ * nU hS = 1 := (nf hS).choose_spec.choose_spec.choose_spec.1
theorem nU2 (hS : IsHermitianInvolution S) : nU hS * (nU hS)ᴴ = 1 := (nf hS).choose_spec.choose_spec.choose_spec.2.1
theorem nU3 (hS : IsHermitianInvolution S) : ∃ w ε, HermitianInvolutionNormalForm ((nU hS)ᴴ * S * nU hS) w ε := ⟨_, _, (nf hS).choose_spec.choose_spec.choose_spec.2.2⟩
theorem conjTranspose_nU_mul_nU_mul (hS : IsHermitianInvolution S) {κ : Type} (A : Matrix (Fin (Fintype.card ι)) κ ℂ) : (nU hS)ᴴ * (nU hS * A) = A := by
  rw [← Matrix.mul_assoc, nU1, Matrix.one_mul]
theorem nU_mul_conjTranspose_nU_mul (hS : IsHermitianInvolution S) {κ : Type} (A : Matrix ι κ ℂ) : nU hS * ((nU hS)ᴴ * A) = A := by
  rw [← Matrix.mul_assoc, nU2, Matrix.one_mul]
def cU (hS : IsHermitianInvolution S) : UC S →* Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ where
  toFun g := (nU hS)ᴴ * mat g * nU hS
  map_one' := by simp [nU1]
  map_mul' g h := by simp only [mat_mul, Matrix.mul_assoc, nU_mul_conjTranspose_nU_mul]
theorem cU_eq_conjTranspose_mul_mul (hS : IsHermitianInvolution S) (g) : cU hS g = (nU hS)ᴴ * mat g * nU hS := rfl
end UnitaryWhittaker.Adm
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.HarishChandraAdmissibility Adm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
def unitaryGroupIwasawaData (hS : IsHermitianInvolution S) : IwasawaMatrixGroup (UC S) (RealUnitaryMaximalCompact S) where
  ι := Fin (Fintype.card ι) × RealBasisIndex ℂ
  r := rM.comp (cU hS)
  emb := (LinearMap.isClosedEmbedding_of_injective (f := (rl : (Fin _ → Fin _ → ℂ) →ₗ[ℝ] _))
    (LinearMap.ker_eq_bot.2 realification_injective)).isEmbedding.comp ((LeftInverse.isEmbedding (f := fun A => nU hS * A * (nU hS)ᴴ)
      (g := fun A : Matrix ι ι ℂ => (nU hS)ᴴ * A * nU hS)
      (fun A => by simp only [Matrix.mul_assoc, nU_mul_conjTranspose_nU_mul, nU2, Matrix.mul_one])
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)).comp (mat_emb hS).isEmbedding)
  wt := fun p => (p.1 : ℕ)
  tr := fun g => ⟨mkU hS (mat g)ᴴ (by
      have := congrArg (S * ·) (mat_inv_mul g)
      simpa only [mat_inv hS, ← Matrix.mul_assoc, hS.2, Matrix.one_mul, Matrix.mul_one, conjTranspose_conjTranspose] using this),
    Eq.trans (congrArg rM (by simp [cU_eq_conjTranspose_mul_mul, Matrix.mul_assoc])) (rM_conjTranspose_eq_transpose _)⟩
  cpt := isCompact_realUnitaryMaximalCompact hS
  orth := fun k hk => by
    show rM (cU hS k) * (rM (cU hS k))ᵀ = 1
    rw [← rM_conjTranspose_eq_transpose, ← map_mul, ← map_one rM]
    congr 1
    simp only [cU_eq_conjTranspose_mul_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, nU_mul_conjTranspose_nU_mul]
    rw [← Matrix.mul_assoc (mat k), mem_realUnitaryMaximalCompact.1 hk, Matrix.one_mul, nU1]
  iwa := fun g => by
    obtain ⟨k, b, hk, e, h1, h2⟩ := iwasawa_exists_unitary_mul_blockTriangular (g := cU hS g) ((isUnit_iff_isUnit_det _).1 ((Group.isUnit g).map _)).ne_zero
    obtain ⟨w, ε, h⟩ := nU3 hS
    have a := iwasawa_key_unitary_preserves_form h ⟨by simp [IsHermitian, hS.h, Matrix.mul_assoc], by
      simp only [Matrix.mul_assoc, nU_mul_conjTranspose_nU_mul]; rw [← Matrix.mul_assoc S, hS.2, Matrix.one_mul, nU1]⟩ hk h1 h2 (by
      rw [← e]
      simp only [cU_eq_conjTranspose_mul_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, nU_mul_conjTranspose_nU_mul]
      rw [← Matrix.mul_assoc S, ← Matrix.mul_assoc (mat g), ← Matrix.mul_assoc (mat g), mat_mem])
    let k' := mkU hS (nU hS * k * (nU hS)ᴴ) (by
      have := congrArg (fun A => nU hS * A * (nU hS)ᴴ) a
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, nU_mul_conjTranspose_nU_mul, nU2, Matrix.mul_one] using this)
    have ck : cU hS k' = k := by simp only [cU_eq_conjTranspose_mul_mul, k', mat_mkU, Matrix.mul_assoc, conjTranspose_nU_mul_nU_mul, nU1, Matrix.mul_one]
    have cb : cU hS (k'⁻¹ * g) = b := by rw [map_mul, e, ← ck, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    refine ⟨k', mem_realUnitaryMaximalCompact.2 ?_, k'⁻¹ * g, by simp, fun p q h => ?_⟩
    · simp only [k', mat_mkU, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, conjTranspose_nU_mul_nU_mul]
      rw [← Matrix.mul_assoc k, mul_eq_one_comm.1 hk, Matrix.one_mul, nU2]
    rw [MonoidHom.comp_apply, cb] at h
    replace h : ⟪Bk ℂ p.2, b p.1 q.1 * Bk ℂ q.2⟫_ℝ ≠ 0 := h
    rcases lt_trichotomy p.1 q.1 with x | x | x
    · exact .inr (Int.ofNat_lt.2 x)
    · refine .inl (Prod.ext x (by_contra fun z => h ?_))
      obtain ⟨y, -, hy⟩ := h2 q.1
      rw [x, hy, ← Complex.real_smul, real_inner_smul_right, (Bk ℂ).orthonormal.2 z, mul_zero]
    · exact absurd (by rw [h1 x]; simp) h
theorem unitaryGroupIwasawaData_real_linear (hS : IsHermitianInvolution S) : ∃ L : (ι → ι → ℂ) →L[ℝ] ((unitaryGroupIwasawaData hS).ι → (unitaryGroupIwasawaData hS).ι → ℝ),
    ∀ g, L (fun i j => mat g i j) = fun i j => (unitaryGroupIwasawaData hS).r g i j :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun := fun x => rl ((nU hS)ᴴ * of x * nU hS)
      map_add' := fun x y => (congrArg rl (by rw [← Matrix.add_mul, ← Matrix.mul_add]; rfl)).trans (map_add rl _ _)
      map_smul' := fun c x => (congrArg rl (by rw [← Matrix.smul_mul, ← Matrix.mul_smul]; rfl)).trans (map_smul rl c _) }, fun _ => rfl⟩
theorem unitaryGroup_admissible (hS : IsHermitianInvolution S) : LocalHarmonicAnalysis.Adm (UC S) (RealUnitaryMaximalCompact S) := adm_of (unitaryGroupIwasawaData hS)
theorem unitaryGroup_kFinite_fixed_by_testFunction (hS : IsHermitianInvolution S) : Fix (UC S) (RealUnitaryMaximalCompact S) fun g i j => mat g i j :=
  let ⟨L, h⟩ := unitaryGroupIwasawaData_real_linear hS
  fix_of (unitaryGroupIwasawaData hS) _ L L.contDiff h
end UnitaryWhittaker
