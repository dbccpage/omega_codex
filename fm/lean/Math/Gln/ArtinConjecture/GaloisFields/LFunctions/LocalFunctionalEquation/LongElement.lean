import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.BlockUnipotent
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntegralExchange
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂

variable {x : LocalCorrespondence.LF} {n r m : ℕ}

def sig (h : r ≤ n) (i : Fin n) : Fin n :=
  if hi : n - r ≤ i.val then ⟨i.val - (n - r), by omega⟩ else ⟨i.val + r, by omega⟩

theorem sig_inj (h : r ≤ n) : Function.Injective (sig (n := n) h) := by
  intro i j e
  unfold sig at e
  split_ifs at e <;> simp only [Fin.ext_iff] at e <;> apply Fin.ext <;> omega

theorem blockShiftPermMatrix_eq_one_submatrix (h : r ≤ n) :
    (blockShiftPermMatrix n r : Matrix (Fin n) (Fin n) x.K) = (1 : Matrix (Fin n) (Fin n) x.K).submatrix (sig h) id := by
  ext i c
  simp only [blockShiftPermMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id]
  split_ifs <;> first | rfl | (exfalso; simp only [sig, Fin.ext_iff] at *; split_ifs at * <;> simp only at * <;> omega)

theorem blockShiftPermMatrix_mul_transpose (h : r ≤ n) :
    (blockShiftPermMatrix n r : Matrix (Fin n) (Fin n) x.K) * (blockShiftPermMatrix n r)ᵀ = 1 := by
  ext i j
  rw [blockShiftPermMatrix_eq_one_submatrix h, Matrix.mul_apply, Finset.sum_eq_single (sig h i)]
  · simp [Matrix.one_apply, (sig_inj h).eq_iff, eq_comm]
  · intro c _ hc; simp [Matrix.one_apply, Ne.symm hc]
  · simp

def wU (h : r ≤ n) : x.G n := ⟨blockShiftPermMatrix n r, (blockShiftPermMatrix n r)ᵀ, blockShiftPermMatrix_mul_transpose h, mul_eq_one_comm.1 (blockShiftPermMatrix_mul_transpose h)⟩

def ulH (h : r ≤ n) : x.G r →* x.G n :=
  Units.map { toFun := fun a => upperLeftBlockEmbed n a, map_one' := upperLeftBlockEmbed_one₂, map_mul' := fun a b => (upperLeftBlockEmbed_mul₂ h a b).symm }

def E (h : r ≤ n) (g : x.G r) : x.G n := wU h * ulH h g

theorem E_val (h : r ≤ n) (g : x.G r) : (E h g).val = blockShiftPermMatrix n r * upperLeftBlockEmbed n g.val := rfl

theorem int_mat {g : x.G m} : g ∈ RamanujanSelberg.KO x.v m ↔
    (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ∀ i j, ‖(g⁻¹).val i j‖ ≤ 1 := by
  rw [ArtinGaloisProofs.GodementJacquetCases.integralGL_eq, SymplecticTransfer.mem_integralGLSubgroup]
  exact Iff.rfl

theorem norm_blockShiftPermMatrix_le_one (h : r ≤ n) (i c : Fin n) : ‖(blockShiftPermMatrix n r : Matrix (Fin n) (Fin n) x.K) i c‖ ≤ 1 := by
  rw [blockShiftPermMatrix_eq_one_submatrix h, Matrix.submatrix_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem norm_upperLeftBlockEmbed_le_one (a : Matrix (Fin r) (Fin r) x.K) (ha : ∀ i j, ‖a i j‖ ≤ 1) (i c : Fin n) :
    ‖upperLeftBlockEmbed n a i c‖ ≤ 1 := by
  simp only [upperLeftBlockEmbed, Matrix.of_apply]
  split_ifs
  · exact ha _ _
  all_goals simp

theorem embed_mem_maximalCompact (h : r ≤ n) {g : x.G r} (hg : g ∈ RamanujanSelberg.KO x.v r) : E h g ∈ RamanujanSelberg.KO x.v n := by
  refine Subgroup.mul_mem _ (int_mat.2 ⟨norm_blockShiftPermMatrix_le_one h, fun i j => norm_blockShiftPermMatrix_le_one h j i⟩) ?_
  rw [int_mat]
  refine ⟨fun i j => norm_upperLeftBlockEmbed_le_one _ (int_mat.1 hg).1 i j, fun i j => ?_⟩
  rw [← map_inv]
  exact norm_upperLeftBlockEmbed_le_one _ (int_mat.1 hg).2 i j

def tD (D : LocalCorrespondence.Ms x) (a : Fin m → ℤ) : x.G m :=
  ⟨diagonal fun i => (D.ϖ ^ a i).val, diagonal fun i => ((D.ϖ ^ a i)⁻¹).val,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg diagonal (funext fun i => Units.mul_inv (D.ϖ ^ a i)),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg diagonal (funext fun i => Units.inv_mul (D.ϖ ^ a i))⟩

def mu (h : r ≤ n) (a : Fin r → ℤ) (i : Fin n) : ℤ :=
  if hi : n - r ≤ i.val then a ⟨i.val - (n - r), by omega⟩ else 0

theorem embed_torus_mul (D : LocalCorrespondence.Ms x) (h : r ≤ n) (a : Fin r → ℤ) (g : x.G r) :
    E h (tD D a * g) = tD D (mu h a) * E h g := by
  have e : wU h * ulH h (tD D a) = tD D (mu h a) * wU (x := x) h := by
    apply Units.ext
    show blockShiftPermMatrix n r * upperLeftBlockEmbed n (diagonal fun i => (D.ϖ ^ a i).val) =
      diagonal (fun i => (D.ϖ ^ mu h a i).val) * blockShiftPermMatrix n r
    have hd : upperLeftBlockEmbed n (diagonal fun i => (D.ϖ ^ a i).val) =
        diagonal (fun j : Fin n => if hj : j.val < r then (D.ϖ ^ a ⟨j.val, hj⟩).val else (1 : x.K)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [upperLeftBlockEmbed]
      · simp only [upperLeftBlockEmbed, Matrix.of_apply, diagonal_apply_ne _ hij, if_neg hij]
        split_ifs with hh
        · rw [diagonal_apply_ne (fun i => (D.ϖ ^ a i).val) (fun e => hij (Fin.ext (Fin.mk.inj_iff.1 e)))]
        · rfl
    rw [hd]
    ext i c
    rw [mul_diagonal, diagonal_mul, blockShiftPermMatrix_eq_one_submatrix h, Matrix.submatrix_apply, Matrix.one_apply, id]
    split_ifs with hc hl hl
    · subst hc
      rw [one_mul, mul_one]
      unfold mu sig at *
      by_cases hi : n - r ≤ i.val
      · simp only [dif_pos hi] at hl ⊢
      · simp only [dif_neg hi] at hl; omega
    · subst hc
      rw [one_mul, mul_one]
      unfold mu sig at *
      by_cases hi : n - r ≤ i.val
      · simp only [dif_pos hi] at hl; omega
      · rw [dif_neg hi]; simp
    all_goals simp
  simp only [E, map_mul]
  rw [← mul_assoc, e, mul_assoc]

theorem mu_sum (h : r ≤ n) (a : Fin r → ℤ) : ∑ i, (mu h a i).natAbs = ∑ i, (a i).natAbs := by
  symm
  refine Fintype.sum_of_injective (fun j : Fin r => (⟨n - r + j.val, by omega⟩ : Fin n)) ?_ _ _ ?_ ?_
  · intro i j e; apply Fin.ext; simp only [Fin.ext_iff] at e; omega
  · intro i hi
    unfold mu
    by_cases hh : n - r ≤ i.val
    · exact absurd ⟨⟨i.val - (n - r), by omega⟩, Fin.ext (by show n - r + (i.val - (n - r)) = i.val; omega)⟩ hi
    · rw [dif_neg hh]; rfl
  · intro j
    unfold mu
    rw [dif_pos (show n - r ≤ (n - r + j.val) by omega)]
    congr
    simp

theorem mu_bound (h : r < n) (a : Fin r → ℤ) (c : ℕ)
    (hs : ∀ i j : Fin n, j.val = i.val + 1 → mu h.le a j - c ≤ mu h.le a i) (i : Fin r) :
    a i ≤ ((c * r : ℕ) : ℤ) := by
  have key : ∀ t, ∀ ht : t < r, a ⟨t, ht⟩ ≤ ((c * (t + 1) : ℕ) : ℤ) := by
    intro t
    induction t with
    | zero =>
      intro ht
      have := hs ⟨n - r - 1, by omega⟩ ⟨n - r, by omega⟩ (by show n - r = n - r - 1 + 1; omega)
      unfold mu at this
      rw [dif_pos (le_refl _), dif_neg (show ¬ n - r ≤ n - r - 1 by omega)] at this
      simp only [Nat.sub_self] at this
      simp only [zero_add, mul_one]
      linarith
    | succ t ih =>
      intro ht
      have := hs ⟨n - r + t, by omega⟩ ⟨n - r + (t + 1), by omega⟩ (by show n - r + (t + 1) = n - r + t + 1; omega)
      unfold mu at this
      rw [dif_pos (by simp only; omega), dif_pos (by simp only; omega)] at this
      simp only [Nat.add_sub_cancel_left] at this
      have := ih (by omega)
      push_cast at *
      linarith
  refine (key i.val i.isLt).trans ?_
  exact_mod_cast Nat.mul_le_mul_left c i.isLt

theorem norm_det_torus_mul_compact (D : LocalCorrespondence.Ms x) (a : Fin m → ℤ) {k : x.G m} (hk : k ∈ RamanujanSelberg.KO x.v m) :
    ‖(tD D a * k).val.det‖ = (x.q : ℝ) ^ (-(∑ i, a i)) := by
  have hk' : ‖k.val.det‖ = 1 := by
    rw [ArtinGaloisProofs.GodementJacquetCases.integralGL_eq, SymplecticTransfer.mem_integralGL_iff_norm_det] at hk; exact hk.2
  have hq : SymplecticTransfer.qv x.v = (x.q : ℝ) := rfl
  have hq0 : (x.q : ℝ) ≠ 0 := hq ▸ (zero_lt_one.trans (SymplecticTransfer.one_lt_residueCard₇ x.v)).ne'
  show ‖(diagonal (fun i => (D.ϖ ^ a i).val) * k.val).det‖ = _
  rw [det_mul, norm_mul, hk', mul_one, det_diagonal, norm_prod]
  simp only [Units.val_zpow_eq_zpow_val, norm_zpow, ArtinGaloisProofs.GodementJacquetCases.norm_pi, hq, _root_.inv_zpow']
  rw [← Finset.sum_neg_distrib]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, zpow_add₀ hq0]

end ArtinGaloisProofs.IntegralExchange
