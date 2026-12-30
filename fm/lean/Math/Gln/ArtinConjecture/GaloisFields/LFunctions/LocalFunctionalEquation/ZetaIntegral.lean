import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.LastRowIntegral
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalRankinSelbergIntegrals
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂

variable {x : LocalCorrespondence.LF}

def vecMulHomeomorph {ι : Type} [Fintype ι] [DecidableEq ι] (A : GL ι x.K) : (ι → x.K) ≃ₜ (ι → x.K) where
  toFun v := v ᵥ* A.val
  invFun v := v ᵥ* (A⁻¹).val
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := continuous_id.matrix_vecMul continuous_const
  continuous_invFun := continuous_id.matrix_vecMul continuous_const

theorem map_vecMul_idx {ι : Type} [Fintype ι] [DecidableEq ι] (D : LocalCorrespondence.Ms x) (A : GL ι x.K) :
    (mu D ι).map (fun v => v ᵥ* A.val) = ENNReal.ofReal ‖A.val.det‖⁻¹ • mu D ι := by
  have : D.dx.IsAddHaarMeasure := D.haar
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : ι => x.K) e.symm
  have hΦ : MeasurePreserving Φ (mu D (Fin (Fintype.card ι))) (mu D ι) :=
    measurePreserving_piCongrLeft (fun _ : ι => D.dx) e.symm
  have hd : (Matrix.reindex e e A.val).det ≠ 0 := by
    rw [Matrix.det_reindex_self]; exact Matrix.GeneralLinearGroup.det_ne_zero A
  let B : GL (Fin (Fintype.card ι)) x.K := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd
  have hB : ‖B.val.det‖ = ‖A.val.det‖ := by
    simp [B, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hΦv : ∀ v i, Φ v i = v (e i) := fun v i => by
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => x.K) (e := e.symm) v (e i)
    simpa using this
  have comm : ∀ v, Φ (v ᵥ* B.val) = Φ v ᵥ* A.val := fun v => by
    funext i
    rw [hΦv]
    simp only [vecMul, dotProduct, B, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.reindex_apply, hΦv]
    exact Fintype.sum_equiv e.symm _ _ (fun k => by simp)
  have mA : Measurable fun v : ι → x.K => v ᵥ* A.val := (vecMulHomeomorph A).continuous.measurable
  have mB : Measurable fun v : Fin (Fintype.card ι) → x.K => v ᵥ* B.val := (vecMulHomeomorph B).continuous.measurable
  rw [← hΦ.map_eq, Measure.map_map mA Φ.measurable]
  have : (fun v => v ᵥ* A.val) ∘ Φ = Φ ∘ fun v => v ᵥ* B.val := funext fun v => (comm v).symm
  rw [this, ← Measure.map_map Φ.measurable mB, SymplecticTransfer.vec_map_vecMul, Measure.map_smul, hB]
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)

def rowBlockDiagonal (l : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) x.K) : Matrix (Fin l × Fin r) (Fin l × Fin r) x.K :=
  Matrix.of fun p q => if p.1 = q.1 then a p.2 q.2 else 0

theorem det_rowBlockDiagonal (l : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) x.K) : (rowBlockDiagonal l a).det = a.det ^ l := by
  have : rowBlockDiagonal l a = (blockDiagonal fun _ : Fin l => a).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext p q; simp [rowBlockDiagonal, blockDiagonal_apply]
  rw [this, det_submatrix_equiv_self, det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

def rowBlockDiagonalGL (l : ℕ) {r : ℕ} (a : x.G r) : GL (Fin l × Fin r) x.K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (rowBlockDiagonal l a.val)
    (by rw [det_rowBlockDiagonal]; exact pow_ne_zero _ (Matrix.GeneralLinearGroup.det_ne_zero a))

theorem vecMul_rowBlockDiagonal (l : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) x.K) (X : Fin l × Fin r → x.K) :
    X ᵥ* rowBlockDiagonal l a = fun p => ((fun c => X (p.1, c)) ᵥ* a) p.2 := by
  funext p
  simp only [vecMul, dotProduct, rowBlockDiagonal, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem row_integral (D : LocalCorrespondence.Ms x) {l r : ℕ} (a : x.G r) (G : (Fin l × Fin r → x.K) → ℂ) :
    ∫ X, G (fun p => ((fun c => X (p.1, c)) ᵥ* a.val) p.2) ∂mu D (Fin l × Fin r) =
      ((‖a.val.det‖ ^ l)⁻¹ : ℝ) * ∫ X, G X ∂mu D (Fin l × Fin r) := by
  have := SymplecticTransfer.integral_of_map (vecMulHomeomorph (rowBlockDiagonalGL l a)) (by positivity) (map_vecMul_idx D (rowBlockDiagonalGL l a)) G
  have e : ∀ X, vecMulHomeomorph (rowBlockDiagonalGL l a) X = fun p => ((fun c => X (p.1, c)) ᵥ* a.val) p.2 := fun X =>
    vecMul_rowBlockDiagonal l a.val X
  simp only [e] at this
  rw [this]
  simp [rowBlockDiagonalGL, Matrix.GeneralLinearGroup.mkOfDetNeZero, det_rowBlockDiagonal]

theorem blk_eq {n r l : ℕ} (h : x.G r) (u : Fin l × Fin r → x.K) :
    LocalCorrespondence.blk n h u = upperLeftBlockEmbed n h.val + LowerBlockMatrix₃ n u := by
  ext i c
  simp only [LocalCorrespondence.blk, upperLeftBlockEmbed, LowerBlockMatrix₃, Matrix.add_apply, Matrix.of_apply]
  by_cases hc : c.val < r
  · by_cases hi : i.val < r
    · simp [hc, hi, Nat.not_le.2 hi]
    · by_cases hl : i.val - r < l
      · have hic : i ≠ c := fun e => hi (e ▸ hc)
        simp [hc, hi, hl, hic, show r ≤ i.val by omega, show i.val < r + l by omega]
      · have hic : i ≠ c := fun e => hi (e ▸ hc)
        simp [hc, hi, hl, hic, show ¬ i.val < r + l by omega]
  · simp [hc]

theorem pow_fix {n r : ℕ} (hr : r < n) (t : ℝ) (ht : 0 < t) (s : ℂ) :
    (((t ^ (n - r - 1))⁻¹ : ℝ) : ℂ) * ((t : ℂ) ^ (s + ((n : ℂ) - r - 1) / 2)) =
      (t : ℂ) ^ (1 / 2 + s - ((n : ℂ) - r) / 2) := by
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hl : (((n - r - 1 : ℕ) : ℂ)) = (n : ℂ) - r - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  conv_rhs => rw [show 1 / 2 + s - ((n : ℂ) - r) / 2 = (s + ((n : ℂ) - r - 1) / 2) + (-(((n - r - 1 : ℕ) : ℂ))) by
    rw [hl]; ring, Complex.cpow_add _ _ t0, Complex.cpow_neg, Complex.cpow_natCast]
  push_cast
  ring

theorem integral_eq_rankinSelbergZetaIntegral (D : LocalCorrespondence.Ms x) {n r : ℕ} (hr : r < n) (V : x.G n → ℂ) (W' : x.G r → ℂ) (s : ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun a : x.G r => WhittakerUnipotentIntegral D n r (n - 1) (fun g => LocalCorrespondence.ev V (g.val * upperLeftBlockEmbed n a.val)) * W' a *
        absDetCpow a (s + ((n : ℂ) - r - 1) / 2)) = LocalCorrespondence.RankinSelbergIntegralLowerRank D (n - r - 1) V W' (1 / 2 + s) := by
  unfold LocalCorrespondence.RankinSelbergIntegralLowerRank
  congr 1
  funext a
  rw [whittakerUnipotentIntegral_eq_integral_lowerBlock (l := n - r - 1) D _ (by omega)]
  have e1 : ∀ X : Fin (n - r - 1) × Fin r → x.K, (fun g : x.G n => LocalCorrespondence.ev V (g.val * upperLeftBlockEmbed n a.val)) (LowerBlockUnipotent₅ n X) =
      LocalCorrespondence.ev V (upperLeftBlockEmbed n a.val + LowerBlockMatrix₃ n (fun p => ((fun c => X (p.1, c)) ᵥ* a.val) p.2)) := fun X => by
    show LocalCorrespondence.ev V ((LowerBlockUnipotent₅ n X).val * upperLeftBlockEmbed n a.val) = _
    rw [Lu_val_eq_one_add_Mm, add_mul, one_mul, Mm_mul_ulG_eq_vecMul (by omega)]
  simp only [e1]
  rw [row_integral D a (fun u => LocalCorrespondence.ev V (upperLeftBlockEmbed n a.val + LowerBlockMatrix₃ n u))]
  have e2 : ∀ u : Fin (n - r - 1) × Fin r → x.K, LocalCorrespondence.ev V (LocalCorrespondence.blk n a u) = LocalCorrespondence.ev V (upperLeftBlockEmbed n a.val + LowerBlockMatrix₃ n u) :=
    fun u => by rw [blk_eq]
  simp only [e2]
  have ht : 0 < ‖a.val.det‖ := norm_pos_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero a)
  unfold absDetCpow
  rw [← pow_fix hr _ ht s]
  ring

end ArtinGaloisProofs.LocalRankinSelbergIntegrals
