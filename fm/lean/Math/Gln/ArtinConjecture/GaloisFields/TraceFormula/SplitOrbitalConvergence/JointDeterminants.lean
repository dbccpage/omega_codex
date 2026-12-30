import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.JointIntegrability
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitalJointIntegrability
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

theorem upperLeftBlockEmbed_mul₄ {x : LocalCorrespondence.LF} {n r : ℕ} (h : r ≤ n) (a b : Matrix (Fin r) (Fin r) x.K) :
    upperLeftBlockEmbed n (a * b) = upperLeftBlockEmbed n a * upperLeftBlockEmbed n b := by
  ext i c
  rw [Matrix.mul_apply]
  by_cases hi : i.val < r
  · rw [← Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun l hl => ?_) (fun l => rfl)]
    · by_cases hc : c.val < r
      · simp [upperLeftBlockEmbed, hi, hc, Matrix.mul_apply]
      · have hne : ∀ l : Fin r, (Fin.castLE h l) ≠ c := fun l e => hc (e ▸ l.isLt)
        have hic : i ≠ c := fun e => hc (e ▸ hi)
        simp [upperLeftBlockEmbed, hi, hc, hne, hic]
    · have hl' : ¬ l.val < r := fun cc => hl ⟨⟨l, cc⟩, rfl⟩
      have hne : i ≠ l := fun e => hl' (e ▸ hi)
      simp [upperLeftBlockEmbed, hl', hne]
  · rw [Finset.sum_eq_single i]
    · simp [upperLeftBlockEmbed, hi]
    · intro l _ hl; simp [upperLeftBlockEmbed, hi, Ne.symm hl]
    · simp

theorem upperLeftBlockEmbed_one₃ {x : LocalCorrespondence.LF} {n r : ℕ} : upperLeftBlockEmbed n (1 : Matrix (Fin r) (Fin r) x.K) = 1 := by
  ext i c
  by_cases h : i.val < r ∧ c.val < r
  · simp [upperLeftBlockEmbed, Matrix.one_apply, Fin.ext_iff]
  · simp only [upperLeftBlockEmbed, Matrix.of_apply, dif_neg h, Matrix.one_apply]

theorem det_upperLeftBlockEmbed_ne_zero {x : LocalCorrespondence.LF} {n r : ℕ} (h : r ≤ n) (a : Matrix (Fin r) (Fin r) x.K) (ha : IsUnit a.det) :
    (upperLeftBlockEmbed n a).det ≠ 0 := by
  intro e
  have e1 := congrArg Matrix.det (upperLeftBlockEmbed_mul₄ h a a⁻¹)
  rw [Matrix.mul_nonsing_inv a ha, upperLeftBlockEmbed_one₃, det_one, det_mul, e, zero_mul] at e1
  exact one_ne_zero e1

theorem det_eq_one_of_blockTriangular_of_diag_eq_one {K m : Type} [CommRing K] [Fintype m] [DecidableEq m] {M : Matrix m m K} (b : m → ℕ)
    (hb : Function.Injective b) (hM : M.BlockTriangular b) (hd : ∀ i, M i i = 1) : M.det = 1 := by
  rw [hM.det]
  apply Finset.prod_eq_one
  intro a _
  have : M.toSquareBlock b a = 1 := by
    ext ⟨i, hi⟩ ⟨c, hc⟩
    by_cases e : i = c
    · subst e; simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, hd]
    · have hne : b i ≠ b c := fun h => e (hb h)
      exact absurd (hi.trans hc.symm) hne
  rw [this, det_one]

theorem det_splitBlockSectionMatrix_eq_one (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) :
    (Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0)).det = 1 := by
  refine det_eq_one_of_blockTriangular_of_diag_eq_one (fun i : Fin n => if i.val < r then n + i.val else i.val) (fun i c h => ?_) (fun i c h => ?_) (fun i => ?_)
  · apply Fin.ext; simp only at h; split_ifs at h <;> omega
  · simp only at h
    have hic : i ≠ c := fun e => by subst e; exact lt_irrefl _ h
    simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, hic, if_false]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | (exfalso; split_ifs at h <;> omega)
  · simp [QS.splitBlockSectionMatrix]

theorem det_upperRightUnipotent_eq_one (n r j : ℕ) (hj : r ≤ j) (z : Fin r × Fin (n - j - 1) → Q.x.K) : (Q.nZS n r j z).det = 1 := by
  refine det_eq_one_of_blockTriangular_of_diag_eq_one (fun i : Fin n => i.val) (fun i c h => Fin.ext h) (fun i c h => ?_) (fun i => ?_)
  · simp only at h
    have hic : i ≠ c := fun e => by subst e; exact lt_irrefl _ h
    simp only [QS.nZS, Matrix.of_apply, hic, if_false]
    split_ifs with h1 <;> first | rfl | omega
  · simp [QS.nZS]

theorem factoredUnipotentSection_det (n r j : ℕ) (hj : r ≤ j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : (Q.factoredUnipotentSection n r j X yd yk z).det = 1 := by
  rw [QS.factoredUnipotentSection, det_mul, det_splitBlockSectionMatrix_eq_one, det_upperRightUnipotent_eq_one Q n r j hj, one_mul]

theorem det_lowerLeftUnipotent_eq_one (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : (Q.sX n r X).det = 1 := by
  refine det_eq_one_of_blockTriangular_of_diag_eq_one (fun i : Fin n => n - i.val) (fun i c h => Fin.ext (by simp only at h; omega)) (fun i c h => ?_) (fun i => ?_)
  · simp only at h
    have hic : i ≠ c := fun e => by subst e; exact lt_irrefl _ h
    simp only [QS.sX, Matrix.of_apply, hic, if_false]
    split_ifs with h1 <;> first | rfl | omega
  · simp [QS.sX]

theorem det_upperLeftBlockEmbed_upperLeftEmbedSplit (l r n : ℕ) (U : QL.Tri l → Q.x.K) : (upperLeftBlockEmbed n (Q.upperLeftEmbedSplit l r (Q.uT U))).det = 1 := by
  refine det_eq_one_of_blockTriangular_of_diag_eq_one (fun i : Fin n => i.val) (fun i c h => Fin.ext h) (fun i c h => ?_) (fun i => ?_)
  · simp only at h
    have hic : i ≠ c := fun e => by subst e; exact lt_irrefl _ h
    simp only [upperLeftBlockEmbed, QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
    split_ifs <;> first | rfl | (exfalso; simp only [Fin.lt_def, Fin.ext_iff, Fin.val_mk] at *; omega)
  · simp [upperLeftBlockEmbed, QS.upperLeftEmbedSplit, QS.uT]

end ArtinGaloisProofs.SplitOrbitalJointIntegrability
