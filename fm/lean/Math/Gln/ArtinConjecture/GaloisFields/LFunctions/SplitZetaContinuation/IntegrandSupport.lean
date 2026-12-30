import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitZetaContinuation.EntryBounds
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EntryBoundsBallVolumes
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def bl {n r : ℕ} (h : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))

theorem val_bl_inl {n r : ℕ} (h : r ≤ n) (i : Fin r) : (bl h (Sum.inl i)).val = i.val := by simp [bl]
theorem val_bl_inr {n r : ℕ} (h : r ≤ n) (i : Fin (n - r)) : (bl h (Sum.inr i)).val = r + i.val := by simp [bl]

section blocks
variable {x : LocalCorrespondence.LF} {n r : ℕ}

def BB (h : r ≤ n) (A : Matrix (Fin r) (Fin r) x.K) (X : Matrix (Fin (n - r)) (Fin r) x.K)
    (V : Matrix (Fin (n - r)) (Fin (n - r)) x.K) : Matrix (Fin n) (Fin n) x.K :=
  (fromBlocks A 0 X V).submatrix (bl h).symm (bl h).symm

theorem BB_mul_BB (h : r ≤ n) (A A' : Matrix (Fin r) (Fin r) x.K) (X X' : Matrix (Fin (n - r)) (Fin r) x.K)
    (V V' : Matrix (Fin (n - r)) (Fin (n - r)) x.K) :
    BB h A X V * BB h A' X' V' = BB h (A * A') (X * A' + V * X') (V * V') := by
  unfold BB
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem BB_identity_blocks (h : r ≤ n) : BB (x := x) h 1 0 1 = 1 := by
  unfold BB; rw [fromBlocks_one, submatrix_one_equiv]

theorem lowerBlockMatrix_apply₂ (h : r ≤ n) (A : Matrix (Fin r) (Fin r) x.K) (X : Matrix (Fin (n - r)) (Fin r) x.K)
    (V : Matrix (Fin (n - r)) (Fin (n - r)) x.K) (i j : Fin r ⊕ Fin (n - r)) :
    BB h A X V (bl h i) (bl h j) = fromBlocks A 0 X V i j := by simp [BB]

theorem EB_blocks_of_EB_BB (h : r ≤ n) {A : Matrix (Fin r) (Fin r) x.K} {X : Matrix (Fin (n - r)) (Fin r) x.K}
    {V : Matrix (Fin (n - r)) (Fin (n - r)) x.K} {R : ℝ} (hh : EB (BB h A X V) R) : EB A R ∧ EB X R ∧ EB V R := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simpa [lowerBlockMatrix_apply₂] using hh (bl h (Sum.inl i)) (bl h (Sum.inl j))
  · simpa [lowerBlockMatrix_apply₂] using hh (bl h (Sum.inr i)) (bl h (Sum.inl j))
  · simpa [lowerBlockMatrix_apply₂] using hh (bl h (Sum.inr i)) (bl h (Sum.inr j))

theorem upperLeftBlockEmbed_eq_lowerBlockMatrix (h : r ≤ n) (a : Matrix (Fin r) (Fin r) x.K) : upperLeftBlockEmbed n a = BB h a 0 1 := by
  ext i j
  obtain ⟨i, rfl⟩ := (bl h).surjective i
  obtain ⟨j, rfl⟩ := (bl h).surjective j
  rw [lowerBlockMatrix_apply₂]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [upperLeftBlockEmbed, Matrix.of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      val_bl_inl, val_bl_inr, Matrix.one_apply, Matrix.zero_apply, Fin.ext_iff] <;> split_ifs <;>
    first | rfl | (exfalso; omega)

theorem upperLeftBlockEmbed_mul_eq_of_le (h : r ≤ n) (p a : Matrix (Fin r) (Fin r) x.K) : upperLeftBlockEmbed n a * upperLeftBlockEmbed n p = upperLeftBlockEmbed n (a * p) := by
  rw [upperLeftBlockEmbed_eq_lowerBlockMatrix h, upperLeftBlockEmbed_eq_lowerBlockMatrix h, upperLeftBlockEmbed_eq_lowerBlockMatrix h, BB_mul_BB]; simp

end blocks

section supp
variable {G : Glob F k} (Q : QS G) {n r : ℕ}

def OrbitPointLowerLeftBlock (X : Fin (n - r) → Fin r → Q.y.K) : Matrix (Fin (n - r)) (Fin r) Q.x.K :=
  Matrix.of fun i j => 2 * Q.dv * Q.e.f (X i j)

def LowerRightUnitriangularBlock (b : QL.Tri (n - r) → Q.x.K) : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K := Q.uT b

theorem orbitPoint_eq_lowerBlockMatrix (h : r ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) : Q.sX n r X = BB h 1 (OrbitPointLowerLeftBlock Q X) 1 := by
  ext i j
  obtain ⟨i, rfl⟩ := (bl h).surjective i
  obtain ⟨j, rfl⟩ := (bl h).surjective j
  rw [lowerBlockMatrix_apply₂]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [QS.sX, OrbitPointLowerLeftBlock, Matrix.of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      val_bl_inl, val_bl_inr, Matrix.one_apply, Matrix.zero_apply, Fin.ext_iff] <;> split_ifs <;>
    first | rfl | (exfalso; omega) | (simp; done)

theorem lowerRightUnitriangular_eq_lowerBlockMatrix (h : r ≤ n) (b : QL.Tri (n - r) → Q.x.K) : Q.lrU n r b = BB h 1 0 (LowerRightUnitriangularBlock Q b) := by
  ext i j
  obtain ⟨i, rfl⟩ := (bl h).surjective i
  obtain ⟨j, rfl⟩ := (bl h).surjective j
  rw [lowerBlockMatrix_apply₂]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [QS.lrU, LowerRightUnitriangularBlock, QS.uT, Matrix.of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, val_bl_inl, val_bl_inr, Matrix.one_apply, Matrix.zero_apply, Fin.ext_iff] <;> split_ifs <;>
    first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.lt_def] at *; omega) | (simp; done)

theorem unitriangular_blockTriangular₂ {m : ℕ} (b : QL.Tri m → Q.x.K) : (Q.uT b).BlockTriangular id := fun i j hij => by
  have h1 : i ≠ j := hij.ne'
  simp [QS.uT, h1]
  exact fun h => absurd h (not_lt.2 hij.le)

theorem unitriangular_det_eq_one {m : ℕ} (b : QL.Tri m → Q.x.K) : (Q.uT b).det = 1 := by
  rw [det_of_upperTriangular (unitriangular_blockTriangular₂ Q b)]
  simp [QS.uT]

theorem two_mul_splitDelta_ne_zero : (2 : Q.x.K) * Q.dv ≠ 0 := by
  have := G.δne
  have h2 : (2 : Q.x.K) = algebraMap k Q.x.K 2 := (map_ofNat _ 2).symm
  rw [QS.dv, h2, ← map_mul]
  exact (map_ne_zero _).2 (mul_ne_zero two_ne_zero this)

theorem supp {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (hrn : r < n) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (a₁ a₂ : Q.x.G r) (b : QL.Tri (n - r) → Q.x.K) (X : Fin (n - r) → Fin r → Q.y.K),
      Φ ((Q.lrU n r b * upperLeftBlockEmbed n a₁.val)⁻¹ * Q.sX n r X * upperLeftBlockEmbed n a₂.val) ≠ 0 →
      EB (a₁⁻¹ * a₂).val R ∧ EB (a₂⁻¹ * a₁).val R ∧ EB (LowerRightUnitriangularBlock Q b) R ∧ EB (OrbitPointLowerLeftBlock Q X * a₁.val) R ∧
      ‖Φ ((Q.lrU n r b * upperLeftBlockEmbed n a₁.val)⁻¹ * Q.sX n r X * upperLeftBlockEmbed n a₂.val)‖ ≤ R := by
  obtain ⟨⟨V, hV, hinv⟩, ⟨C, hC, hCd, hsupp⟩, -⟩ := hΦ
  obtain ⟨R₀, hR₀, hb₀⟩ := EB.of_cpt hC
  have hC' : IsCompact ((fun s : Matrix (Fin n) (Fin n) Q.x.K => s⁻¹) '' C) := by
    refine hC.image_of_continuousOn fun s hs => ContinuousAt.continuousWithinAt ?_
    refine continuousAt_matrix_inv _ ?_
    have := (hCd s hs).ne_zero
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ this
  obtain ⟨R₁, hR₁, hb₁⟩ := EB.of_cpt hC'
  obtain ⟨B, hB, hbB⟩ := exists_bound_on_entryBoundedSet hV Φ hinv (R₀ * R₁)
  refine ⟨max (R₀ * R₁) B, le_max_of_le_left (one_le_mul_of_one_le_of_one_le hR₀ hR₁), fun a₁ a₂ b X hne => ?_⟩
  have h := hrn.le
  obtain ⟨-, z, hz⟩ := hsupp _ hne
  set M := (Q.lrU n r b * upperLeftBlockEmbed n a₁.val)⁻¹ * Q.sX n r X * upperLeftBlockEmbed n a₂.val with hM
  set Vv := LowerRightUnitriangularBlock Q b with hVv
  have hdet : IsUnit Vv.det := by rw [hVv, LowerRightUnitriangularBlock, unitriangular_det_eq_one]; exact isUnit_one
  have hMe : M = BB h (a₁⁻¹ * a₂).val (Vv⁻¹ * (OrbitPointLowerLeftBlock Q X * a₂.val)) Vv⁻¹ := by
    have hi : (Q.lrU n r b * upperLeftBlockEmbed n a₁.val)⁻¹ = BB h (a₁⁻¹).val 0 Vv⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [lowerRightUnitriangular_eq_lowerBlockMatrix Q h, upperLeftBlockEmbed_eq_lowerBlockMatrix h, BB_mul_BB, BB_mul_BB]
      simp [LowerRightUnitriangularBlock, Matrix.mul_nonsing_inv (Q.uT b) (by rw [unitriangular_det_eq_one]; exact isUnit_one), BB_identity_blocks, hVv]
    rw [hM, hi, orbitPoint_eq_lowerBlockMatrix Q h, upperLeftBlockEmbed_eq_lowerBlockMatrix h, BB_mul_BB, BB_mul_BB]
    simp [Matrix.mul_assoc]
  let N := BB h (a₂⁻¹ * a₁).val (-(OrbitPointLowerLeftBlock Q X * a₁.val)) Vv
  have hMN : M * N = 1 := by
    rw [hMe, BB_mul_BB, ← Units.val_mul]
    have e1 : (a₁⁻¹ * a₂) * (a₂⁻¹ * a₁) = 1 := by group
    have e2 : a₂.val * (a₂⁻¹ * a₁).val = a₁.val := by rw [← Units.val_mul, mul_inv_cancel_left]
    rw [e1, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_assoc, Matrix.mul_assoc, e2, Matrix.mul_neg, add_neg_cancel,
      Units.val_one, BB_identity_blocks]
  have hzM : EB ((z : Q.x.K) • M) R₀ := hb₀ _ hz
  have hzN : EB ((z⁻¹ : Q.x.Kˣ).val • N) R₁ := by
    have : ((z : Q.x.K) • M)⁻¹ = (z⁻¹ : Q.x.Kˣ).val • N := inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, hMN])
    exact this ▸ hb₁ _ ⟨_, hz, rfl⟩
  let i0 : Fin (n - r) := ⟨0, Nat.sub_pos_of_lt hrn⟩
  have d1 : Vv i0 i0 = 1 := by simp [hVv, LowerRightUnitriangularBlock, QS.uT]
  have d2 : Vv⁻¹ i0 i0 = 1 := by
    haveI : Invertible (Q.uT b) := Matrix.invertibleOfIsUnitDet _ (by rw [unitriangular_det_eq_one]; exact isUnit_one)
    have ht := Matrix.blockTriangular_inv_of_blockTriangular (unitriangular_blockTriangular₂ Q b)
    have e := congrFun (congrFun (Matrix.mul_nonsing_inv _ hdet) i0) i0
    rw [Matrix.mul_apply, Finset.sum_eq_single i0, d1, one_mul, Matrix.one_apply_eq] at e
    · exact e
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hl | hl
      · rw [show Vv i0 j = 0 from unitriangular_blockTriangular₂ Q b hl, zero_mul]
      · rw [show Vv⁻¹ j i0 = 0 from ht hl, mul_zero]
    · simp
  have z1 : ‖(z : Q.x.K)‖ ≤ R₀ := by
    have := hzM (bl h (Sum.inr i0)) (bl h (Sum.inr i0))
    simpa [hMe, Matrix.smul_apply, lowerBlockMatrix_apply₂, d2] using this
  have z2 : ‖((z⁻¹ : Q.x.Kˣ) : Q.x.K)‖ ≤ R₁ := by
    have := hzN (bl h (Sum.inr i0)) (bl h (Sum.inr i0))
    simpa [N, Matrix.smul_apply, lowerBlockMatrix_apply₂, d1] using this
  have bM : EB M (R₀ * R₁) := fun i j => by
    have : M i j = ((z⁻¹ : Q.x.Kˣ) : Q.x.K) * ((z : Q.x.K) • M) i j := by simp [Matrix.smul_apply]
    rw [this, norm_mul, mul_comm R₀]
    exact mul_le_mul z2 (hzM i j) (norm_nonneg _) (zero_le_one.trans hR₁)
  have bN : EB N (R₀ * R₁) := fun i j => by
    have : N i j = (z : Q.x.K) * (((z⁻¹ : Q.x.Kˣ) : Q.x.K) • N) i j := by simp [Matrix.smul_apply]
    rw [this, norm_mul]
    exact mul_le_mul z1 (hzN i j) (norm_nonneg _) (zero_le_one.trans hR₀)
  have a := EB_blocks_of_EB_BB h (hMe ▸ bM)
  have c := EB_blocks_of_EB_BB h bN
  have le := le_max_left (R₀ * R₁) B
  refine ⟨a.1.mono le, c.1.mono le, c.2.2.mono le, fun i j => ?_, (hbB M ⟨bM, N, bN, hMN⟩).trans (le_max_right _ _)⟩
  have := c.2.1 i j
  rw [Matrix.neg_apply, norm_neg] at this
  exact this.trans le

end supp
end ArtinGaloisProofs.EntryBoundsBallVolumes
