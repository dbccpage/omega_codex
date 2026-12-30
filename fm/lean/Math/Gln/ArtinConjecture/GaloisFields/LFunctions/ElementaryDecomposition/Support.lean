import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.DiagonalBounds
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6dec
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem inK_iff_congruent (m : ℕ) (j : Matrix (Fin n) (Fin n) x.K) : InPrincipalCongruenceSubgroup m j ↔ SymplecticTransfer.Cong x.v m j := by
  have e : ((x.q : ℝ) ^ (-(m : ℤ))) = (SymplecticTransfer.qv x.v)⁻¹ ^ m := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]; rfl
  unfold InPrincipalCongruenceSubgroup SymplecticTransfer.Cong; rw [e]

def InElementarySupport (m : ℕ) (M : Matrix (Fin n) (Fin n) x.K) : Prop :=
  ∃ (v : UnipotentIndex n → x.K) (t : x.K) (j : Matrix (Fin n) (Fin n) x.K), t ≠ 0 ∧ InPrincipalCongruenceSubgroup m j ∧ M = unip v * dg t * j

theorem Pc_mul_congruence_iff {m : ℕ} (M : Matrix (Fin n) (Fin n) x.K) {Y : x.G n} (hY : Y ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m) :
    InElementarySupport m (M * Y.val) ↔ InElementarySupport m M := by
  constructor
  · rintro ⟨v, t, j, ht, hj, e⟩
    refine ⟨v, t, j * (Y⁻¹).val, ht, (inK_iff_congruent m _).2 (((inK_iff_congruent m j).1 hj).mul hY.2), ?_⟩
    rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_one]
  · rintro ⟨v, t, j, ht, hj, e⟩
    refine ⟨v, t, j * Y.val, ht, (inK_iff_congruent m _).2 (((inK_iff_congruent m j).1 hj).mul hY.1), ?_⟩
    rw [e, Matrix.mul_assoc]

def sc (t : x.K) (v : UnipotentIndex n → x.K) : UnipotentIndex n → x.K := fun s => if s.1.1.val = 0 then t * v s else v s

theorem firstDiagonal_mul_unip (t : x.K) (v : UnipotentIndex n → x.K) : dg t * unip v = unip (sc t v) * dg t := by
  refine Matrix.ext fun i j => ?_
  simp only [dg, diagonal_mul, mul_diagonal]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt _ h, ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt _ h]
    have hj : j.val ≠ 0 := by rw [Fin.lt_def] at h; omega
    simp only [sc, if_neg hj, mul_one]
    split_ifs <;> simp
  · simp [unip_diag]
  · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt _ h, ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt _ h]; simp

theorem firstDiagonal_mul (t t' : x.K) : (dg t : Matrix (Fin n) (Fin n) x.K) * dg t' = dg (t * t') := by
  simp only [dg, diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp

theorem firstDiagonal_one : (dg 1 : Matrix (Fin n) (Fin n) x.K) = 1 := by
  simp only [dg]; rw [← diagonal_one]; congr 1; funext i; split_ifs <;> rfl

theorem unip_zero : unip (0 : UnipotentIndex n → x.K) = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [unip, of_apply, one_apply, Pi.zero_apply]
  split_ifs <;> rfl

theorem Pc_unip_mul_dg_mul {m : ℕ} (w : UnipotentIndex n → x.K) {t₀ : x.K} (ht₀ : t₀ ≠ 0) {M : Matrix (Fin n) (Fin n) x.K}
    (h : InElementarySupport m M) : InElementarySupport m (unip w * dg t₀ * M) := by
  obtain ⟨v, t, j, ht, hj, e⟩ := h
  refine ⟨pm w (sc t₀ v), t₀ * t, j, mul_ne_zero ht₀ ht, hj, ?_⟩
  rw [e, unip_mulCoords, ← firstDiagonal_mul]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (unip w) (dg t₀), firstDiagonal_mul_unip, ← Matrix.mul_assoc]

theorem unip_inv_mul (w : UnipotentIndex n → x.K) : unip (ArtinGaloisProofs.HessenbergFourierIdentity.unipotentInverseCoords w) * unip w = 1 := by
  rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_unipotentInverseCoords]
  exact Matrix.nonsing_inv_mul _ (by rw [det_unip]; exact isUnit_one)

theorem Pc_unip_mul_dg_mul_iff {m : ℕ} (w : UnipotentIndex n → x.K) {t₀ : x.K} (ht₀ : t₀ ≠ 0) (M : Matrix (Fin n) (Fin n) x.K) :
    InElementarySupport m (unip w * dg t₀ * M) ↔ InElementarySupport m M := by
  refine ⟨fun h => ?_, Pc_unip_mul_dg_mul w ht₀⟩
  have h2 := Pc_unip_mul_dg_mul (ArtinGaloisProofs.HessenbergFourierIdentity.unipotentInverseCoords (sc t₀⁻¹ w)) (inv_ne_zero ht₀) h
  have e : unip (ArtinGaloisProofs.HessenbergFourierIdentity.unipotentInverseCoords (sc t₀⁻¹ w)) * dg t₀⁻¹ * (unip w * dg t₀ * M) = M := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (unip _) (dg t₀⁻¹), firstDiagonal_mul_unip, ← Matrix.mul_assoc, unip_inv_mul, Matrix.one_mul,
      firstDiagonal_mul, inv_mul_cancel₀ ht₀, firstDiagonal_one, Matrix.one_mul]
  rwa [e] at h2

theorem cong_conj_diag {m W : ℕ} (d d' : Fin n → x.K) (hdd : ∀ i, d i * d' i = 1)
    (hb : ∀ r s, ‖d r‖ * ‖d' s‖ ≤ SymplecticTransfer.qv x.v ^ W) {j : Matrix (Fin n) (Fin n) x.K}
    (hj : SymplecticTransfer.Cong x.v (m + W) j) : SymplecticTransfer.Cong x.v m (diagonal d * j * diagonal d') := by
  intro r s
  have e1 : diagonal d * j * diagonal d' - 1 = diagonal d * (j - 1) * diagonal d' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, diagonal_mul_diagonal]
    congr 1
    rw [← diagonal_one]; congr 1; funext i; exact (hdd i).symm
  rw [e1, mul_diagonal, diagonal_mul, norm_mul, norm_mul]
  have hq := SymplecticTransfer.residueCard_pos₃ x.v
  have h1 := hj r s
  calc ‖d r‖ * ‖(j - 1) r s‖ * ‖d' s‖ = (‖d r‖ * ‖d' s‖) * ‖(j - 1) r s‖ := by ring
    _ ≤ SymplecticTransfer.qv x.v ^ W * ((SymplecticTransfer.qv x.v)⁻¹ ^ (m + W)) :=
        mul_le_mul (hb r s) h1 (norm_nonneg _) (pow_pos hq W).le
    _ = (SymplecticTransfer.qv x.v)⁻¹ ^ m := by
        rw [inv_pow, inv_pow, pow_add]; field_simp

theorem cocharacter_val_eq_diagonal (μ : Fin n → ℤ) : (SymplecticTransfer.tμ n x.v μ).val = diagonal fun i => ((SymplecticTransfer.unif x.v ^ μ i : x.Kˣ) : x.K) := by
  rw [SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val]

theorem torusElement_inv_val_eq_diagonal (μ : Fin n → ℤ) :
    ((SymplecticTransfer.tμ n x.v μ)⁻¹).val = diagonal fun i => ((SymplecticTransfer.unif x.v ^ (-μ i) : x.Kˣ) : x.K) := by
  rw [← SymplecticTransfer.tμ_neg, cocharacter_val_eq_diagonal]; rfl

theorem norm_unif_zpow_mul_le {μ : Fin n → ℤ} {W : ℕ} (hW : ∀ r s, μ r - μ s ≤ W) (r s : Fin n) :
    ‖((SymplecticTransfer.unif x.v ^ μ r : x.Kˣ) : x.K)‖ * ‖((SymplecticTransfer.unif x.v ^ (-μ s) : x.Kˣ) : x.K)‖ ≤ SymplecticTransfer.qv x.v ^ W ∧
    ‖((SymplecticTransfer.unif x.v ^ (-μ r) : x.Kˣ) : x.K)‖ * ‖((SymplecticTransfer.unif x.v ^ μ s : x.Kˣ) : x.K)‖ ≤ SymplecticTransfer.qv x.v ^ W := by
  have hq := SymplecticTransfer.one_lt_residueCard₇ x.v
  have hq0 := SymplecticTransfer.residueCard_pos₃ x.v
  rw [SymplecticTransfer.norm_unif_zpow, SymplecticTransfer.norm_unif_zpow, SymplecticTransfer.norm_unif_zpow, SymplecticTransfer.norm_unif_zpow,
    ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne', ← zpow_natCast]
  exact ⟨zpow_le_zpow_right₀ hq.le (by have := hW s r; omega),
    zpow_le_zpow_right₀ hq.le (by have := hW r s; omega)⟩

theorem cong_conj_torusElement {m W : ℕ} {μ : Fin n → ℤ} (hW : ∀ r s, μ r - μ s ≤ W) {j : Matrix (Fin n) (Fin n) x.K}
    (hj : SymplecticTransfer.Cong x.v (m + W) j) :
    SymplecticTransfer.Cong x.v m ((SymplecticTransfer.tμ n x.v μ).val * j * ((SymplecticTransfer.tμ n x.v μ)⁻¹).val) ∧
    SymplecticTransfer.Cong x.v m (((SymplecticTransfer.tμ n x.v μ)⁻¹).val * j * (SymplecticTransfer.tμ n x.v μ).val) := by
  rw [cocharacter_val_eq_diagonal, torusElement_inv_val_eq_diagonal]
  refine ⟨cong_conj_diag _ _ (fun i => ?_) (fun r s => (norm_unif_zpow_mul_le hW r s).1) hj,
    cong_conj_diag _ _ (fun i => ?_) (fun r s => (norm_unif_zpow_mul_le hW r s).2) hj⟩
  · rw [← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  · rw [← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

theorem conj_torusElement_mem_congruence {m W : ℕ} {μ : Fin n → ℤ} (hW : ∀ r s, μ r - μ s ≤ W) {J : x.G n}
    (hJ : J ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) (m + W)) :
    SymplecticTransfer.tμ n x.v μ * J * (SymplecticTransfer.tμ n x.v μ)⁻¹ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m ∧
    (SymplecticTransfer.tμ n x.v μ)⁻¹ * J * SymplecticTransfer.tμ n x.v μ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [Units.val_mul] using (cong_conj_torusElement hW hJ.1).1
  · simpa [Units.val_mul, mul_assoc] using (cong_conj_torusElement hW hJ.2).1
  · simpa [Units.val_mul] using (cong_conj_torusElement hW hJ.1).2
  · simpa [Units.val_mul, mul_assoc] using (cong_conj_torusElement hW hJ.2).2

end ArtinGaloisProofs.z6dec
