import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolynomialRepresentations.DiagonalWeightBounds
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.z6pol

variable {N d : ℕ} (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ)

theorem hiBound (a : Fin N → ℤ) (m : ℤ) (ham : ∀ i, m ≤ a i) (M : ℕ)
    (P : Fin d → Fin d → MvPolynomial (Fin N × Fin N) ℂ)
    (hP : ∀ g i j, ξ g i j * g.val.det ^ M = MvPolynomial.eval (fun x => g.val x.1 x.2) (P i j))
    (hirr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ W, ξ g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (v : Fin d → ℂ) (hv0 : v ≠ 0)
    (hv : ∀ b : GL (Fin N) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v)
    (i j : Fin d) (R : ℝ) : ∃ C : ℝ, ∀ g : GL (Fin N) ℂ, (∀ a b, ‖g.val a b‖ ≤ R) →
      ‖g.val.det ^ (-m) * ξ g i j‖ ≤ C := by
  obtain ⟨c, hc⟩ := span_top ξ hirr hv0 (Pi.single j 1)
  obtain ⟨C1, hC10, hC1⟩ := Fbd ξ a m M P hP v hv
  refine ⟨∑ h ∈ c.support, ‖c h‖ * (‖h.val.det‖ ^ m * (C1 * ∏ l, (N * N * R * S h.val) ^ (a l - m).toNat)),
    fun g hg => ?_⟩
  rw [entry_eq ξ g j c hc i, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  obtain ⟨k, b, hx, hb, hk, hk1⟩ := qr (g * h).val
  have hg0 := Matrix.GeneralLinearGroup.det_ne_zero g
  have hh0 := Matrix.GeneralLinearGroup.det_ne_zero h
  have key : g.val.det ^ (-m) * (c h * (ξ (g * h) *ᵥ v) i) =
      c h * (h.val.det ^ m * ((g * h).val.det ^ (-m) * (ξ (g * h) *ᵥ v) i)) := by
    have := zpow_ne_zero m hg0
    have := zpow_ne_zero m hh0
    rw [Units.val_mul, det_mul, mul_zpow]
    simp only [_root_.zpow_neg]
    field_simp
  rw [key, norm_mul, norm_mul, norm_zpow]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hC1 _ k b hx hb hk hk1 i).trans
    (mul_le_mul_of_nonneg_left ?_ hC10)) (zpow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
  refine prod_hi a m ham b _ fun l => (qr_diag _ k b hx hk hk1 l).trans ?_
  rw [Units.val_mul]
  exact (S_mul _ _).trans (mul_le_mul_of_nonneg_right (S_le _ R hg) (S_nonneg _))

theorem loBound (a : Fin N → ℤ) (m : ℤ) (ham : ∀ i, a i ≤ m) (M : ℕ)
    (P : Fin d → Fin d → MvPolynomial (Fin N × Fin N) ℂ)
    (hP : ∀ g i j, ξ g i j * g.val.det ^ M = MvPolynomial.eval (fun x => g.val x.1 x.2) (P i j))
    (hirr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ W, ξ g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (v : Fin d → ℂ) (hv0 : v ≠ 0)
    (hv : ∀ b : GL (Fin N) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v)
    (i j : Fin d) (R : ℝ) : ∃ C : ℝ, ∀ g : GL (Fin N) ℂ, (∀ a b, ‖g.val a b‖ ≤ R) →
      ‖g.val.det ^ m * ξ g⁻¹ j i‖ ≤ C := by
  obtain ⟨c, hc⟩ := span_top ξ hirr hv0 (Pi.single i 1)
  obtain ⟨C1, hC10, hC1⟩ := Fbd ξ a m M P hP v hv
  refine ⟨∑ h ∈ c.support, ‖c h‖ * (‖h.val.det‖ ^ m * (C1 * ∏ l, (S (h⁻¹).val * (N * N * R)) ^ (m - a l).toNat)),
    fun g hg => ?_⟩
  rw [entry_eq ξ g⁻¹ i c hc j, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  obtain ⟨k, b, hx, hb, hk, hk1⟩ := qr (g⁻¹ * h).val
  have hg0 := Matrix.GeneralLinearGroup.det_ne_zero g
  have hh0 := Matrix.GeneralLinearGroup.det_ne_zero h
  have hgi : (g⁻¹).val.det = (g.val.det)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
  have key : g.val.det ^ m * (c h * (ξ (g⁻¹ * h) *ᵥ v) j) =
      c h * (h.val.det ^ m * ((g⁻¹ * h).val.det ^ (-m) * (ξ (g⁻¹ * h) *ᵥ v) j)) := by
    have := zpow_ne_zero m hg0
    have := zpow_ne_zero m hh0
    rw [Units.val_mul, det_mul, hgi, mul_zpow, _root_.inv_zpow', neg_neg]
    simp only [_root_.zpow_neg]
    field_simp
  rw [key, norm_mul, norm_mul, norm_zpow]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hC1 _ k b hx hb hk hk1 j).trans
    (mul_le_mul_of_nonneg_left ?_ hC10)) (zpow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
  refine prod_lo a m ham b _ fun l => ?_
  have hy : (h⁻¹ * g).val * (g⁻¹ * h).val = 1 := by
    rw [← Units.val_mul]; simp [mul_assoc]
  refine ((qr_diag_inv _ _ k b hy hx hb hk1 l).2).trans ?_
  rw [Units.val_mul]
  exact (S_mul _ _).trans (mul_le_mul_of_nonneg_left (S_le _ R hg) (S_nonneg _))

def zI (z : ℂ) (hz : z ≠ 0) : GL (Fin N) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun _ => z)
    (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => hz)

theorem central (a : Fin N → ℤ)
    (hirr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ W, ξ g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (v : Fin d → ℂ) (hv0 : v ≠ 0)
    (hv : ∀ b : GL (Fin N) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v)
    (z : ℂ) (hz : z ≠ 0) : ξ (zI z hz) = z ^ (∑ i, a i) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hcomm : ∀ g, ξ (zI z hz) * ξ g = ξ g * ξ (zI z hz) := fun g => by
    rw [← map_mul, ← map_mul]
    congr 1
    ext i j
    simp [zI, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  let W := LinearMap.ker (ξ (zI z hz) - z ^ (∑ i, a i) • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin
  have hinv : ∀ g, ∀ y ∈ W, ξ g *ᵥ y ∈ W := by
    intro g y hy
    simp only [W, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, Matrix.sub_mul, hcomm, Matrix.smul_mul, Matrix.one_mul,
      show ξ g * ξ (zI z hz) - (z ^ ∑ i, a i) • ξ g = ξ g * (ξ (zI z hz) - (z ^ ∑ i, a i) • 1) by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one],
      ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
  have hvW : v ∈ W := by
    simp only [W, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    rw [hv (zI z hz) (Matrix.blockTriangular_diagonal _), sub_eq_zero]
    congr 1
    have hs : ∀ s : Finset (Fin N), ∏ x ∈ s, z ^ a x = z ^ ∑ i ∈ s, a i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ hz]
    simpa [zI] using hs Finset.univ
  rcases hirr W hinv with h | h
  · exact absurd (h ▸ hvW : v ∈ (⊥ : Submodule ℂ (Fin d → ℂ))) (by simpa using hv0)
  · refine Matrix.ext_iff_mulVec.2 fun w => ?_
    have : w ∈ W := h ▸ Submodule.mem_top
    simp only [W, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at this
    exact this

def adjU (g : GL (Fin N) ℂ) : GL (Fin N) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (adjugate g.val)
    (by rw [det_adjugate]; exact pow_ne_zero _ (Matrix.GeneralLinearGroup.det_ne_zero g))

theorem inv_eq (g : GL (Fin N) ℂ) :
    g⁻¹ = zI (g.val.det)⁻¹ (inv_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero g)) * adjU g := by
  ext : 1
  rw [Units.val_mul]
  simp only [zI, adjU, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  rw [Matrix.coe_units_inv, Matrix.inv_def]
  ext i j
  simp [Matrix.diagonal_mul, Ring.inverse_eq_inv', smul_eq_mul]

end ArtinGaloisProofs.z6pol
