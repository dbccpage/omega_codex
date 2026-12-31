import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolynomialRepresentations.BoundedImpliesPolynomial
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolynomialRepresentations.QRDecomposition
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.z6pol

variable {N d : ℕ} (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ)

theorem span_top (hirr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ W, ξ g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : Fin d → ℂ} (hv0 : v ≠ 0) (w : Fin d → ℂ) :
    ∃ c : GL (Fin N) ℂ →₀ ℂ, w = c.sum fun h a => a • (ξ h *ᵥ v) := by
  let W := Submodule.span ℂ (Set.range fun h => ξ h *ᵥ v)
  have hinv : ∀ g, ∀ y ∈ W, ξ g *ᵥ y ∈ W := by
    intro g y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * h, by simp only [map_mul, Matrix.mulVec_mulVec]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [Matrix.mulVec_smul]; exact W.smul_mem c hx
  have hv : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
  rcases hirr W hinv with h | h
  · exact absurd (h ▸ hv : v ∈ (⊥ : Submodule ℂ (Fin d → ℂ))) (by simpa using hv0)
  · obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h ▸ Submodule.mem_top : w ∈ W)
    exact ⟨c, hc.symm⟩

theorem entry_eq {v : Fin d → ℂ} (g : GL (Fin N) ℂ) (j : Fin d) (c : GL (Fin N) ℂ →₀ ℂ)
    (hc : Pi.single j 1 = c.sum fun h a => a • (ξ h *ᵥ v)) (i : Fin d) :
    ξ g i j = ∑ h ∈ c.support, c h * (ξ (g * h) *ᵥ v) i := by
  have h1 : ξ g i j = (ξ g *ᵥ Pi.single j 1) i := by simp [Matrix.mulVec_single]
  rw [h1, hc, Finsupp.sum, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.mulVec_smul, map_mul, ← Matrix.mulVec_mulVec]
  rfl

theorem Fbd (a : Fin N → ℤ) (m : ℤ) (M : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin N × Fin N) ℂ)
    (hP : ∀ g i j, ξ g i j * g.val.det ^ M = MvPolynomial.eval (fun x => g.val x.1 x.2) (P i j))
    (v : Fin d → ℂ)
    (hv : ∀ b : GL (Fin N) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (x : GL (Fin N) ℂ) (k b : Matrix (Fin N) (Fin N) ℂ), x.val = k * b →
      b.BlockTriangular id → kᴴ * k = 1 → (∀ i j, ‖k i j‖ ≤ 1) → ∀ r,
      ‖x.val.det ^ (-m) * (ξ x *ᵥ v) r‖ ≤ C1 * ∏ i, ‖b i i‖ ^ (a i - m) := by
  choose C hC using fun r j => poly_bdd (P r j)
  have hC0 : ∀ r j, 0 ≤ C r j := fun r j => (norm_nonneg _).trans (hC r j 0 (by simp))
  refine ⟨∑ r, ∑ j, C r j * ‖v j‖, Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hC0 r j) (norm_nonneg _), fun x k b hx hb hk hk1 r => ?_⟩
  have hdk : ‖k.det‖ = 1 := det_unitary k hk
  have hk0 : k.det ≠ 0 := by intro h; rw [h, norm_zero] at hdk; exact zero_ne_one hdk
  have hdx : x.val.det = k.det * ∏ i, b i i := by rw [hx, det_mul, det_of_isUpperTriangular hb]
  have hbd : b.det ≠ 0 := by
    intro h0
    have := Matrix.GeneralLinearGroup.det_ne_zero x
    rw [hx, det_mul, h0, mul_zero] at this
    exact this rfl
  have hb0 : ∀ i, b i i ≠ 0 := by
    rw [det_of_isUpperTriangular hb] at hbd
    exact fun i => (Finset.prod_ne_zero_iff.1 hbd) i (Finset.mem_univ i)
  let kU := Matrix.GeneralLinearGroup.mkOfDetNeZero k hk0
  let bU := Matrix.GeneralLinearGroup.mkOfDetNeZero b hbd
  have hxe : x = kU * bU := Units.ext hx
  have hxv : ξ x *ᵥ v = (∏ i, b i i ^ a i) • (ξ kU *ᵥ v) := by
    rw [hxe, map_mul, ← Matrix.mulVec_mulVec, hv bU hb, Matrix.mulVec_smul]
    rfl
  have hkr : ‖(ξ kU *ᵥ v) r‖ ≤ ∑ r, ∑ j, C r j * ‖v j‖ := by
    have h1 : ‖(ξ kU *ᵥ v) r‖ ≤ ∑ j, C r j * ‖v j‖ := by
      simp only [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h2 := congrArg norm (hP kU r j)
      rw [norm_mul, norm_pow] at h2
      have h3 : ‖kU.val.det‖ = 1 := hdk
      rw [h3, one_pow, mul_one] at h2
      rw [h2]
      exact hC r j _ fun p => hk1 p.1 p.2
    exact h1.trans (Finset.single_le_sum (f := fun r => ∑ j, C r j * ‖v j‖)
      (fun r _ => Finset.sum_nonneg fun j _ => mul_nonneg (hC0 r j) (norm_nonneg _)) (Finset.mem_univ r))
  rw [hxv, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_zpow, hdx, norm_mul, hdk, one_mul, norm_prod,
    norm_prod, ← mul_assoc]
  have hprod : (∏ i, ‖b i i‖) ^ (-m) * ∏ i, ‖b i i‖ ^ a i = ∏ i, ‖b i i‖ ^ (a i - m) := by
    rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_add₀ (norm_ne_zero_iff.2 (hb0 i))]
    congr 1; ring
  simp only [norm_zpow] at hprod ⊢
  rw [hprod, mul_comm]
  exact mul_le_mul_of_nonneg_right hkr (Finset.prod_nonneg fun i _ => zpow_nonneg (norm_nonneg _) _)

theorem prod_hi (a : Fin N → ℤ) (m : ℤ) (ham : ∀ i, m ≤ a i) (b : Matrix (Fin N) (Fin N) ℂ) (T : ℝ)
    (hT : ∀ i, ‖b i i‖ ≤ T) : ∏ i, ‖b i i‖ ^ (a i - m) ≤ ∏ i, T ^ (a i - m).toNat := by
  refine Finset.prod_le_prod₀ (fun i _ => zpow_nonneg (norm_nonneg _) _) fun i _ => ?_
  rw [← Int.toNat_of_nonneg (sub_nonneg.2 (ham i)), zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (ham i))]
  exact pow_le_pow_left₀ (norm_nonneg _) (hT i) _

theorem prod_lo (a : Fin N → ℤ) (m : ℤ) (ham : ∀ i, a i ≤ m) (b : Matrix (Fin N) (Fin N) ℂ) (T : ℝ)
    (hT : ∀ i, ‖(b i i)⁻¹‖ ≤ T) : ∏ i, ‖b i i‖ ^ (a i - m) ≤ ∏ i, T ^ (m - a i).toNat := by
  refine Finset.prod_le_prod₀ (fun i _ => zpow_nonneg (norm_nonneg _) _) fun i _ => ?_
  have : ‖b i i‖ ^ (a i - m) = ‖(b i i)⁻¹‖ ^ (m - a i).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (ham i)), norm_inv, _root_.inv_zpow', neg_sub]
  rw [this]
  exact pow_le_pow_left₀ (norm_nonneg _) (hT i) _

end ArtinGaloisProofs.z6pol
