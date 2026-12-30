import Gln.ArtinConjecture.GaloisFields.LFunctions.SchwartzFactorization.TensorMapEquivariant
set_option autoImplicit false
open MeasureTheory Complex Polynomial LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.z6fact2

theorem norm_unif (x : LF) (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) : ‖ϖ.val‖ = ((x.q : ℝ))⁻¹ := by
  unfold RamanujanSelberg.Unif at hϖ
  rw [NumberField.FinitePlace.norm_def, hϖ, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  have e : ∀ h, Multiplicative.toAdd (WithZero.unzero (x := WithZero.exp (-1 : ℤ)) h) = -1 := fun h => rfl
  rw [e]; simp [LF.q]

theorem norm_det (x : LF) {n : ℕ} (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (g : x.G n) (u : x.Kˣ) (d : ℤ)
    (hu : ‖u.val‖ = 1) (hdet : Matrix.GeneralLinearGroup.det g = u * ϖ ^ d) :
    ‖g.val.det‖ = (x.q : ℝ) ^ (-d) := by
  have : g.val.det = ((u * ϖ ^ d : x.Kˣ) : x.K) := by rw [← hdet]; rfl
  rw [this, Units.val_mul, norm_mul, hu, one_mul, Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif x ϖ hϖ,
    inv_zpow']

theorem cpow_real_zpow (q : ℕ) (hq : 0 < q) (d : ℤ) (w : ℂ) :
    (((q : ℝ) ^ d : ℝ) : ℂ) ^ w = (q : ℂ) ^ ((d : ℂ) * w) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  rw [← Complex.cpow_intCast, ← Complex.cpow_mul]
  · have : (Complex.log (q : ℂ)).im = 0 := by
      rw [Complex.log_im, Complex.natCast_arg]
    simp [Complex.mul_im, this]; exact Real.pi_pos
  · have : (Complex.log (q : ℂ)).im = 0 := by
      rw [Complex.log_im, Complex.natCast_arg]
    simp [Complex.mul_im, this]; exact Real.pi_pos.le

theorem isSchwartzVanishing_lt {x : LF} {n : ℕ} (g : x.G n) {φ : Fn x n} (h : IsSchwartzVanishingIf false φ) : IsSchwartzVanishingIf false (lt g φ) := by
  refine ⟨⟨h.1.1.comp_continuous (continuous_const.mul continuous_id), ?_⟩, fun h' => absurd h' (by simp)⟩
  let e : Matrix (Fin n) (Fin n) x.K ≃ₜ Matrix (Fin n) (Fin n) x.K :=
    { toEquiv := Units.mulLeft (g⁻¹ : x.G n)
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  exact h.1.2.comp_homeomorph e

theorem isI_leftTranslate {L : LL} {x : LF} {n : ℕ} {μ : Measure (x.G n)} {Φ : x.W} {σ τ : Irr x n}
    {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ} (hμ : μ.IsHaarMeasure) (hBi : ∀ g a b, B (σ.π g a) (τ.π g b) = B a b)
    (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (g : x.G n) (u : x.Kˣ) (d : ℤ) (hu : ‖u.val‖ = 1)
    (hdet : Matrix.GeneralLinearGroup.det g = u * ϖ ^ d) (φ : Fn x n) (a : σ.V) (b : τ.V) (e : ℤ →₀ ℂ)
    (h : IsZetaMatrixCoefficient L μ Φ B φ a (τ.π g⁻¹ b) e) :
    IsZetaMatrixCoefficient L μ Φ B (lt g φ) a b ((((x.q : ℂ) ^ (((n : ℂ) - 1) / 2)) ^ (-d)) • Finsupp.mapDomain (· + d) e) := by
  obtain ⟨c0, hc0⟩ := h
  refine ⟨c0, fun s hs => ?_⟩
  have hq0 : 0 < x.q := by have := q_gt x; omega
  have hq : (x.q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hnd : ‖g.val.det‖ = (x.q : ℝ) ^ (-d) := norm_det x ϖ hϖ g u d hu hdet
  set w : ℂ := s + ((n : ℂ) - 1) / 2 with hw
  have hZ : godementJacquetZeta₂ μ (lt g φ) (fun y => B (σ.π y a) b) s =
      (x.q : ℂ) ^ (((-d : ℤ) : ℂ) * w) * godementJacquetZeta₂ μ φ (fun y => B (σ.π y a) (τ.π g⁻¹ b)) s := by
    unfold godementJacquetZeta₂
    rw [← integral_const_mul, ← integral_mul_left_eq_self _ g]
    congr 1; ext y
    have h1 : (g⁻¹).val * (g * y).val = y.val := by rw [Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]
    have h2 : B (σ.π (g * y) a) b = B (σ.π y a) (τ.π g⁻¹ b) := by
      rw [← hBi g⁻¹ (σ.π (g * y) a) b, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]
    have h3 : ((‖(g * y).val.det‖ : ℝ) : ℂ) ^ w =
        (x.q : ℂ) ^ (((-d : ℤ) : ℂ) * w) * ((‖y.val.det‖ : ℝ) : ℂ) ^ w := by
      rw [Units.val_mul, Matrix.det_mul, norm_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), hnd, cpow_real_zpow _ hq0]
    simp only [lt]
    rw [h1, h2, h3]; ring
  rw [hZ, mul_assoc, hc0 s hs, Finsupp.sum_smul_index (fun _ => by simp),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun k _ => ?_
  have e1 : (x.q : ℂ) ^ (((-d : ℤ) : ℂ) * w) =
      ((x.q : ℂ) ^ (((n : ℂ) - 1) / 2)) ^ (-d) * (x.q : ℂ) ^ (-((d : ℂ) * s)) := by
    rw [← Complex.cpow_int_mul, ← Complex.cpow_add _ _ hq]; congr 1; rw [hw]; push_cast; ring
  have e2 : (x.q : ℂ) ^ (-(((k + d : ℤ) : ℂ) * s)) = (x.q : ℂ) ^ (-((k : ℂ) * s)) * (x.q : ℂ) ^ (-((d : ℂ) * s)) := by
    rw [← Complex.cpow_add _ _ hq]; congr 1; push_cast; ring
  rw [e1, e2]; ring

theorem integralVector_equivariant {L : LL} {x : LF} {n : ℕ} {μ : Measure (x.G n)} {Φ : x.W} {σ τ : Irr x n}
    {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ} (hμ : μ.IsHaarMeasure) (hB : B ≠ 0)
    (hBi : ∀ g a b, B (σ.π g a) (τ.π g b) = B a b) (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (a : σ.V)
    (I : Fn x n →ₗ[ℂ] (ℤ →₀ σ.V))
    (hI : ∀ φ b, IsSchwartzVanishingIf false φ → IsZetaMatrixCoefficient L μ Φ B φ a b (Finsupp.mapRange.linearMap (B.flip b) (I φ)))
    (φ : Fn x n) (g : x.G n) (u : x.Kˣ) (d : ℤ) (hφ : IsSchwartzVanishingIf false φ) (hu : ‖u.val‖ = 1)
    (hdet : Matrix.GeneralLinearGroup.det g = u * ϖ ^ d) :
    I (lt g φ) = (((x.q : ℂ) ^ (((n : ℂ) - 1) / 2)) ^ (-d)) •
      Finsupp.mapDomain (· + d) (Finsupp.mapRange.linearMap (σ.π g) (I φ)) := by
  set c : ℂ := ((x.q : ℂ) ^ (((n : ℂ) - 1) / 2)) ^ (-d)
  have hmap : ∀ b (v : ℤ →₀ σ.V), Finsupp.mapRange.linearMap (B.flip b)
      (c • Finsupp.mapDomain (· + d) (Finsupp.mapRange.linearMap (σ.π g) v)) =
      c • Finsupp.mapDomain (· + d) (Finsupp.mapRange.linearMap (B.flip (τ.π g⁻¹ b)) v) := by
    intro b v
    rw [map_smul]; congr 1
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v1 v2 h1 h2 => simp only [map_add, Finsupp.mapDomain_add, h1, h2]
    | single k w =>
      simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single,
        LinearMap.flip_apply]
      congr 1
      rw [← hBi g w (τ.π g⁻¹ b), ← Module.End.mul_apply (τ.π g), ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply]
  ext k
  rw [← sub_eq_zero]
  apply eq_zero_of_invariant_pairing_left B hB hBi
  intro b
  have hu1 := isI_unique (hI (lt g φ) b (isSchwartzVanishing_lt g hφ))
    (show IsZetaMatrixCoefficient L μ Φ B (lt g φ) a b (Finsupp.mapRange.linearMap (B.flip b)
      (c • Finsupp.mapDomain (· + d) (Finsupp.mapRange.linearMap (σ.π g) (I φ)))) by
      rw [hmap]; exact isI_leftTranslate hμ hBi ϖ hϖ g u d hu hdet φ a b _ (hI φ (τ.π g⁻¹ b) hφ))
  have := congrArg (fun f : ℤ →₀ ℂ => f k) hu1
  simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.flip_apply] at this
  rw [map_sub, LinearMap.sub_apply, this]; simp
end ArtinGaloisProofs.z6fact2
