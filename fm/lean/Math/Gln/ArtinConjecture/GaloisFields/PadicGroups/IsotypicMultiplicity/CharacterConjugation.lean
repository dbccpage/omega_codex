import Gln.ArtinConjecture.GaloisFields.PadicGroups.IsotypicMultiplicity.CentralConjugation
set_option autoImplicit false
noncomputable section
open scoped Classical
open IsDedekindDomain
namespace ArtinGaloisProofs.a5_e1e
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem map_smul_integerInclusion (r : x.v.adicCompletionIntegers x.F) (M : IntegralLocalMatrix x n) :
    (r • M).map (cO x) = (cO x r) • M.map (cO x) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem unif_int {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) : (ϖ : x.K) ∈ x.v.adicCompletionIntegers x.F := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  have : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) := hϖ
  rw [this, ← WithZero.exp_zero]
  exact WithZero.exp_le_exp.2 (by norm_num)

theorem unif_norm {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  have : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) := hϖ
  rw [this, ← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.2 (by norm_num)

theorem unif_res {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) :
    IsLocalRing.residue _ (⟨(ϖ : x.K), unif_int hϖ⟩ : x.v.adicCompletionIntegers x.F) = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have hw := u.mul_inv
  rw [hu] at hw
  have h2 := congrArg (fun t => ‖cO x t‖) hw
  simp only [map_mul, map_one, norm_mul, norm_one] at h2
  have h3 : ‖cO x (⟨(ϖ : x.K), unif_int hϖ⟩ : x.v.adicCompletionIntegers x.F)‖ < 1 := unif_norm hϖ
  have h4 := norm_integerInclusion_le_one (x := x) ((u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ) : x.v.adicCompletionIntegers x.F)
  have h5 := norm_nonneg (cO x (⟨(ϖ : x.K), unif_int hϖ⟩ : x.v.adicCompletionIntegers x.F))
  nlinarith

theorem mem_KO_of_inKm {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) (X : IntegralLocalMatrix x n) (h : x.G n)
    (hh : InCongruenceSubgroup₂ ϖ m X h) : h ∈ IntegralPointsGL x n := by
  set ϖO : x.v.adicCompletionIntegers x.F := ⟨(ϖ : x.K), unif_int hϖ⟩ with hϖO
  set H : IntegralLocalMatrix x n := 1 + ϖO ^ m • X with hH
  have hHv : H.map (fun y => (y : x.K)) = h.val := by
    rw [hh, map_coe_eq_map_integerInclusion, hH, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), map_smul_integerInclusion, map_pow]
    rfl
  have hres : (IsLocalRing.residue (x.v.adicCompletionIntegers x.F)).mapMatrix H = 1 := by
    have h0 : IsLocalRing.residue _ ϖO = 0 := unif_res hϖ
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hH, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      map_mul, map_pow, h0, zero_pow (show m ≠ 0 by omega), zero_mul, add_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hdet : IsUnit H.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, hres, Matrix.det_one]
    exact one_ne_zero
  have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  refine (mem_maximalCompact_iff_exists_integral h).2 ⟨H, H⁻¹, hHv, ?_⟩
  have e1 : h.val * (H⁻¹).map (fun y => (y : x.K)) = 1 := by
    rw [← hHv, map_coe_eq_map_integerInclusion, map_coe_eq_map_integerInclusion, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  calc (H⁻¹).map (fun y => (y : x.K)) = (h⁻¹).val * h.val * (H⁻¹).map (fun y => (y : x.K)) := by
        rw [Units.inv_mul, Matrix.one_mul]
    _ = (h⁻¹).val := by rw [Matrix.mul_assoc, e1, Matrix.mul_one]

theorem levelCongruence_conj {ϖ : x.Kˣ} {m : ℕ} {k : x.G n} {A B : IntegralLocalMatrix x n} (hA : A.map (fun y => (y : x.K)) = k.val)
    (hB : B.map (fun y => (y : x.K)) = (k⁻¹).val) {X : IntegralLocalMatrix x n} {h : x.G n} (hh : InCongruenceSubgroup₂ ϖ m X h) :
    InCongruenceSubgroup₂ ϖ m (B * X * A) (k⁻¹ * h * k) := by
  unfold InCongruenceSubgroup₂ at hh ⊢
  have hBA : (k⁻¹).val * k.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hM : (B * X * A).map (fun y => (y : x.K)) = (k⁻¹).val * X.map (fun y => (y : x.K)) * k.val := by
    rw [map_coe_eq_map_integerInclusion, Matrix.map_mul, Matrix.map_mul, ← map_coe_eq_map_integerInclusion, ← map_coe_eq_map_integerInclusion, ← map_coe_eq_map_integerInclusion, hA, hB]
  rw [hM, Units.val_mul, Units.val_mul, hh, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hBA, Matrix.mul_smul, Matrix.smul_mul]

theorem theta_conj (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (γ : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (A B X : IntegralLocalMatrix x n) :
    thetaV ψ₀ γ (B * X * A) =
      thetaV ψ₀ (A.map (IsLocalRing.residue _) * γ * B.map (IsLocalRing.residue _)) X := by
  unfold thetaV
  rw [Matrix.map_mul, Matrix.map_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem inKm_uniformizer_smul_of_succ {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} {X : IntegralLocalMatrix x n} {h : x.G n}
    (hh : InCongruenceSubgroup₂ ϖ (m + 1) X h) :
    InCongruenceSubgroup₂ ϖ m ((⟨(ϖ : x.K), unif_int hϖ⟩ : x.v.adicCompletionIntegers x.F) • X) h := by
  unfold InCongruenceSubgroup₂ at hh ⊢
  rw [hh, map_coe_eq_map_integerInclusion, map_coe_eq_map_integerInclusion, map_smul_integerInclusion, smul_smul, pow_succ]
  rfl

end ArtinGaloisProofs.a5_e1e
