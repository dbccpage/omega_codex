import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Tilt.Norm

namespace AbsoluteGrothendieck.SenDataFromTilt.T1

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Ideal Filter Topology

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

def galoisRingEquivCp (σ : baseGaloisGroup p) : ℂ_[p] ≃+* ℂ_[p] := MulSemiringAction.toRingEquiv (baseGaloisGroup p) ℂ_[p] σ

theorem galoisRingEquivCp_apply (σ : baseGaloisGroup p) (x : ℂ_[p]) : galoisRingEquivCp p σ x = σ • x := rfl

theorem galoisRingEquivCp_isom (σ : baseGaloisGroup p) (x : ℂ_[p]) : ‖galoisRingEquivCp p σ x‖ = ‖x‖ :=
  norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) x

def galoisHomTiltIntegers (σ : baseGaloisGroup p) : TiltIntegers p →+* TiltIntegers p :=
  preTiltMap p (unitBallEndOfIsometry (galoisRingEquivCp p σ) (galoisRingEquivCp_isom p σ))

variable {p}

theorem galoisHomTiltIntegers_coeff (σ : baseGaloisGroup p) (x : TiltIntegers p) (n : ℕ) (y : unitBallSubring ℂ_[p])
    (hy : PreTilt.coeff n x = Ideal.Quotient.mk _ y) :
    PreTilt.coeff n (galoisHomTiltIntegers p σ x) =
      Ideal.Quotient.mk _ (unitBallEndOfIsometry (galoisRingEquivCp p σ) (galoisRingEquivCp_isom p σ) y) := by
  show modPRingMap p _ (PreTilt.coeff n x) = _
  rw [hy]; rfl

variable (p)

instance mulSemiringAction_tiltIntegers : MulSemiringAction (baseGaloisGroup p) (TiltIntegers p) where
  smul σ x := galoisHomTiltIntegers p σ x
  one_smul x := by
    apply Perfection.ext; intro n
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
    show PreTilt.coeff n (galoisHomTiltIntegers p 1 x) = PreTilt.coeff n x
    rw [galoisHomTiltIntegers_coeff 1 x n y hy.symm, ← hy]
    congr 1; apply Subtype.ext; rw [unitBallEndOfIsometry_apply, galoisRingEquivCp_apply]; exact one_smul _ _
  mul_smul σ τ x := by
    apply Perfection.ext; intro n
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
    show PreTilt.coeff n (galoisHomTiltIntegers p (σ * τ) x) =
      PreTilt.coeff n (galoisHomTiltIntegers p σ (galoisHomTiltIntegers p τ x))
    rw [galoisHomTiltIntegers_coeff _ _ n _ (galoisHomTiltIntegers_coeff τ x n y hy.symm),
      galoisHomTiltIntegers_coeff (σ * τ) x n y hy.symm]
    congr 1; apply Subtype.ext; simp only [unitBallEndOfIsometry_apply, galoisRingEquivCp_apply]; exact mul_smul σ τ _
  smul_zero σ := map_zero (galoisHomTiltIntegers p σ)
  smul_add σ := map_add (galoisHomTiltIntegers p σ)
  smul_one σ := map_one (galoisHomTiltIntegers p σ)
  smul_mul σ := map_mul (galoisHomTiltIntegers p σ)

instance mulSemiringAction_tiltField : MulSemiringAction (baseGaloisGroup p) (TiltField p) :=
  IsFractionRing.mulSemiringAction (G := baseGaloisGroup p) (B := TiltIntegers p) (L := TiltField p)

instance tiltField_smulDistribClass : SMulDistribClass (baseGaloisGroup p) (TiltIntegers p) (TiltField p) :=
  IsFractionRing.smulDistribClass (G := baseGaloisGroup p) (B := TiltIntegers p) (L := TiltField p)

variable {p}

theorem tiltIntegers_smul_def (σ : baseGaloisGroup p) (a : TiltIntegers p) : σ • a = galoisHomTiltIntegers p σ a := rfl

theorem smul_tiltIntegers_to_tiltField (σ : baseGaloisGroup p) (a : TiltIntegers p) : σ • tiltIntegersInclusion p a = tiltIntegersInclusion p (σ • a) := by
  have h := smul_distrib_smul σ a (1 : TiltField p)
  rwa [smul_one, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h

theorem untiltHom_smul' (σ : baseGaloisGroup p) (a : TiltIntegers p) :
    untiltHom p (σ • a) = galoisRingEquivCp p σ (untiltHom p a) := by
  rw [untiltHom_apply, untiltHom_apply, tiltIntegers_smul_def, galoisHomTiltIntegers, untilt_natural,
    unitBallEndOfIsometry_apply]

theorem untiltHom_smul (σ : baseGaloisGroup p) (a : TiltIntegers p) : untiltHom p (σ • a) = σ • untiltHom p a := by
  rw [untiltHom_smul', galoisRingEquivCp_apply]

theorem tiltIntegers_smul_ne_zero (σ : baseGaloisGroup p) {s : TiltIntegers p} (hs : s ≠ 0) : σ • s ≠ 0 := by
  rwa [Ne, smul_eq_zero_iff_eq]

theorem tiltFieldSharp_smul (σ : baseGaloisGroup p) (x : TiltField p) : tiltFieldSharp p (σ • x) = σ • tiltFieldSharp p x := by
  obtain ⟨a, s, hs, rfl⟩ := tiltField_exists_eq_div x
  rw [smul_div₀', smul_tiltIntegers_to_tiltField, smul_tiltIntegers_to_tiltField, tiltFieldSharp_div _ _ (tiltIntegers_smul_ne_zero σ hs),
    tiltFieldSharp_div _ _ hs, untiltHom_smul', untiltHom_smul', ← map_div₀, galoisRingEquivCp_apply]

theorem tiltField_norm_galois_smul (σ : baseGaloisGroup p) (x : TiltField p) : ‖σ • x‖ = ‖x‖ := by
  rw [tiltField_norm_def, tiltField_norm_def, tiltFieldSharp_smul]
  exact norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) _

theorem cont_ι (a : TiltIntegers p) : Continuous fun σ : baseGaloisGroup p => tiltIntegersInclusion p (σ • a) := by
  rw [continuous_iff_continuousAt]; intro σ0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_norm_prime_pow_prime_pow_lt p ε hε
  have hc : Continuous fun σ : baseGaloisGroup p => σ • ((untiltFrobRoot n a : unitBallSubring ℂ_[p]) : ℂ_[p]) :=
    (continuous_padicAbsGalois_orbit _).comp continuous_subtype_val
  have h1 := Metric.tendsto_nhds.mp (hc.tendsto σ0) _ (padicComplex_norm_prime_pos p)
  filter_upwards [h1] with σ hσ
  rw [dist_eq_norm, ← map_sub, tiltField_norm_eq_norm_untiltHom]
  refine lt_of_le_of_lt ?_ hn
  rw [← tiltIntegers_coeff_eq_zero_iff, map_sub, sub_eq_zero, tiltIntegers_smul_def, tiltIntegers_smul_def,
    galoisHomTiltIntegers_coeff σ a n _ (untiltFrobRoot_mk n a).symm,
    galoisHomTiltIntegers_coeff σ0 a n _ (untiltFrobRoot_mk n a).symm, ← sub_eq_zero, ← map_sub, unitBallSubring_mk_eq_zero_iff_norm_le]
  rw [dist_eq_norm] at hσ
  simpa [unitBallEndOfIsometry_apply, galoisRingEquivCp_apply] using hσ.le

theorem tiltField_continuous_orbit (x : TiltField p) : Continuous fun σ : baseGaloisGroup p => σ • x := by
  obtain ⟨a, s, hs, rfl⟩ := tiltField_exists_eq_div x
  have : (fun σ : baseGaloisGroup p => σ • (tiltIntegersInclusion p a / tiltIntegersInclusion p s)) =
      fun σ => tiltIntegersInclusion p (σ • a) / tiltIntegersInclusion p (σ • s) := by
    funext σ; rw [smul_div₀', smul_tiltIntegers_to_tiltField, smul_tiltIntegers_to_tiltField]
  rw [this]
  exact (cont_ι a).div (cont_ι s)
    (fun σ => tiltIntegersInclusion_ne_zero (tiltIntegers_smul_ne_zero σ hs))

end

end AbsoluteGrothendieck.SenDataFromTilt.T1
