import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.FlatnessCriterion
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {d : ℕ}

set_option maxHeartbeats 800000 in
theorem flat_part (fd : FiniteDimensional ℚ_[p] E) {t : ℕ} (ht : 1 ≤ t) {A₀ A : CompleteNoetherianLocalAlgebra E}
    {ι₀ : A₀.R →+* MvPowerSeries (Fin d) E} {ι : A.R →+* MvPowerSeries (Fin d) E}
    (h₀ : ArtinGalois.DeformationLinkStatements.IsPt E d 0 A₀ ι₀) (h : ArtinGalois.DeformationLinkStatements.IsPt E d t A ι) (j : A₀.R →ₐ[OE E] A.R)
    (hj : ∀ a, ι (j a) = ι₀ a) :
    ((algebraMap A.R (Localization.Away (p : A.R))).comp (j : A₀.R →+* A.R)).Flat := by
  have ht' : 0 < t := ht
  have := noethO fd
  obtain ⟨Φ, hΦ⟩ := exists_ringHom_lift_of_mem_range₂ ι h.inj (iteratedSubstitution fd ht') fun F => by
    refine (h.rng _).2 ((range_psi E t ht' _).1 ⟨kk fd F, rfl⟩)
  have hsurj : Function.Surjective Φ := fun a => by
    obtain ⟨g, hg⟩ := (range_psi E t ht' _).2 ((h.rng _).1 ⟨a, rfl⟩)
    exact ⟨th fd g, h.inj ((hΦ _).trans ((iteratedSubstitution_toIterated fd ht' g).trans hg))⟩
  have hker : ∀ F, Φ F = 0 → F ∈ Ideal.span (Set.range fun i : Fin d =>
      C (X i) ^ t - (p : MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E))) * X i) := fun F hF =>
    ker_le_Ih fd ht' (by rw [← hΦ, hF, map_zero])
  have hrel : ∀ i, (p : A.R) * Φ (X i) = Φ (C (X i)) ^ t := fun i => h.inj (by
    rw [map_mul, map_natCast, hΦ, map_pow, hΦ, iteratedSubstitution_X, iteratedSubstitution_C, map_X, smul_eq_C_mul, ← mul_assoc,
      p_C_inv, one_mul])
  have htf : ∀ (m : ℕ) (a : A.R), (p : A.R) ^ m * a = 0 → a = 0 := fun m a ha => h.inj (by
    have h1 := congrArg ι ha
    rw [map_mul, map_pow, map_natCast, map_zero, ← map_natCast (C (σ := Fin d) (R := E)), ← map_pow] at h1
    rw [map_zero]
    refine MvPowerSeries.ext fun e => ?_
    have h2 := congrArg (coeff e) h1
    rw [coeff_C_mul, map_zero] at h2
    rw [map_zero]
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (p_ne E)))
  have hflat := flat_abstract p t (fun i => (X i : MvPowerSeries (Fin d) (OE E))) Φ hsurj hker hrel htf
  obtain ⟨f0, g0, hf0, hg0, hgf0, hfg0⟩ := iso_of_pt h₀ (isPt_zero E fd (d := d))
  let F0 : A₀.R →+* MvPowerSeries (Fin d) (OE E) := f0.toRingHom
  have hjF : (j : A₀.R →+* A.R) = (Φ.comp C).comp F0 := RingHom.ext fun a => h.inj
    (show ι (j a) = ι (Φ (C (F0 a))) from (hj a).trans ((hf0 a).symm.trans
      ((iteratedSubstitution_C fd ht' (F0 a)).symm.trans (hΦ _).symm)))
  rw [hjF, ← RingHom.comp_assoc]
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective
    ⟨fun a b hab => by rw [← hgf0 a, ← hgf0 b]; exact congrArg g0 hab,
     fun b => ⟨g0 b, hfg0 b⟩⟩) hflat

end ArtinGaloisProofs.PointPowerSeriesRing
