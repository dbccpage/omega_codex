import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.IteratedSubstitution
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct

namespace ArtinGaloisProofs.PointPowerSeriesRing

section abstract
variable {R0 : Type} [CommRing R0] (p : ℕ) {d : ℕ} (t : ℕ) (y : Fin d → R0)

def beta : MvPolynomial (Fin d) R0 →+* Localization.Away (p : R0) :=
  MvPolynomial.eval₂Hom (algebraMap R0 _)
    (fun i => algebraMap R0 _ (y i ^ t) * IsLocalization.Away.invSelf (p : R0))

theorem p_invSelf : ((p : ℕ) : Localization.Away (p : R0)) * IsLocalization.Away.invSelf (p : R0) = 1 := by
  have := IsLocalization.Away.mul_invSelf (p : R0) (S := Localization.Away (p : R0))
  rwa [map_natCast] at this

theorem beta_gen (i : Fin d) : beta p t y (MvPolynomial.C (y i) ^ t - (p : MvPolynomial (Fin d) R0) * MvPolynomial.X i) = 0 := by
  simp only [beta, map_sub, map_pow, map_mul, map_natCast, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  linear_combination (-(algebraMap R0 (Localization.Away (p : R0)) (y i) ^ t)) * p_invSelf (R0 := R0) p

theorem flat_abstract [IsNoetherianRing R0] {A : Type} [CommRing A] (Φ : MvPowerSeries (Fin d) R0 →+* A)
    (hsurj : Function.Surjective Φ)
    (hker : ∀ F, Φ F = 0 → F ∈ Ideal.span (Set.range fun i => C (y i) ^ t - (p : MvPowerSeries (Fin d) R0) * X i))
    (hrel : ∀ i, (p : A) * Φ (X i) = Φ (C (y i)) ^ t)
    (htf : ∀ (m : ℕ) (a : A), (p : A) ^ m * a = 0 → a = 0) :
    ((algebraMap A (Localization.Away (p : A))).comp (Φ.comp C)).Flat := by
  letI : Algebra (MvPolynomial (Fin d) R0) (Localization.Away (p : R0)) := (beta p t y).toAlgebra
  haveI hflat : Module.Flat (MvPolynomial (Fin d) R0) (MvPowerSeries (Fin d) R0) :=
    Module.Flat.of_linearEquiv (toAdicCompletionAlgEquiv (Fin d) R0).toLinearEquiv
  let g : R0 →+* Localization.Away (p : A) := (algebraMap A _).comp (Φ.comp C)
  have hgp : g p = algebraMap A (Localization.Away (p : A)) p := by simp [g]
  have hg : IsUnit (g p) := by rw [hgp]; exact IsLocalization.Away.algebraMap_isUnit _
  let ℓ : Localization.Away (p : R0) →+* Localization.Away (p : A) := IsLocalization.Away.lift (p : R0) hg
  have hinv : ℓ (IsLocalization.Away.invSelf (p : R0)) * algebraMap A _ p = 1 := by
    have := congrArg ℓ (IsLocalization.Away.mul_invSelf (p : R0) (S := Localization.Away (p : R0)))
    rw [map_mul, IsLocalization.Away.lift_eq, map_one, hgp] at this
    rw [mul_comm]; exact this
  letI : Algebra (MvPolynomial (Fin d) R0) (Localization.Away (p : A)) := (ℓ.comp (beta p t y)).toAlgebra
  let fC : Localization.Away (p : R0) →ₐ[MvPolynomial (Fin d) R0] Localization.Away (p : A) :=
    { ℓ with commutes' := fun _ => rfl }
  have hcomm : ∀ P : MvPolynomial (Fin d) R0,
      (algebraMap A _) (Φ (algebraMap (MvPolynomial (Fin d) R0) (MvPowerSeries (Fin d) R0) P)) =
        ℓ (beta p t y P) := by
    intro P
    have e : ((algebraMap A (Localization.Away (p : A))).comp Φ).comp
        (algebraMap (MvPolynomial (Fin d) R0) (MvPowerSeries (Fin d) R0)) = ℓ.comp (beta p t y) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp only [RingHom.comp_apply, beta, MvPolynomial.eval₂Hom_C]
        rw [IsLocalization.Away.lift_eq]
        show (algebraMap A _) (Φ ((MvPolynomial.C r : MvPolynomial (Fin d) R0) : MvPowerSeries (Fin d) R0)) = _
        rw [MvPolynomial.coe_C]
        rfl
      · simp only [RingHom.comp_apply, beta, MvPolynomial.eval₂Hom_X', map_mul]
        rw [IsLocalization.Away.lift_eq]
        have h1 : algebraMap (MvPolynomial (Fin d) R0) (MvPowerSeries (Fin d) R0) (MvPolynomial.X i) = X i :=
          MvPolynomial.coe_X i
        rw [h1]
        simp only [g, RingHom.comp_apply, map_pow]
        rw [← map_pow (algebraMap A _), ← hrel, map_mul]
        linear_combination (-(algebraMap A (Localization.Away (p : A)) (Φ (X i)))) * hinv
    exact RingHom.congr_fun e P
  let gH : MvPowerSeries (Fin d) R0 →ₐ[MvPolynomial (Fin d) R0] Localization.Away (p : A) :=
    { (algebraMap A _).comp Φ with commutes' := hcomm }
  let ε := Algebra.TensorProduct.lift fC gH (fun _ _ => Commute.all _ _)
  have htm : ∀ (c : Localization.Away (p : R0)) (r : R0) (F : MvPowerSeries (Fin d) R0),
      (algebraMap R0 _ r * c) ⊗ₜ[MvPolynomial (Fin d) R0] F = c ⊗ₜ (C r * F) := by
    intro c r F
    have h1 : algebraMap R0 (Localization.Away (p : R0)) r * c =
        (MvPolynomial.C r : MvPolynomial (Fin d) R0) • c := by
      rw [Algebra.smul_def]
      show _ = beta p t y (MvPolynomial.C r) * c
      simp [beta]
    have h2 : C r * F = (MvPolynomial.C r : MvPolynomial (Fin d) R0) • F := by
      rw [Algebra.smul_def]
      show _ = ((MvPolynomial.C r : MvPolynomial (Fin d) R0) : MvPowerSeries (Fin d) R0) * F
      rw [MvPolynomial.coe_C]
    rw [h1, h2, TensorProduct.smul_tmul]
  have hpow : ∀ n m : ℕ, algebraMap R0 (Localization.Away (p : R0)) ((p : R0) ^ m) *
      IsLocalization.Away.invSelf (p : R0) ^ (n + m) = IsLocalization.Away.invSelf (p : R0) ^ n := by
    intro n m
    rw [map_pow, pow_add, mul_comm (IsLocalization.Away.invSelf (p : R0) ^ n), ← mul_assoc, ← mul_pow,
      IsLocalization.Away.mul_invSelf, one_pow, one_mul]
  have hrep : ∀ x : Localization.Away (p : R0) ⊗[MvPolynomial (Fin d) R0] MvPowerSeries (Fin d) R0,
      ∃ (n : ℕ) (F : MvPowerSeries (Fin d) R0), x = (IsLocalization.Away.invSelf (p : R0) ^ n) ⊗ₜ F := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by rw [tmul_zero]⟩
    | tmul c F =>
      obtain ⟨r, n, hc⟩ : ∃ (r : R0) (n : ℕ),
          c = algebraMap R0 _ r * IsLocalization.Away.invSelf (p : R0) ^ n := by
        obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers (p : R0)) c
        obtain ⟨n, hn⟩ := s.2
        refine ⟨r, n, ?_⟩
        have e : c = c * (algebraMap R0 (Localization.Away (p : R0)) (p : R0) *
            IsLocalization.Away.invSelf (p : R0)) ^ n := by
          rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
        simp only at hn hrs
        rw [e, mul_pow, ← mul_assoc, ← map_pow, hn, hrs]
      refine ⟨n, C r * F, ?_⟩
      rw [hc, htm]
    | add x z hx hz =>
      obtain ⟨n, F, rfl⟩ := hx
      obtain ⟨m, G, rfl⟩ := hz
      refine ⟨n + m, C ((p : R0) ^ m) * F + C ((p : R0) ^ n) * G, ?_⟩
      rw [tmul_add, ← htm, ← htm, hpow n m, add_comm n m, hpow m n]
  have hI : ∀ F ∈ Ideal.span (Set.range fun i => C (y i) ^ t - (p : MvPowerSeries (Fin d) R0) * X i),
      ∀ (c : Localization.Away (p : R0)) (G : MvPowerSeries (Fin d) R0),
        c ⊗ₜ[MvPolynomial (Fin d) R0] (G * F) = 0 := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro c G
      have e : G * (C (y i) ^ t - (p : MvPowerSeries (Fin d) R0) * X i) =
          (MvPolynomial.C (y i) ^ t - (p : MvPolynomial (Fin d) R0) * MvPolynomial.X i) • G := by
        rw [Algebra.smul_def, map_sub, map_mul, map_pow, map_natCast]
        have h1 : algebraMap (MvPolynomial (Fin d) R0) (MvPowerSeries (Fin d) R0) (MvPolynomial.C (y i)) =
          C (y i) := MvPolynomial.coe_C _
        have h2 : algebraMap (MvPolynomial (Fin d) R0) (MvPowerSeries (Fin d) R0) (MvPolynomial.X i) =
          X i := MvPolynomial.coe_X i
        rw [h1, h2]
        ring
      rw [e, ← TensorProduct.smul_tmul, Algebra.smul_def]
      show (beta p t y _ * c) ⊗ₜ G = 0
      rw [beta_gen, zero_mul, zero_tmul]
    | zero => intro c G; rw [mul_zero, tmul_zero]
    | add x z _ _ hx hz => intro c G; rw [mul_add, tmul_add, hx, hz, add_zero]
    | smul a x _ hx => intro c G; rw [smul_eq_mul, ← mul_assoc, hx]
  have hε : ∀ c F, ε (c ⊗ₜ F) = ℓ c * algebraMap A _ (Φ F) := fun c F =>
    Algebra.TensorProduct.lift_tmul _ _ _ c F
  have hunit : IsUnit (ℓ (IsLocalization.Away.invSelf (p : R0))) := ⟨⟨_, _, hinv, by rw [mul_comm]; exact hinv⟩, rfl⟩
  have hbij : Function.Bijective ε := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨n, F, rfl⟩ := hrep x
      rw [hε, map_pow] at hx
      have h1 : algebraMap A (Localization.Away (p : A)) (Φ F) = 0 := (hunit.pow n).mul_right_eq_zero.1 hx
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : A)) _ _).1 h1
      have h2 : Φ F = 0 := htf k _ hk
      simpa using hI F (hker F h2) (IsLocalization.Away.invSelf (p : R0) ^ n : Localization.Away (p : R0)) 1
    · intro l
      obtain ⟨⟨a, s⟩, hl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (p : A)) l
      obtain ⟨n, hn⟩ := s.2
      rw [← hl]
      simp only at hn ⊢
      obtain ⟨F, rfl⟩ := hsurj a
      refine ⟨(IsLocalization.Away.invSelf (p : R0) ^ n : Localization.Away (p : R0)) ⊗ₜ F, ?_⟩
      rw [hε, map_pow, IsLocalization.eq_mk'_iff_mul_eq, ← hn, map_pow, mul_right_comm, ← mul_pow, hinv,
        one_pow, one_mul]
  have hcomp : (algebraMap A (Localization.Away (p : A))).comp (Φ.comp C) =
      (((ε : _ →+* Localization.Away (p : A)).comp (algebraMap (Localization.Away (p : R0))
        (Localization.Away (p : R0) ⊗[MvPolynomial (Fin d) R0] MvPowerSeries (Fin d) R0))).comp
        (algebraMap R0 (Localization.Away (p : R0)))) := by
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    change _ = ε (_ ⊗ₜ 1)
    rw [hε, map_one, map_one, mul_one, IsLocalization.Away.lift_eq]
    rfl
  rw [hcomp]
  refine RingHom.Flat.comp (RingHom.Flat.holdsForLocalizationAway _ (p : R0))
    (RingHom.Flat.comp (RingHom.flat_algebraMap_iff.2 inferInstance) (RingHom.Flat.of_bijective hbij))

end abstract
end ArtinGaloisProofs.PointPowerSeriesRing
