import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.UnramifiedRepresentations
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.DoubleCosetSum
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedSphericalVector
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph

theorem reps_left {H : Type} [Group H] {K : Subgroup H} {g κ : H} (hκ : κ ∈ K) {J : Finset H}
    (h : DefiniteUnitaryGroup.IsReps K g J) : DefiniteUnitaryGroup.IsReps K g (J.image (κ * ·)) := by
  refine ⟨fun j hj => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨u, hu, v, hv, rfl⟩ := h.1 j0 hj0
    exact ⟨κ * u, mul_mem hκ hu, v, hv, by group⟩
  · obtain ⟨j0, ⟨hj0, hm⟩, hu0⟩ := h.2 (κ⁻¹ * u) (mul_mem (inv_mem hκ) hu) v hv
    refine ⟨κ * j0, ⟨Finset.mem_image_of_mem _ hj0, ?_⟩, ?_⟩
    · have e : (κ * j0)⁻¹ * (u * g * v) = j0⁻¹ * (κ⁻¹ * u * g * v) := by group
      rw [e]; exact hm
    · rintro j ⟨hj, hm'⟩
      obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.1 hj
      have e1 : j1 = j0 := hu0 j1 ⟨hj1, by
        have e : j1⁻¹ * (κ⁻¹ * u * g * v) = (κ * j1)⁻¹ * (u * g * v) := by group
        rw [e]; exact hm'⟩
      rw [e1]

section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

theorem sum_left {Φ : GL (Fin n) (Fv F v) → ℂ} (hΦ : ArtinGaloisProofs.a12_satake.IsRightIntegralInvariant₃ Φ) {g κ : GL (Fin n) (Fv F v)}
    (hκ : κ ∈ IntegralGLSubgroup v (Fin n)) {J : Finset (GL (Fin n) (Fv F v))} (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) g J) :
    ∑ h ∈ J, Φ (κ * h) = ∑ h ∈ J, Φ h := by
  have h1 := ArtinGaloisProofs.a12_satake.fib' hΦ (reps_left hκ hJ)
  have h2 := ArtinGaloisProofs.a12_satake.fib' hΦ hJ
  have e : ∑ h ∈ J, Φ (κ * h) =
      ∑ h ∈ @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (κ * ·) J, Φ h := by
    convert (Finset.sum_image (f := Φ) (s := J) (g := (κ * ·)) (fun a _ b _ e => mul_left_cancel e)).symm
  rw [e, h1, h2]
  congr 2
  convert Finset.card_image_of_injective J (mul_right_injective κ)

theorem hecke_sum {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) {g : GL (Fin n) (Fv F v)} {J : Finset (GL (Fin n) (Fv F v))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) g J) (x : GL (Fin n) (Fv F v)) :
    ∑ h ∈ J, iwasawaSphericalFunction y (x * h) = (∑ h ∈ J, iwasawaSphericalFunction y h) * iwasawaSphericalFunction y x := by
  obtain ⟨u, μ, κ, hκ, hu, rfl⟩ := iwasawa_GL x
  have hp : Up (u * tμ n v μ) := fun a b hab => by
    rw [mul_t, hu a b hab.le, one_apply_ne hab.ne', zero_mul]
  have hRK : ArtinGaloisProofs.a12_satake.IsRightIntegralInvariant₃ (iwasawaSphericalFunction (v := v) y) := fun g k hk => (isPhi_iwasawaSphericalFunction y).right k hk g
  rw [Finset.sum_congr rfl fun h _ => by
      rw [show u * tμ n v μ * κ * h = (u * tμ n v μ) * (κ * h) by group, iwasawaSphericalFunction_upper_mul h0 hp],
    ← Finset.mul_sum, sum_left hRK hκ hJ, iwasawaSphericalFunction_upper_mul h0 hp, iwasawaSphericalFunction_of_integral hκ, mul_one, mul_comm]
end loc

variable {k : Type} [Field k] [NumberField k] {N : ℕ} (w : RamanujanSelberg.Pl k)

theorem hk_eq {V : Type} [AddCommGroup V] [Module ℂ V] {e : Fin N → ℂ} (he : ∀ i, e i ≠ 0) (v₀ : V)
    (Λ : (GL (Fin N) (w.adicCompletion k) → V) →ₗ[ℂ] ℂ) (g y : GL (Fin N) (w.adicCompletion k)) :
    ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc w g (fun x => Λ (fun g' => iwasawaSphericalFunction (v := w) e (g' * x) • v₀)) y =
      ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w e g * Λ (fun g' => iwasawaSphericalFunction (v := w) e (g' * y) • v₀) := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (v := w) g
  have hJ' : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w N) g J := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ
  rw [ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction w e g hJ]
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc
  rw [RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (by group : g = 1 * g * 1) hJ', finsum_mem_coe_finset,
    Finset.sum_image (RamanujanSelberg.HeckeCosetSatake.inj_on hJ')]
  have e1 : ∀ h ∈ J, Λ (fun g' => iwasawaSphericalFunction (v := w) e (g' * (y * Quotient.out
      (h : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N))) • v₀) =
      Λ (fun g' => iwasawaSphericalFunction (v := w) e (g' * y * h) • v₀) := by
    intro h _
    obtain ⟨kk, hkk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) h
    rw [hkk]; congr 1; funext g'
    rw [show g' * (y * (h * (kk : GL (Fin N) (w.adicCompletion k)))) = g' * y * h * kk by group,
      (isPhi_iwasawaSphericalFunction e).right kk.1 (by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact kk.2)]
  have e2 : (∑ h ∈ J, iwasawaSphericalFunction (v := w) e h) * Λ (fun g' => iwasawaSphericalFunction (v := w) e (g' * y) • v₀) =
      Λ ((∑ h ∈ J, iwasawaSphericalFunction (v := w) e h) • fun g' => iwasawaSphericalFunction (v := w) e (g' * y) • v₀) := by
    rw [map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl e1, ← map_sum, e2]
  congr 1; funext g'
  rw [Finset.sum_apply, Pi.smul_apply, smul_smul, ← hecke_sum he hJ (g' * y), Finset.sum_smul]

end ArtinGaloisProofs.UnramifiedSphericalVector
