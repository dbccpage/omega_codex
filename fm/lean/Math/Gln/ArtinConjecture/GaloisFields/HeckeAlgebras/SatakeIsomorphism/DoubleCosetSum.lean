import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.HeckeEigenvalues
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.UnitaryBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_satake
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph

variable {k : Type} [Field k] [NumberField k] {n : ℕ} (w : RamanujanSelberg.Pl k)

theorem val_zpow (m : ℤ) :
    Valued.v ((SymplecticTransfer.unif w ^ m : (w.adicCompletion k)ˣ) : w.adicCompletion k) = WithZero.exp (-m) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one]

theorem exists_iwasawa_exponent (y : GL (Fin n) (w.adicCompletion k)) : ∃ a, ArtinGalois.AutomorphicAnalyticInputs.InIwasawaCell w y a := by
  obtain ⟨u, μ, kk, hk, hu, rfl⟩ := iwasawa_GL (v := w) y
  refine ⟨μ, u * tμ n w μ, fun i j h => ?_, ?_, fun i => ?_⟩
  · show (u * tμ n w μ).val i j = 0
    have hij : i ≠ j := fun e => by subst e; exact lt_irrefl _ h
    rw [mul_t, hu i j (le_of_lt h), one_apply_ne hij, zero_mul]
  · rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; simpa [mul_assoc] using hk
  · rw [mul_t, hu i i le_rfl, one_apply_eq, one_mul, val_zpow]

theorem sphericalFunction_eq_of_iwasawa (t : Fin n → ℂ) {y : GL (Fin n) (w.adicCompletion k)} {a : Fin n → ℤ} (h : ArtinGalois.AutomorphicAnalyticInputs.InIwasawaCell w y a) :
    iwasawaSphericalFunction (v := w) t y = δnh w a * ∏ i, t i ^ a i := by
  obtain ⟨b, hb, hbk, hv⟩ := h
  have hup : LocalHarmonicAnalysis.Sph.Up b := fun i j hij => hb hij
  obtain ⟨u, μ, s, hu, hs, e, hd⟩ := hup.dec
  have hμ : μ = a := by
    funext i
    have h1 := norm_of_val w (hv i)
    rw [hd i, norm_mul, norm_unif_zpow, diagonal_mem_integralGL_iff.1 hs i, mul_one] at h1
    exact neg_injective (zpow_right_injective₀ (residueCard_pos₃ w) (one_lt_residueCard₇ w).ne' h1)
  subst hμ
  have hk : dg s * (b⁻¹ * y) ∈ IntegralGLSubgroup w (Fin n) := mul_mem hs (by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hbk)
  have : y = u * tμ n w μ * (dg s * (b⁻¹ * y)) := by rw [← mul_assoc, ← e]; group
  rw [this, isPhi_iwasawaSphericalFunction t u μ _ hk hu]

theorem modulusCharacter_half_eq (a : Fin n → ℤ) : ArtinGalois.AutomorphicAnalyticInputs.dl w (1 / 2) a = (δnh w a : ℂ) := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.dl δnh
  congr 1
  rw [← Real.rpow_sum_of_pos (residueCard_pos₃ w), show RamanujanSelberg.q w = qv w from rfl]
  congr 1
  rw [mul_sum]; refine sum_congr rfl fun i _ => by ring

theorem heckeEigenvalue_eq_sum_sphericalFunction (t : Fin n → ℂ) (g : GL (Fin n) (w.adicCompletion k)) {J : Finset (GL (Fin n) (w.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup w (Fin n)) g J) : ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t g = ∑ h ∈ J, iwasawaSphericalFunction (v := w) t h := by
  have hJ' : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w n) g J := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ
  unfold ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂
  rw [RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (by group : g = 1 * g * 1) hJ', finsum_mem_coe_finset,
    Finset.sum_image (RamanujanSelberg.HeckeCosetSatake.inj_on hJ')]
  refine sum_congr rfl fun h _ => ?_
  obtain ⟨kk, hkk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w n) h
  have hI : ArtinGalois.AutomorphicAnalyticInputs.InIwasawaCell w (Quotient.out (h : _ ⧸ RamanujanSelberg.KO w n)) (ArtinGalois.AutomorphicAnalyticInputs.iwasawaExponents w (Quotient.out (h : _ ⧸ RamanujanSelberg.KO w n))) := by
    unfold ArtinGalois.AutomorphicAnalyticInputs.iwasawaExponents; rw [dif_pos (exists_iwasawa_exponent w _)]; exact Classical.choose_spec _
  rw [modulusCharacter_half_eq, ← sphericalFunction_eq_of_iwasawa w t hI, hkk, (isPhi_iwasawaSphericalFunction t).right kk.1 (by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact kk.2) h]

theorem clause1 (φ : RamanujanSelberg.G k n → ℂ) (t : Fin n → ℂ) (g : GL (Fin n) (w.adicCompletion k)) (x : RamanujanSelberg.G k n)
    (hS : RamanujanSelberg.Sat w φ (univ.val.map t)) (ht : ∀ i, t i ≠ 0) :
    RamanujanSelberg.hecke w g φ x = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t g * φ x := by
  obtain ⟨J, hJ⟩ := ex_reps (v := w) g
  rw [hecke_eq hS ht g hJ x, heckeEigenvalue_eq_sum_sphericalFunction w t g hJ]; ring

end ArtinGaloisProofs.a12_satake
