import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.LocalFamily
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.DoubleCosetSum
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShintaniRecursion
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph

variable {k : Type} [Field k] [NumberField k]

theorem localHecke_eq_sum_reps₂ (w : RamanujanSelberg.Pl k) {N : ℕ} (F : GL (Fin N) (w.adicCompletion k) → ℂ)
    (hF : ∀ c ∈ RamanujanSelberg.KO w N, ∀ g, F (g * c) = F g) (h : GL (Fin N) (w.adicCompletion k))
    {J : Finset (GL (Fin N) (w.adicCompletion k))} (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w N) h J) (x : GL (Fin N) (w.adicCompletion k)) :
    ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc w h F x = ∑ j ∈ J, F (x * j) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc
  rw [RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (by group : h = 1 * h * 1) hJ, finsum_mem_coe_finset,
    Finset.sum_image (RamanujanSelberg.HeckeCosetSatake.inj_on hJ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨kk, hkk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) j
  rw [hkk, ← mul_assoc, hF _ kk.2]

theorem core {w : RamanujanSelberg.Pl k} {N : ℕ} {ψ' : AddChar (Fv k w) Circle} (hψ : Unram w ψ') {e : Fin N → ℂ}
    (h0 : ∀ i, e i ≠ 0) {f : GL (Fin N) (Fv k w) → ℂ}
    (hK : ∀ c ∈ IntegralGLSubgroup w (Fin N), ∀ g, f (g * c) = f g)
    (hN : ∀ u, UniT u → ∀ g, f (u * g) = ψ' (supA u.val) * f g)
    (hH : ∀ h x, ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc w h f x = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w e h * f x) (μ : Fin N → ℤ) :
    f (tμ N w μ) = f 1 * (δnh w μ * dominantSchur μ e) := by
  refine shintani hψ h0 hK hN (fun T g => ?_) μ
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (v := w) (tμ N w (ind T))
  have hJ' : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w N) (tμ N w (ind T)) J := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ
  have e1 := UnitarySimilitudeShimura.HeckePolynomialTransfer.fib hJ (fun x => f (g * x)) (fun y c hc => by rw [← mul_assoc, hK c hc])
  have e2 := UnitarySimilitudeShimura.HeckePolynomialTransfer.fib hJ (iwasawaSphericalFunction e) (fun y c hc => (isPhi_iwasawaSphericalFunction e).right c hc y)
  rw [(isPhi_iwasawaSphericalFunction e).hecke T] at e2
  have e3 := ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction w e _ hJ
  have e4 := localHecke_eq_sum_reps₂ w f (fun c hc g => hK c (by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hc) g) _ hJ' g
  rw [hH] at e4
  have c0 : (J.card : ℂ) ≠ 0 := by exact_mod_cast ArtinGaloisProofs.a12_satake.card_ne hJ
  apply mul_left_cancel₀ c0
  rw [← e1, ← e4, e3, e2]; ring

end ArtinGaloisProofs.ShintaniRecursion
