import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.OperatorExtensionKey
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem cpt_jFin_ne (v w : RamanujanSelberg.Pl k) (hwv : w ≠ v) (y : GL (Fin r) (w.adicCompletion k)) :
    cpt v (RamanujanSelberg.finitePlaceEmbedding w y : RamanujanSelberg.G k r) = 1 := by
  apply Units.ext
  show (RamanujanSelberg.finitePlaceEmbedding w y : RamanujanSelberg.G k r).val.map (evW v) = 1
  exact jFin_map w y (evW v) (fun x => RestrictedProduct.single_eq_of_ne' (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) x hwv)

theorem hecke_eq (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) (u : RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.hecke v g u = fun x => ∑ c ∈ (orbit_finite v g).toFinset, u (x * RamanujanSelberg.finitePlaceEmbedding v c.out) :=
  funext fun x => finsum_mem_eq_finite_toFinset_sum _ (orbit_finite v g)

theorem hecke_l2 (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (v : RamanujanSelberg.Pl k) (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k))
    (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u) : Z.L2 Sg (RamanujanSelberg.hecke v g u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hecke_eq]
    exact continuous_finset_sum _ (fun c _ => hu.1.comp (continuous_mul_right _))
  · intro γ x
    rw [hecke_eq]
    exact Finset.sum_congr rfl (fun c _ => by rw [mul_assoc, hu.2.1])
  · intro w hw y hy x
    by_cases hwv : w = v
    · subst hwv
      unfold RamanujanSelberg.hecke
      exact perm_sum w g u (hu.2.2.1 w hw) y hy x
    · rw [hecke_eq]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [mul_assoc, ← localEmbedding_commute_of_component_eq_one v c.out _ (cpt_jFin_ne v w hwv y), ← mul_assoc, hu.2.2.1 w hw y hy]
  · rw [hecke_eq]
    exact memLp_finsetSum _ (fun c _ => memLp_mul_right Z u hu.1 hu.2.1 hu.2.2.2 _)

theorem hecke_bound (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k))
    (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u) :
    eLpNorm (RamanujanSelberg.hecke v g u) 2 (Z.μ.restrict Z.D) ≤
      ENNReal.ofReal ((orbit_finite v g).toFinset.card : ℝ) * eLpNorm u 2 (Z.μ.restrict Z.D) := by
  rw [hecke_eq, ← Finset.sum_fn]
  refine (CompatibilityTheory.MeasureTheory.eLpNorm_sum_le (fun c _ => (hu.1.comp (continuous_mul_const _)).aestronglyMeasurable) (by norm_num)).trans ?_
  refine (le_of_eq (Finset.sum_congr rfl (fun c _ => eLpNorm_mul_right Z u hu.2.1 (RamanujanSelberg.finitePlaceEmbedding v c.out)))).trans
    (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]

theorem heckeBoundedOnSphericalL2_holds : ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements.HeckeBoundedOnSphericalL2 := by
  intro hSat hSp hK hA k _ _ _ r Z hr Sg v hv g
  obtain ⟨T, hT⟩ := ext_op Z Sg (RamanujanSelberg.hecke v g) (hecke_l2 Z Sg v hv g)
    (fun u u' _ _ => by rw [hecke_eq, hecke_eq, hecke_eq]; funext x; simp [Finset.sum_add_distrib])
    (fun a u _ => by rw [hecke_eq, hecke_eq]; funext x; simp [Finset.mul_sum])
    _ (Nat.cast_nonneg _) (fun u hu => hecke_bound Z Sg v g u hu)
  exact ⟨T, fun u hu => ⟨hecke_l2 Z Sg v hv g u hu, hT u hu⟩⟩

end ArtinGaloisProofs.ClosedSpanOperatorsKey
