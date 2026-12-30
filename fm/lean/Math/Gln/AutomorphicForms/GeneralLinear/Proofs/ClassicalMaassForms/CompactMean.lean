import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformInfinitePlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.Coefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimePowerMeans.HeckeOrbits
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.ProductDichotomy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactMeanAtInfinitePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SphericalVectors GeneralLinearForms.ClassicalMaassForms

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_cusp → SymmetricFunctions.St_cos → ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → JacquetFunctionals.St_k2 → SphericalVectors.CompactWeightProperties → SphericalVectors.ArchimedeanWeightedMeanProperties → ClassicalMaassForms.CompactMeanOfCuspForm := by
  intro _ hc hcu hcos _ hs hsa _ hb hmn k _ _ _ 𝕜 _ ι _ A n ν i M w g₀ hn hν hw hfx hg hZ hL hip
  obtain ⟨C, hC⟩ := hg.bdd
  obtain ⟨mc, mb, mf, mcu, -⟩ := hmn k 𝕜 ι A n ν i hn hν g₀ C hg.cont hC
  obtain ⟨cb, bb, -, hb0⟩ := hb 𝕜 n ν hν
  obtain ⟨hprob, hUK, -⟩ := id hν
  have := (hs k n hn).1
  have cu0 : IsCuspidalFunction₂ g₀ := (hcu k n g₀).1 hg
  obtain ⟨wc, ⟨B, hB⟩, wQ, wZ⟩ := hw
  have cj : Continuous (jA A i : GL (Fin n) 𝕜 → G k n) := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A i
  have comm : ∀ y : G k n, glInfiniteComponent y = 1 → ∀ o, y * jA A i o = jA A i o * y := fun y hy o =>
    (GeneralLinearForms.Proofs₂.TestFunctionConstruction.archEmbedding_mul_comm hc hy (A.infinitePlaceEmbedding₃ i o)).symm
  have tr : ∀ y : G k n, glInfiniteComponent y = 1 → ∀ g, mK ν (jA A i) g₀ (g * y) = ∫ o, bK o * g₀ (g * jA A i o * y) ∂ν := by
    intro y hy g
    unfold mK
    congr 1; funext o
    rw [mul_assoc, comm y hy, ← mul_assoc]
  have hint : ∀ g y : G k n, Integrable (fun o => bK o * g₀ (g * jA A i o * y)) ν := by
    intro g y
    have c1 : Continuous fun o => bK o * g₀ (g * jA A i o * y) :=
      cb.mul (hg.cont.comp ((continuous_const.mul cj).mul continuous_const))
    refine Integrable.of_bound c1.measurable.aestronglyMeasurable (2 * C) (hUK.mono fun o ho => ?_)
    rw [norm_mul]
    exact mul_le_mul (bb o ho).1 (hC _) (norm_nonneg _) (by norm_num)
  have cen : ∀ z : (Ad k)ˣ, ∃ c : ℂ, ∀ g, mK ν (jA A i) g₀ (blockScalarDiagonal n z * g) = c * mK ν (jA A i) g₀ g := by
    intro z
    obtain ⟨c, hc'⟩ := hg.cen z
    refine ⟨c, fun g => ?_⟩
    unfold mK
    rw [← integral_const_mul]
    congr 1; funext o
    rw [mul_assoc, hc']; ring
  let φ : AdelicBoundedContinuous k n := BoundedContinuousFunction.ofNormedAddCommGroup (fun g => conj (g₀ g)) (continuous_conj.comp hg.cont) C
    (fun g => by rw [RCLike.norm_conj]; exact hC g)
  have hφ : ∀ g, φ g = conj (g₀ g) := fun g => rfl
  have wi : Integrable w (mu0 k n) := Integrable.of_bound wc.measurable.aestronglyMeasurable B (Eventually.of_forall hB)
  have sa := (hsa k n w φ hn wc wQ wZ wi (fun γ g h => by rw [hφ, hφ, cu0.1 γ g h]) (fun x g => by rw [hφ, hφ, hZ x g])).1
  let F : G k n → GL (Fin n) 𝕜 → ℂ := fun g o => w g * conj (bK o * g₀ (g * jA A i o))
  have cF : Continuous (Function.uncurry F) :=
    (wc.comp continuous_fst).mul (continuous_conj.comp ((cb.comp continuous_snd).mul
      (hg.cont.comp (continuous_fst.mul (cj.comp continuous_snd)))))
  have hi : Integrable (Function.uncurry F) ((mu0 k n).prod ν) := by
    refine Integrable.of_bound cF.measurable.aestronglyMeasurable (B * (2 * C)) ?_
    have h1 : ∀ᵐ p ∂((mu0 k n).prod ν), IsUnitaryGL p.2 := Measure.quasiMeasurePreserving_snd.ae hUK
    refine h1.mono fun p hp => ?_
    show ‖w p.1 * conj (bK p.2 * g₀ (p.1 * jA A i p.2))‖ ≤ _
    rw [norm_mul, RCLike.norm_conj, norm_mul]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p.1)
    exact mul_le_mul (hB _) (mul_le_mul (bb _ hp).1 (hC _) (norm_nonneg _) (by norm_num)) (by positivity) hB0
  have hipm : ip w (mK ν (jA A i) g₀) = conj (∫ o, bK o ∂ν) * ip w g₀ := by
    calc ip w (mK ν (jA A i) g₀) = ∫ g, ∫ o, F g o ∂ν ∂(mu0 k n) := by
          unfold ip mK
          refine integral_congr_ae (Eventually.of_forall fun g => ?_)
          show w g * conj (∫ o, bK o * g₀ (g * jA A i o) ∂ν) = ∫ o, F g o ∂ν
          rw [← integral_conj, ← integral_const_mul]
      _ = ∫ o, ∫ g, F g o ∂(mu0 k n) ∂ν := integral_integral_swap hi
      _ = ∫ o, conj (bK o) * ip w g₀ ∂ν := by
          refine integral_congr_ae (hUK.mono fun o ho => ?_)
          show ∫ g, F g o ∂(mu0 k n) = conj (bK o) * ip w g₀
          by_cases h0 : bK o = 0
          · simp [F, h0]
          have e := sa (jA A i o)
          unfold ip
          rw [← integral_const_mul]
          have e2 : ∫ g, w g * conj (g₀ g) ∂(mu0 k n) = ∫ g, w g * conj (g₀ (g * jA A i o)) ∂(mu0 k n) := by
            rw [show (∫ g, w g * conj (g₀ g) ∂(mu0 k n)) = ∫ g, w g * φ g ∂(mu0 k n) from rfl, ← e]
            congr 1; funext g
            rw [hfx o ho (fun h => (bb o ho).2 h0 h) g, hφ]
          rw [integral_const_mul, e2, ← integral_const_mul]
          congr 1; funext g
          simp only [F, map_mul]; ring
      _ = _ := by rw [integral_mul_const, integral_conj]
  have ne : mK ν (jA A i) g₀ ≠ 0 := by
    intro h0
    have h1 : ip w (mK ν (jA A i) g₀) = 0 := by rw [h0]; simp [ip]
    rw [hipm] at h1
    exact mul_ne_zero ((map_ne_zero _).2 hb0) hip h1
  refine ⟨(hcu k n _).2 mc (mcu cu0) cen ⟨2 * C, mb⟩ ne, mf, ?_, ?_⟩
  · intro y g hy
    rw [tr y (GeneralLinearForms.Proofs₂.TestFunctionConstruction.archComponent_eq_one_of_near hy)]
    unfold mK
    congr 1; funext o
    rw [hL y _ hy]
  · rintro u b ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro κ hκ g
      rw [tr _ ((hc k n).jF u κ).1]
      unfold mK
      congr 1; funext o
      rw [h2 κ hκ]
    · intro ϖ hϖ r hr g
      have hf := GeneralLinearForms.Proofs₂.PrimePowerHeckeOrbits.orb_fin hcos k u n r ϖ hϖ hr
      unfold hecke
      rw [finsum_mem_eq_finite_toFinset_sum _ hf]
      simp_rw [tr _ ((hc k n).jF u _).1]
      rw [← integral_finsetSum _ (fun h _ => hint g _)]
      unfold mK
      rw [← integral_const_mul]
      congr 1; funext o
      have e := h3 ϖ hϖ r hr (g * jA A i o)
      unfold hecke at e
      rw [finsum_mem_eq_finite_toFinset_sum _ hf] at e
      rw [← Finset.mul_sum, e]; ring

end GeneralLinearForms.Proofs₂.CompactMeanAtInfinitePlace
