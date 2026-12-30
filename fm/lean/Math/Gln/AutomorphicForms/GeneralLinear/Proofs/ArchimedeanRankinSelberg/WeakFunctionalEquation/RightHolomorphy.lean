import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WeakFunctionalEquation.RightDifferentiability
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.ShiftedExponents
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightFiniteness
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Integrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegralHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem main : ArchimedeanWhittaker.St_lam → ArchimedeanWhittaker.St_wf → JacquetFunctionals.St_hs → JacquetFunctionals.St_hint → JacquetFunctionals.St_k2 → JacquetFunctionals.SmoothNormPolynomialGrowth → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → TensorListIdentities → ShiftedKernelsEntire → DualZetaMajorantFarLeft → IntegralHolomorphicUnderMajorant → WhittakerBlockIntegrable → WeakIdentityRightSideInFamily := by
  intro hlam hwf hhs hint hk2 _ _ hkl _ htls hkhol hmjL _ _ 𝕜 _ _ _ μ hμ n r hr ν hν β X W v F k₀ a hX hW hF hFi hk₀ z₀
  have := hμ.1
  have hm1 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  obtain ⟨_, _, hc⟩ := hkl 𝕜 μ hμ.1
  have hlen : (cT β v).length = (tl β X).length := (htls 𝕜 n r β X v 0 hX).2.1
  obtain ⟨kh1, kh2⟩ := hkhol 𝕜 μ hμ.1 0 k₀ (tl β X) (cT β v) hk₀ hlen
  have hWT : ∀ z, IsWhittakerTypeWithGauges (-1) (Wf μ (-1) (auxiliaryItem₄ X (z • v)) (F z)) := fun z => (hwf 𝕜 μ r (-1) hμ hm1 (auxiliaryItem₄ X (z • v))).1 (F z) (hFi z)
  obtain ⟨r₀, B₀, M₀, hW0⟩ := hW.2.2
  obtain ⟨r₁, M₁, K, A, hA⟩ := (hwf 𝕜 μ r (-1) hμ hm1 X).2 ((‖z₀‖ + 1) * ‖v‖)
  choose Bp hBp using fun N => GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity.exists_PBk_on_ball hk2 F hF.1 (K N) z₀
  have hnz : ∀ z ∈ Metric.ball z₀ 1, ‖z‖ ≤ ‖z₀‖ + 1 := fun z hz => by
    have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
    have h2 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
    linarith
  obtain ⟨σ, hσ⟩ := hmjL 𝕜 μ hμ.1 n r hr ν hν r₀ r₁ B₀ (fun N => A N * Bp N) M₀ M₁
  obtain ⟨G, M, hG, hb⟩ := hσ 1 (-σ - 1) (-σ - 1) (by linarith)
  obtain ⟨C, hC⟩ := kh2 (‖z₀‖ + 1) (-σ - 1)
  refine hol hint (hk2 𝕜 r).1.isClosed μ ν hν W (fun z => Wf μ (-1) (auxiliaryItem₄ X (z • v)) (F z)) (fun z t => rightListKernel μ 0 k₀ (tl β (auxiliaryItem₄ X (z • v))) (a * t)) z₀ hW.1
    (fun z => (hWT z).1) (fun z => (hc 0 k₀ hk₀ _).2.1.1.comp (continuous_const_mul a)) ?_ ?_ (fun q => |C| * md a.val ^ (-σ - 1) * G q) (hG.const_mul _) ?_
  · intro x
    have hx := (hhs 𝕜 r F F (fun _ => 0) hF hF (differentiable_const _)).2.2.2.1 x
    exact (hlam 𝕜 μ r (-1) hμ hm1).hol X v (fun z y => F z (y * x)) hx.1 fun z => ⟨hx.2 z, fun y t g hy => by
      simpa only [mul_assoc] using (hFi z).2 y t (g * x) hy⟩
  · intro t
    simp only [(htls 𝕜 n r β X v _ hX).1]
    exact (kh1 (a * t)).2
  · intro z hz q hq
    have hk : ∀ t : 𝕜ˣ, ‖rightListKernel μ 0 k₀ (tl β (auxiliaryItem₄ X (z • v))) (a * t)‖ ≤ |C| * md a.val ^ (-σ - 1) * md t.val ^ (-σ - 1) := fun t => by
      rw [(htls 𝕜 n r β X v z hX).1]
      refine ((hC z (hnz z hz) (a * t)).2).trans ?_
      rw [Units.val_mul, RightTriangularIntegral.modulus_mul_rclike, Real.mul_rpow (RightTriangularIntegral.modulus_nonneg_rclike _) (RightTriangularIntegral.modulus_nonneg_rclike _), mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (Real.rpow_nonneg (RightTriangularIntegral.modulus_nonneg_rclike _) _) (Real.rpow_nonneg (RightTriangularIntegral.modulus_nonneg_rclike _) _))
    refine (T_bound W _ _ _ _ hk q).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (RightTriangularIntegral.modulus_nonneg_rclike _) _))
    have hd : WTd (-1) r₁ (fun N => A N * Bp N) M₁ (Wf μ (-1) (auxiliaryItem₄ X (z • v)) (F z)) := ⟨(hWT z).1, (hWT z).2.1, fun g C' hC' hg =>
      hA (z • v) (by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hnz z hz) (norm_nonneg _)) (F z) (hFi z) Bp (fun N => hBp N z hz) g C' hC' hg⟩
    have := hb W _ ⟨hW.1, hW.2.1, hW0⟩ hd 1 1 1 ((-σ - 1 : ℝ) : ℂ) le_rfl RightTriangularIntegral.bn1 RightTriangularIntegral.bn1 (by simp) (by simp) q hq
    simpa only [mul_one, one_pow, one_mul] using this

end GeneralLinearForms.Proofs₂.IwasawaIntegralHolomorphy
