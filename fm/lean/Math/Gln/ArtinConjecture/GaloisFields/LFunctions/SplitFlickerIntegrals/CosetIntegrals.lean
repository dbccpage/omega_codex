import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.UnipotentChart
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.HaarIntegral
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
import Mathlib.MeasureTheory.Group.Convolution
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceFold
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace LocalHarmonicAnalysis.MirabolicRankinSelberg
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev μN (x : LocalCorrespondence.LF) (n : ℕ) : Measure (GL (Fin n) (Fv x.F x.v)) := LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n x.v

theorem unipotentQuotientIntegral_eq_of_integrable {f : x.G n → ℂ} (h : Integrable f (μN x n)) : AutomorphicRepresentationsGL.intN (v := x.v) f = ∫ g, f g ∂μN x n := by
  have h1 := h.1
  unfold μN LocalHarmonicAnalysis.MirabolicRankinSelberg.mN at h h1 ⊢
  rw [integral_sum_measure h]
  refine tsum_congr fun μ => ?_
  have hc : ((δnh x.v μ ^ 2)⁻¹).toNNReal ≠ 0 := by
    have : 0 < (δnh x.v μ ^ 2)⁻¹ := inv_pos.2 (pow_pos (ArtinGaloisProofs.SupercuspidalFixedPlace.dpos x.v μ) 2)
    exact (Real.toNNReal_pos.2 this).ne'
  have hm := (h.mono_measure (Measure.le_sum _ μ)).1
  rw [integral_smul_nnreal_measure, integral_map (LocalHarmonicAnalysis.MirabolicRankinSelberg.mt μ).aemeasurable (hm.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 hc))),
    NNReal.smul_def, Real.coe_toNNReal _ (by positivity), Complex.real_smul]

theorem unipotentQuotientIntegral_congr_ae {f g : x.G n → ℂ} (h : f =ᵐ[μN x n] g) (hg : Integrable g (μN x n)) :
    AutomorphicRepresentationsGL.intN (v := x.v) f = ∫ a, g a ∂μN x n := by
  rw [unipotentQuotientIntegral_eq_of_integrable (hg.congr h.symm), integral_congr_ae h]

theorem exists_map_unitriangular_mul_eq_smul_haar (D : LocalCorrespondence.Ms x) (n : ℕ) : ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧
    ((Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx).prod (μN x n)).map (fun p => uM p.1 * p.2) = κ • hG x n := by
  have := D.haar
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  have := locallyCompactSpace_closed_subgroup (H := UpperUnipotentGroup n x.v) isClosed_unitriangularGroup
  have := secondCountable_subgroup (UpperUnipotentGroup n x.v)
  obtain ⟨c, c0, c1, hc⟩ := LocalHarmonicAnalysis.RankinSelbergGammaFactors.pr_haar_hN_comp_mN (n := n) (v := x.v)
  obtain ⟨cn, cn0, hn⟩ := nu_eq D (haarAny (UpperUnipotentGroup n x.v))
  refine ⟨(c * (cn : ℝ≥0∞))⁻¹, ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top c1 ENNReal.coe_ne_top),
    ENNReal.inv_ne_top.2 (mul_ne_zero c0 (by exact_mod_cast cn0)), ?_⟩
  have hu : Measurable fun b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K => uM b :=
    (continuous_subtype_val.comp (continuous_uM_subtype_NU (x := x) (n := n))).measurable
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_smul_measure, show hG x n = c • (LocalHarmonicAnalysis.RankinSelbergGammaFactors.hN n x.v ∗ₘ mN n x.v) from hc, lintegral_smul_measure, Measure.lintegral_mconv hφ, LocalHarmonicAnalysis.RankinSelbergGammaFactors.hN,
    lintegral_map (by fun_prop) measurable_subtype_coe, hn, lintegral_smul_measure,
    lintegral_map (by fun_prop) (continuous_uM_subtype_NU (x := x) (n := n)).measurable,
    lintegral_map hφ (show Measurable fun p : (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) × x.G n => uM p.1 * p.2 from (hu.comp measurable_fst).mul measurable_snd),
    lintegral_prod (fun p : (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) × x.G n => φ (uM p.1 * p.2))
      (show Measurable fun p : (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) × x.G n => φ (uM p.1 * p.2) from hφ.comp ((hu.comp measurable_fst).mul measurable_snd)).aemeasurable]
  simp only [smul_eq_mul, ENNReal.smul_def]
  rw [← mul_assoc c, ← mul_assoc, ENNReal.inv_mul_cancel (mul_ne_zero c0 (by exact_mod_cast cn0))
    (ENNReal.mul_ne_top c1 ENNReal.coe_ne_top), one_mul]

theorem fold (D : LocalCorrespondence.Ms x) (n : ℕ) : ∃ κ : ℂ, ∀ G : x.G n × x.G n → ℂ, Continuous G →
    Integrable G ((hG x n).prod (μN x n)) →
    AutomorphicRepresentationsGL.intN (v := x.v) (fun a₁ => AutomorphicRepresentationsGL.intN (v := x.v) fun a₂ =>
        ∫ b, G (uM b * a₁, a₂) ∂Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx) =
      κ * ∫ a₂, ∫ c, G (c, a₂) ∂hG x n ∂μN x n := by
  have := D.haar
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  obtain ⟨κ, -, κ1, hκ⟩ := exists_map_unitriangular_mul_eq_smul_haar D n
  refine ⟨(κ.toReal : ℂ), fun G hG' hI => ?_⟩
  set P := Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx with hP
  set μ := μN x n with hμ
  let T : x.G n × (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) × x.G n → x.G n × x.G n := fun p => (uM p.2.1 * p.1, p.2.2)
  have hu : Measurable fun b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K => uM b :=
    (continuous_subtype_val.comp (continuous_uM_subtype_NU (x := x) (n := n))).measurable
  have mT : Measurable T :=
    ((hu.comp (measurable_fst.comp measurable_snd)).mul measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hT : (μ.prod (P.prod μ)).map T = (κ • hG x n).prod μ := by
    have m0 : Measurable fun p : (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) × x.G n => uM p.1 * p.2 := (hu.comp measurable_fst).mul measurable_snd
    have hs : (μ.prod P).map (fun p => uM p.2 * p.1) = κ • hG x n := by
      rw [← hκ, ← Measure.prod_swap (μ := μ) (ν := P), Measure.map_map m0 measurable_swap]
      rfl
    rw [← hs, ← (measurePreserving_prodAssoc μ P μ).map_eq, Measure.map_map mT MeasurableEquiv.prodAssoc.measurable]
    refine Eq.trans ?_ (Measure.map_prod_map _ _ (m0.comp measurable_swap) measurable_id).symm |>.trans (by rw [Measure.map_id]; rfl)
    rfl
  have hI' : Integrable G ((μ.prod (P.prod μ)).map T) := by
    rw [hT, Measure.prod_smul_left]
    exact hI.smul_measure κ1
  have hi : Integrable (fun p => G (T p)) (μ.prod (P.prod μ)) := hI'.comp_measurable mT
  have h1 : ∀ᵐ a₁ ∂μ, AutomorphicRepresentationsGL.intN (v := x.v) (fun a₂ => ∫ b, G (uM b * a₁, a₂) ∂P) =
      ∫ p, G (T (a₁, p)) ∂P.prod μ := by
    filter_upwards [hi.prod_right_ae] with a₁ ha
    rw [unipotentQuotientIntegral_eq_of_integrable (f := fun a₂ => ∫ b, G (uM b * a₁, a₂) ∂P) ha.swap.integral_prod_left, integral_prod_symm _ ha]
  rw [unipotentQuotientIntegral_congr_ae h1 hi.integral_prod_left, ← integral_prod _ hi, ← integral_map mT.aemeasurable
    hG'.aestronglyMeasurable, hT, Measure.prod_smul_left, integral_smul_measure, Complex.real_smul,
    integral_prod_symm _ hI]

theorem integrable_and_integral_comp_invTranspose (f : x.G n → ℂ) (hf : Continuous f) (hN : ∀ u, UniT u → ∀ g, f (u * g) = f g) :
    (Integrable f (μN x n) → Integrable (fun g => f (Jn n _ * invTranspose g)) (μN x n)) ∧
      ∫ g, f (Jn n _ * invTranspose g) ∂μN x n = ∫ g, f g ∂μN x n := by
  have e : (fun g : x.G n => f (Jn n _ * invTranspose g)) = fun g => (fun y => f (y * Jn n _)) (starGL g) :=
    funext fun g => by rw [LocalHarmonicAnalysis.Ja.antidiagonal_mul_inverseTranspose]
  have cf : Continuous fun y : x.G n => f (y * Jn n _) := hf.comp (continuous_mul_const _)
  refine ⟨fun h => ?_, ?_⟩
  · rw [e]
    refine Integrable.comp_measurable (g := fun y : x.G n => f (y * Jn n _)) ?_ continuous_starGL.measurable
    rw [LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.map_starGL_mN]
    refine ⟨cf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_mN_mul_right (f := fun y => ‖f y‖ₑ) hf.measurable.enorm (fun u hu g => by simp only [hN u hu]) (Jn n _)]
    exact h.2
  · rw [e, ← integral_map continuous_starGL.measurable.aemeasurable cf.aestronglyMeasurable, LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.map_starGL_mN]
    exact int_inv hf hN (Jn n _)

end ArtinGaloisProofs.SplitPlaceFold
