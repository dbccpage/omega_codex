import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.HaarIntegral
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.IwasawaHaarMeasure
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem sum_int' {I G K U : Type} [Countable I] [MeasurableSpace G]
    [MeasurableSpace K] [MeasurableSpace U] (μ : Measure G) (κ : Measure K) (ν : Measure U) [SFinite κ] [SFinite ν]
    (c : ℝ≥0∞) (c0 : c ≠ 0) (c1 : c ≠ ⊤) (d : I → ℝ) (d0 : ∀ a, 0 < d a) (ρ : I → K × U → G) (mρ : ∀ a, Measurable (ρ a))
    (hc : ∀ φ : G → ℝ≥0∞, Measurable φ →
      ∫⁻ g, φ g ∂μ = c * ∑' a, ENNReal.ofReal (d a) * ∫⁻ k, ∫⁻ u, φ (ρ a (k, u)) ∂ν ∂κ)
    {F : G → ℂ} (hI : Integrable F μ) :
    ∫ g, F g ∂μ = (c.toReal : ℂ) * ∑' a, (d a : ℂ) * ∫ k, ∫ u, F (ρ a (k, u)) ∂ν ∂κ := by
  have E : μ = c • Measure.sum fun a => ENNReal.ofReal (d a) • (κ.prod ν).map (ρ a) := by
    refine Measure.ext fun s hs => ?_
    rw [← lintegral_indicator_one hs, hc _ (measurable_one.indicator hs), Measure.smul_apply, smul_eq_mul,
      Measure.sum_apply _ hs]
    refine congrArg _ (tsum_congr fun a => ?_)
    rw [Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) (mρ a),
      lintegral_prod (fun p => s.indicator 1 (ρ a p)) ((measurable_one.indicator hs).comp (mρ a)).aemeasurable]
  rw [E] at hI
  have hI' := (integrable_smul_measure c0 c1).1 hI
  rw [E, integral_smul_measure, Complex.real_smul, integral_sum_measure hI']
  refine congrArg _ (tsum_congr fun a => ?_)
  have hi := hI'.mono_measure (Measure.le_sum _ a)
  have d' : ENNReal.ofReal (d a) ≠ 0 := (ENNReal.ofReal_pos.2 (d0 a)).ne'
  have hm := (integrable_smul_measure d' ENNReal.ofReal_ne_top).1 hi
  have hi' := hm.comp_measurable (mρ a)
  rw [integral_smul_measure, Complex.real_smul, ENNReal.toReal_ofReal (d0 a).le,
    integral_map (mρ a).aemeasurable hm.aestronglyMeasurable, integral_prod (fun p => F (ρ a p)) hi']

theorem lint (D : LocalCorrespondence.Ms x) (μ : Measure (x.G n)) [μ.IsHaarMeasure] : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    ∀ φ : x.G n → ℝ≥0∞, Measurable φ → ∫⁻ g, φ g ∂μ =
      c * ∑' a, ENNReal.ofReal (δnh x.v a ^ 2)⁻¹ * ∫⁻ k : IntegralGLSubgroup x.v (Fin n),
        ∫⁻ b, φ (uM b * tμ n x.v a * k.1) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx)
        ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ := by
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  have := locallyCompactSpace_closed_subgroup (H := UpperUnipotentGroup n x.v) isClosed_unitriangularGroup
  have := secondCountable_subgroup (UpperUnipotentGroup n x.v)
  obtain ⟨s, s0, hs⟩ := haar_eq_smul μ (haarAny (GL (Fin n) (Fv x.F x.v)))
  obtain ⟨c, c0, c1, hc⟩ := lintegral_iwasawa_decomposition (n := n) x.v (haarAny (UpperUnipotentGroup n x.v))
  obtain ⟨cn, cn0, hn⟩ := nu_eq D (haarAny (UpperUnipotentGroup n x.v))
  refine ⟨(s : ℝ≥0∞) * c * cn, by simp [s0, c0, cn0],
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top c1) ENNReal.coe_ne_top, fun φ hφ => ?_⟩
  have e : ∀ (a : Fin n → ℤ) (k : IntegralGLSubgroup x.v (Fin n)), ∫⁻ u : UpperUnipotentGroup n x.v, φ (u.1 * tμ n x.v a * k.1) ∂haarAny (UpperUnipotentGroup n x.v) =
      (cn : ℝ≥0∞) * ∫⁻ b, φ (uM b * tμ n x.v a * k.1) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx) := by
    intro a k
    rw [hn, lintegral_smul_measure, lintegral_map (f := fun u : UpperUnipotentGroup n x.v => φ (u.1 * tμ n x.v a * k.1))
      (hφ.comp ((measurable_subtype_coe.mul_const _).mul_const _)) (continuous_uM_subtype_NU (x := x) (n := n)).measurable]
    rfl
  rw [hs, lintegral_smul_measure, hc φ hφ]
  simp only [e, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  rw [show (∑' a, ENNReal.ofReal (δnh x.v a ^ 2)⁻¹ * ((cn : ℝ≥0∞) * ∫⁻ k : IntegralGLSubgroup x.v (Fin n),
        ∫⁻ b, φ (uM b * tμ n x.v a * k.1) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx)
        ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ)) = (cn : ℝ≥0∞) * ∑' a, ENNReal.ofReal (δnh x.v a ^ 2)⁻¹ *
        ∫⁻ k : IntegralGLSubgroup x.v (Fin n), ∫⁻ b, φ (uM b * tμ n x.v a * k.1) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx)
        ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ by
      rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun a => by ring]
  simp only [smul_eq_mul, ENNReal.smul_def]
  ring

theorem bochner (D : LocalCorrespondence.Ms x) (μ : Measure (x.G n)) [μ.IsHaarMeasure] : ∃ C : ℝ, C ≠ 0 ∧
    ∀ f : x.G n → ℂ, Integrable f μ → ∫ g, f g ∂μ =
      (C : ℂ) * ∑' a, (((δnh x.v a ^ 2)⁻¹ : ℝ) : ℂ) * ∫ k : IntegralGLSubgroup x.v (Fin n),
        ∫ b, f (uM b * tμ n x.v a * k.1) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx)
        ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ := by
  have := D.haar
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  have := secondCountable_subgroup (IntegralGLSubgroup x.v (Fin n))
  have : CompactSpace (IntegralGLSubgroup x.v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  obtain ⟨c, c0, c1, hc⟩ := lint D μ
  refine ⟨c.toReal, (ENNReal.toReal_pos c0 c1).ne', fun f hf => ?_⟩
  exact sum_int' μ (normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ) (Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx) c c0 c1
    (fun a => (δnh x.v a ^ 2)⁻¹) (fun a => inv_pos.2 (pow_pos (dpos x.v a) 2))
    (fun a p => uM p.2 * tμ n x.v a * p.1.1)
    (fun a => (((continuous_unipotentChart (x := x) (n := n)).comp continuous_snd).mul continuous_const).mul
      (continuous_subtype_val.comp continuous_fst) |>.measurable) (fun φ hφ => hc φ hφ) hf

end ArtinGaloisProofs.IwasawaHaarMeasure
