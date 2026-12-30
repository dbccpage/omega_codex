import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.UnipotentChart
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFixedPlace
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ}

def Z (D : LocalCorrespondence.Ms x) (F : x.G n → ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ D fun g : x.G n => ∫ b, F (uM b * g) ∂Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx
abbrev hG (x : LocalCorrespondence.LF) (n : ℕ) : Measure (GL (Fin n) (Fv x.F x.v)) := haarAny (GL (Fin n) (Fv x.F x.v))

theorem dpos {F : Type} [Field F] [NumberField F] (v : Pl F) (a : Fin n → ℤ) : 0 < δnh v a :=
  Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (residueCard_pos₃ v) _

theorem sum_int {I G K U : Type} [Countable I] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace K] [MeasurableSpace U] (μ : Measure G) (κ : Measure K) (ν : Measure U) [SFinite κ] [SFinite ν]
    (c : ℝ≥0∞) (c0 : c ≠ 0) (c1 : c ≠ ⊤) (d : I → ℝ) (d0 : ∀ a, 0 < d a) (ρ : I → K × U → G) (mρ : ∀ a, Measurable (ρ a))
    (hc : ∀ φ : G → ℝ≥0∞, Measurable φ →
      ∫⁻ g, φ g ∂μ = c * ∑' a, ENNReal.ofReal (d a) * ∫⁻ k, ∫⁻ u, φ (ρ a (k, u)) ∂ν ∂κ)
    {F : G → ℂ} (hF : Continuous F) (hI : Integrable F μ) :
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
  have hi' := ((integrable_smul_measure d' ENNReal.ofReal_ne_top).1 hi).comp_measurable (mρ a)
  rw [integral_smul_measure, Complex.real_smul, ENNReal.toReal_ofReal (d0 a).le,
    integral_map (mρ a).aemeasurable hF.aestronglyMeasurable, integral_prod (fun p => F (ρ a p)) hi']

theorem lintegral_iwasawa_decomposition {F : Type} [Field F] [NumberField F] (v : Pl F) (ν : Measure (UpperUnipotentGroup n v)) [ν.IsHaarMeasure] : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    ∀ φ : GL (Fin n) (Fv F v) → ℝ≥0∞, Measurable φ → ∫⁻ g, φ g ∂haarAny (GL (Fin n) (Fv F v)) =
      c * ∑' a, ENNReal.ofReal (δnh v a ^ 2)⁻¹ * ∫⁻ k : IntegralGLSubgroup v (Fin n), ∫⁻ u : UpperUnipotentGroup n v, φ (u.1 * tμ n v a * k.1) ∂ν
        ∂normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ := by
  have : SecondCountableTopology (GL (Fin n) (Fv F v)) := glSecondCountable
  exact iwasawa_integration_formula (haarAny (GL (Fin n) (Fv F v))) ν (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) isClosed_unitriangularGroup
    integralGLSubgroup_compact integralGLSubgroup_open (tμ n v) (fun a => ENNReal.ofReal (δnh v a ^ 2)⁻¹) (fun a => by
      obtain ⟨c, h1, h2⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_isModulus_unipotent (v := v) a
      have p := pow_pos (dpos v a) 2
      erw [isMod_any h1 ν integralGLSubgroup_open.measurableSet]
      rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, h2,
        ← ENNReal.ofReal_mul (inv_pos.2 p).le, inv_mul_cancel₀ p.ne', ENNReal.ofReal_one, one_mul]; rfl)
    (fun g => let ⟨y, a, k, h1, h2, e⟩ := iwasawa_GL g; ⟨a, y, h2, k, h1, e⟩)
    (fun a b y hy k hk e => iwasawa_unique UniT.one hy (one_mem _) hk (by simpa using e))

theorem haar_int {F : Type} [Field F] [NumberField F] (v : Pl F) : ∃ c : ℂ, c ≠ 0 ∧
    ∀ f : GL (Fin n) (Fv F v) → ℂ, Continuous f → HasCompactSupport f → ∫ g, f g ∂haarAny (GL (Fin n) (Fv F v)) =
      c * ∑' a, (((δnh v a ^ 2)⁻¹ : ℝ) : ℂ) * ∫ k : IntegralGLSubgroup v (Fin n), ∫ u : UpperUnipotentGroup n v, f (u.1 * tμ n v a * k.1)
        ∂haarAny (UpperUnipotentGroup n v) ∂normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ := by
  have : SecondCountableTopology (GL (Fin n) (Fv F v)) := glSecondCountable
  have := locallyCompactSpace_closed_subgroup (H := UpperUnipotentGroup n v) isClosed_unitriangularGroup
  have := secondCountable_subgroup (UpperUnipotentGroup n v)
  have := secondCountable_subgroup (IntegralGLSubgroup v (Fin n))
  have : CompactSpace (IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  obtain ⟨c, c0, c1, hc⟩ := lintegral_iwasawa_decomposition (n := n) v (haarAny (UpperUnipotentGroup n v))
  refine ⟨c.toReal, by exact_mod_cast (ENNReal.toReal_pos c0 c1).ne', fun f hf hs => ?_⟩
  exact sum_int (haarAny (GL (Fin n) (Fv F v))) (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) (haarAny (UpperUnipotentGroup n v)) c c0 c1
    (fun a => (δnh v a ^ 2)⁻¹) (fun a => inv_pos.2 (pow_pos (dpos v a) 2)) (fun a p => p.2.1 * tμ n v a * p.1.1)
    (fun a => (((continuous_subtype_val.comp continuous_snd).mul continuous_const).mul
      (continuous_subtype_val.comp continuous_fst)).measurable) hc hf (hf.integrable_of_hasCompactSupport hs)

theorem unfoldN (D : LocalCorrespondence.Ms x) {ν : Measure (UpperUnipotentGroup n x.v)} {cn : ℝ≥0}
    (hn : ν = cn • (Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx).map fun b => (⟨uM b, uniT_uM b⟩ : UpperUnipotentGroup n x.v))
    {F : x.G n → ℂ} (hF : Continuous F) (t k : x.G n) : ∫ u : UpperUnipotentGroup n x.v, F (u.1 * t * k) ∂ν =
      ((cn : ℝ) : ℂ) * ∫ b, F (uM b * (t * k)) ∂Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx := by
  have hc : Continuous fun u : UpperUnipotentGroup n x.v => F (u.1 * t * k) :=
    hF.comp ((continuous_subtype_val.mul continuous_const).mul continuous_const)
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  rw [hn, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
    integral_map (continuous_uM_subtype_NU (x := x) (n := n)).measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [mul_assoc]

theorem Z_eq_div_mul_of_iwasawa (D : LocalCorrespondence.Ms x) (F : x.G n → ℂ) {a b cJ : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hJ : Z D F = cJ * AutomorphicRepresentationsGL.intN fun g : x.G n => ∫ b, F (uM b * g) ∂Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx)
    {I : ℂ} (key : I = a * (b * ∑' t : Fin n → ℤ, (((δnh x.v t ^ 2)⁻¹ : ℝ) : ℂ) * ∫ k : IntegralGLSubgroup x.v (Fin n),
      ∫ b, F (uM b * (tμ n x.v t * k.1)) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx) ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ)) :
    Z D F = cJ / (a * b) * I := by
  rw [hJ, key, AutomorphicRepresentationsGL.intN]
  field_simp

set_option maxHeartbeats 800000 in
theorem unipotent_integral_eq_const_mul_haar (D : LocalCorrespondence.Ms x) (n : ℕ) : ∃ C : ℂ, C ≠ 0 ∧ ∀ F : x.G n → ℂ, Continuous F → HasCompactSupport F →
    Z D F = C * ∫ g, F g ∂hG x n := by
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  have := locallyCompactSpace_closed_subgroup (H := UpperUnipotentGroup n x.v) isClosed_unitriangularGroup
  have := secondCountable_subgroup (UpperUnipotentGroup n x.v)
  have := secondCountable_subgroup (IntegralGLSubgroup x.v (Fin n))
  have : CompactSpace (IntegralGLSubgroup x.v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  obtain ⟨c, c0, hc⟩ := haar_int (n := n) x.v
  obtain ⟨cn, cn0, hn⟩ := nu_eq D (haarAny (UpperUnipotentGroup n x.v))
  obtain ⟨cJ, cJ0, hJ⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property x D n
  have hcn : ((cn : ℝ) : ℂ) ≠ 0 := by exact_mod_cast cn0
  refine ⟨cJ / (c * ((cn : ℝ) : ℂ)), div_ne_zero cJ0 (mul_ne_zero c0 hcn), fun F hF hs => ?_⟩
  refine Z_eq_div_mul_of_iwasawa D F c0 hcn (hJ _) ?_
  refine (hc F hF hs).trans (congrArg _ ?_)
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [mul_left_comm ((cn : ℝ) : ℂ)]
  refine congrArg _ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun k => unfoldN D hn hF _ _)

theorem inv_int (x : LocalCorrespondence.LF) (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ F : x.G n → ℂ,
    ∫ g, F g⁻¹ ∂hG x n = c * ∫ g, F g ∂hG x n := by
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  have : (hG x n).inv.IsHaarMeasure := by
    have h : ((hG x n).map (Homeomorph.inv (GL (Fin n) (Fv x.F x.v)))).IsMulLeftInvariant :=
      inferInstanceAs (hG x n).inv.IsMulLeftInvariant
    exact haar_map (hG x n) (Homeomorph.inv (GL (Fin n) (Fv x.F x.v)))
  obtain ⟨c, c0, h⟩ := haar_eq_smul (hG x n).inv (hG x n)
  refine ⟨((c : ℝ) : ℂ), by exact_mod_cast c0, fun F => ?_⟩
  have := (integral_map_equiv (MeasurableEquiv.inv (GL (Fin n) (Fv x.F x.v))) F (μ := hG x n)).symm
  refine this.trans ?_
  rw [show (hG x n).map (MeasurableEquiv.inv (GL (Fin n) (Fv x.F x.v))) = (hG x n).inv from rfl, h,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

theorem fsum {H : x.G n → ℂ} (hH : HasCompactSupport H) {M : Type} (φ : x.G n → M) (hl : IsLocallyConstant H)
    (hφ : IsLocallyConstant φ) : ∃ (s : Finset (ℂ × M)) (r : ℂ × M → x.G n) (c : ℂ × M → ℂ),
    ∀ ξ : M → ℂ, ∫ g, H g * ξ (φ g) ∂hG x n = ∑ i ∈ s, c i * ξ (φ (r i)) := by
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  obtain ⟨s, r, c, -, h⟩ := SymplecticTransfer.GeometricLemmaDoubleCoset.quad (fun g => (H g, φ g)) (hl.prodMk hφ) (hG x n) _ hH
  refine ⟨s, r, fun i => c i * H (r i), fun ξ => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport H) fun g hg => by
    rw [image_eq_zero_of_notMem_tsupport hg, zero_mul]]
  refine (h fun p => p.1 * ξ p.2).trans (Finset.sum_congr rfl fun i _ => ?_)
  ring

end ArtinGaloisProofs.SupercuspidalFixedPlace
