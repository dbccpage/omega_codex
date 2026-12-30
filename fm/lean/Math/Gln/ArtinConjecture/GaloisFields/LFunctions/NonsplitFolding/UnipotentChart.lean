import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.IwasawaHaarMeasure
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.a5y_fold
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace ArtinGalois.EllipticWhittakerLocal.QL
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ} (D : LocalCorrespondence.Ms x)

abbrev pm : Measure (Tri n → x.K) := Measure.pi fun _ => D.dx

theorem unipotentMatrix_zero₂ : uM (x := x) (n := n) 0 = 1 := by
  refine Units.ext ?_
  rw [unipotentChart_val₂, Units.val_one]
  refine Matrix.ext fun i j => ?_
  by_cases h : i < j <;> simp [ArtinGaloisProofs.SupercuspidalFixedPlace.nM, h]

theorem exists_uM_eq_mul (v w : Tri n → x.K) : ∃ z, uM z = uM v * uM w :=
  ⟨co (uM v * uM w).val, unipotentChart_coords (UniT.mul (uniT_uM v) (uniT_uM w))⟩

theorem exists_uM_eq_inv (v : Tri n → x.K) : ∃ z, uM z = (uM v)⁻¹ :=
  ⟨co (uM v)⁻¹.val, unipotentChart_coords (UniT.inv (uniT_uM v))⟩

theorem lintegral_uM_mul_right (w : Tri n → x.K) (g : x.G n → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ v, g (uM v * uM w) ∂pm D = ∫⁻ v, g (uM v) ∂pm D := by
  have := D.haar
  have := locallyCompactSpace_closed_subgroup (H := UpperUnipotentGroup n x.v) isClosed_unitriangularGroup
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  have := secondCountable_subgroup (UpperUnipotentGroup n x.v)
  obtain ⟨c, c0, hc⟩ := nu_eq D (haarAny (UpperUnipotentGroup n x.v))
  have : (haarAny (UpperUnipotentGroup n x.v)).IsMulRightInvariant := haar_right_uni isClosed_unitriangularGroup (fun _ h => h) _
  let u : UpperUnipotentGroup n x.v := ⟨uM w, uniT_uM w⟩
  have e := lintegral_mul_right_eq_self (μ := haarAny (UpperUnipotentGroup n x.v)) (fun z : UpperUnipotentGroup n x.v => g z.1) u
  have m1 : Measurable fun z : UpperUnipotentGroup n x.v => g (z * u).1 :=
    (hg.comp measurable_subtype_coe).comp (measurable_mul_const u)
  have m2 : Measurable fun z : UpperUnipotentGroup n x.v => g z.1 := hg.comp measurable_subtype_coe
  rw [hc, lintegral_smul_measure, lintegral_smul_measure, lintegral_map m1 continuous_uM_subtype_NU.measurable,
    lintegral_map m2 continuous_uM_subtype_NU.measurable] at e
  simp only [ENNReal.smul_def, smul_eq_mul] at e
  exact (ENNReal.mul_right_inj (by simpa using c0) ENNReal.coe_ne_top).1 e

theorem isCompact_uM_preimage {C : Set (x.G n)} (hC : IsCompact C) : IsCompact (uM (n := n) ⁻¹' C) :=
  ((hC.image (f := fun g : x.G n => co g.val) (continuous_pi fun p =>
    (continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp
      (Units.continuous_val (M := Matrix (Fin n) (Fin n) (Fv x.F x.v)))))).of_isClosed_subset
      (hC.isClosed.preimage continuous_unipotentChart) fun v hv => ⟨uM v, hv, coords_unipotentChart v⟩)

abbrev pt (a : Fin n → ℤ) (k : IntegralGLSubgroup x.v (Fin n)) : x.G n := tμ n x.v a * k.1

variable (μ : Measure (x.G n)) [μ.IsHaarMeasure]

theorem slices (K : Subgroup (x.G n)) (hK : IsOpen (K : Set (x.G n))) (f : x.G n → ℂ)
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) (hc : Continuous f) (hi : Integrable f μ) (a : Fin n → ℤ)
    (k : IntegralGLSubgroup x.v (Fin n)) : Integrable (fun b => f (uM b * pt a k)) (pm D) := by
  have := D.haar
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  have := secondCountable_subgroup (IntegralGLSubgroup x.v (Fin n))
  have : CompactSpace (IntegralGLSubgroup x.v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  obtain ⟨c, c0, c1, hl⟩ := ArtinGaloisProofs.IwasawaHaarMeasure.lint D μ
  have h := hl _ (hc.measurable.enorm)
  set T : (Fin n → ℤ) → ℝ≥0∞ := fun a => ENNReal.ofReal (δnh x.v a ^ 2)⁻¹ * ∫⁻ k : IntegralGLSubgroup x.v (Fin n),
    ∫⁻ b, ‖f (uM b * tμ n x.v a * k.1)‖ₑ ∂pm D ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ with hT
  have hs : ∑' a, T a ≠ ⊤ := fun e => hi.2.ne (h.trans (by
    show c * ∑' a, T a = ⊤
    rw [e, ENNReal.mul_top c0]))
  have ha : T a ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hs a
  have p : 0 < (δnh x.v a ^ 2)⁻¹ := inv_pos.2 (pow_pos (dpos x.v a) 2)
  set J : IntegralGLSubgroup x.v (Fin n) → ℝ≥0∞ := fun k => ∫⁻ b, ‖f (uM b * tμ n x.v a * k.1)‖ₑ ∂pm D with hJ
  have hj : ∫⁻ k, J k ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ ≠ ⊤ := fun e => ha (by
    show ENNReal.ofReal (δnh x.v a ^ 2)⁻¹ * ∫⁻ k, J k ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ = ⊤
    rw [e, ENNReal.mul_top (ENNReal.ofReal_pos.2 p).ne'])
  let W : Set (IntegralGLSubgroup x.v (Fin n)) := (fun k' => k.1⁻¹ * k'.1) ⁻¹' (K : Set (x.G n))
  have Wo : IsOpen W := hK.preimage (continuous_const.mul continuous_subtype_val)
  have hW : J k * normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ W ≤ ∫⁻ k, J k ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ := by
    rw [← setLIntegral_const]
    refine (setLIntegral_congr_fun Wo.measurableSet fun k' hk' => ?_).trans_le (setLIntegral_le_lintegral _ _)
    refine lintegral_congr fun b => ?_
    have := hf (uM b * tμ n x.v a * k.1) _ hk'
    rw [mul_assoc _ k.1 (k.1⁻¹ * k'.1), mul_inv_cancel_left] at this
    rw [this]
  have hk : J k ≠ ⊤ := fun e => hj (top_le_iff.1 (by
    rw [e, ENNReal.top_mul (Wo.measure_pos _ ⟨k, by simp [W]⟩).ne'] at hW; exact hW))
  refine ⟨(hc.comp (continuous_unipotentChart.mul continuous_const)).aestronglyMeasurable, ?_⟩
  show ∫⁻ b, ‖f (uM b * pt a k)‖ₑ ∂pm D < ⊤
  simp only [pt, ← mul_assoc]
  exact lt_top_iff_ne_top.2 hk

theorem haar_intN_eq_mul_integral : ∃ c : ℂ, c ≠ 0 ∧ ∀ f : x.G n → ℂ, Integrable f μ → ∀ Ψ : x.G n → ℂ,
    (∀ a k, Ψ (pt a k) = ∫ b, f (uM b * pt a k) ∂pm D) → LocalCorrespondence.iwasawaIntegral₂ D Ψ = c * ∫ g, f g ∂μ := by
  obtain ⟨C, C0, hC⟩ := ArtinGaloisProofs.IwasawaHaarMeasure.bochner D μ
  obtain ⟨cJ, cJ0, hJ⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property x D n
  refine ⟨cJ / C, div_ne_zero cJ0 (by exact_mod_cast C0), fun f hf Ψ hΨ => ?_⟩
  rw [hJ, hC f hf, AutomorphicRepresentationsGL.intN]
  have e : ∀ (a : Fin n → ℤ) (k : IntegralGLSubgroup x.v (Fin n)),
      Ψ (tμ n x.v a * k.1) = ∫ b, f (uM b * tμ n x.v a * k.1) ∂pm D := fun a k => by
    simp only [mul_assoc]
    exact hΨ a k
  simp only [e]
  have C0' : (C : ℂ) ≠ 0 := by exact_mod_cast C0
  field_simp

theorem abs_sum (f : x.G n → ℂ) (h : ArtinGalois.EllipticWhittakerLocal.IntNAbs D f) :
    Summable fun a => (δnh x.v a ^ 2)⁻¹ * ∫ k : IntegralGLSubgroup x.v (Fin n), ‖f (pt a k)‖ ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ := by
  obtain ⟨c, c0, hc⟩ := LocalCorrespondence.LocalFunctionalEquation.integral_dk_eq_mul_haarN D n
  have e : ∀ a : Fin n → ℤ, ∀ k : RamanujanSelberg.KO x.v n,
      ((‖LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val)‖ : ℝ) : ℂ) =
        LocalCorrespondence.ev (fun g => ((‖f g‖ : ℝ) : ℂ)) (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) := fun a k => by
    unfold LocalCorrespondence.ev; split_ifs <;> simp
  unfold ArtinGalois.EllipticWhittakerLocal.IntNAbs at h
  refine (summable_mul_left_iff (a := (c : ℝ)) (by exact_mod_cast c0)).1 (h.congr fun a => ?_)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_complex_ofReal]
  simp only [e]
  rw [LocalCorrespondence.LocalFunctionalEquation.term D a _ hc, LocalCorrespondence.LocalFunctionalEquation.wt, Complex.norm_real, Real.norm_of_nonneg
    (inv_pos.2 (pow_pos (dpos x.v a) 2)).le]
  push_cast
  ring

theorem finite_of_abs (f φ : x.G n → ℂ) (β : x.G n → ℝ) (hβ : ∀ g, 0 ≤ β g) (hf : ∀ g, f g = φ g * β g)
    (hfc : Continuous f) (hφc : Continuous φ) (hφ : ∀ b g, φ (uM b * g) = φ g)
    (h1 : ∀ g, Integrable (fun b => β (uM b * g)) (pm D) ∧ ∫ b, β (uM b * g) ∂pm D = 1)
    (ha : ArtinGalois.EllipticWhittakerLocal.IntNAbs D φ) : Integrable f μ := by
  have := D.haar
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  have := secondCountable_subgroup (IntegralGLSubgroup x.v (Fin n))
  have : CompactSpace (IntegralGLSubgroup x.v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  obtain ⟨c, c0, c1, hl⟩ := ArtinGaloisProofs.IwasawaHaarMeasure.lint D μ
  refine ⟨hfc.aestronglyMeasurable, ?_⟩
  show ∫⁻ g, ‖f g‖ₑ ∂μ < ⊤
  rw [hl _ hfc.measurable.enorm]
  refine ENNReal.mul_lt_top (lt_top_iff_ne_top.2 c1) (lt_top_iff_ne_top.2 ?_)
  have hi : ∀ a : Fin n → ℤ, Integrable (fun k : IntegralGLSubgroup x.v (Fin n) => ‖φ (pt a k)‖) (normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ) :=
    fun a => by
      have hcn : Continuous fun k : IntegralGLSubgroup x.v (Fin n) => ‖φ (pt a k)‖ :=
        (hφc.comp (continuous_const.mul continuous_subtype_val)).norm
      exact hcn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : ∀ a : Fin n → ℤ, ENNReal.ofReal (δnh x.v a ^ 2)⁻¹ * ∫⁻ k : IntegralGLSubgroup x.v (Fin n),
      ∫⁻ b, ‖f (uM b * tμ n x.v a * k.1)‖ₑ ∂pm D ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ =
      ENNReal.ofReal ((δnh x.v a ^ 2)⁻¹ * ∫ k : IntegralGLSubgroup x.v (Fin n), ‖φ (pt a k)‖ ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ) :=
    fun a => by
      rw [ENNReal.ofReal_mul (inv_pos.2 (pow_pos (dpos x.v a) 2)).le,
        ofReal_integral_eq_lintegral_ofReal (hi a) (.of_forall fun _ => norm_nonneg _)]
      refine congrArg _ (lintegral_congr fun k => ?_)
      simp only [mul_assoc, hf, hφ, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ _), ENNReal.ofReal_mul (norm_nonneg _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (h1 _).1 (.of_forall fun _ => hβ _), (h1 _).2, ENNReal.ofReal_one, mul_one]
  rw [show (∑' a, _) = ∑' a, _ from tsum_congr e]
  exact Summable.tsum_ofReal_ne_top (abs_sum D φ ha)

theorem exists_sub {U : Set (x.G n)} (hU : U ∈ 𝓝 (1 : x.G n)) : ∃ J : Subgroup (x.G n),
    IsOpen (J : Set (x.G n)) ∧ IsCompact (J : Set (x.G n)) ∧ (J : Set (x.G n)) ⊆ U := RamanujanSelberg.GlobalConverseIntegrability.hK U hU

end ArtinGaloisProofs.a5y_fold
