import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.CentralCharacterTwist
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

namespace SquareIntegrableCuspDictionary
open GeneralLinearForms.Proofs₂.AdelicCuspForms (meq uni_add uni_rat fullRank_subgroup_condition fd_int)
theorem almost (P : G k n → Prop) : AlmostAll P ↔ ∀ᵐ g ∂Measure.haar, P g :=
  ⟨fun h => h _ inferInstance, fun h m _ => (Measure.absolutelyContinuous_isHaarMeasure m Measure.haar).ae_le h⟩

theorem l2 (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) (f : G k n → ℂ) : IsL2 μ η f ↔ IsSquareIntegrableAutomorphic η f := by
  have e : (∀ (γ : GL (Fin n) k) g, f (GeneralLinearGroup.map (algebraMap k (Ad k)) γ * g) = f g) ↔ IsInvariantRationalUnipotentFromRow n f :=
    ⟨fun h γ g _ => h γ g, fun h γ g => h γ g (fullRank_subgroup_condition γ)⟩
  rw [IsL2, IsSquareIntegrableAutomorphic, e]
  refine and_congr_right fun hm => and_congr_right fun hq => and_congr_right fun hc => ?_
  have hm : Measurable f := hm
  have := (h2.2.2.1 (fun g => ‖f g‖ₑ ^ 2) ⟨hm.enorm.pow_const _, fun γ g e => by simp only [hq γ g e], fun z g => by
    simp only [hc z g, enorm_mul, ← ofReal_norm_eq_enorm (η z), hη.2.1, ENNReal.ofReal_one, one_mul]⟩).1
  rw [this, MemLp, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]

theorem lf (hη : IsUnitary η) {f f' : G k n → ℂ} (hf : IsSquareIntegrableAutomorphic η f) (hf' : IsSquareIntegrableAutomorphic η f') : IsMeasurableCentralInvariant fun g => f g * star (f' g) :=
  ⟨hf.1.mul (continuous_star.measurable.comp hf'.1), fun γ g e => by simp only [hf.2.1 γ g e, hf'.2.1 γ g e], fun z g => by
    have hcc : η z * star (η z) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη.2.1]; norm_num
    simp only [hf.2.2.1 z g, hf'.2.2.1 z g, star_mul']
    linear_combination (f g * star (f' g)) * hcc⟩

theorem cusp (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) (f : G k n → ℂ) : IsL2Cusp μ η f ↔ LL η f := by
  rw [IsL2Cusp, LL, l2 hη h2]
  refine and_congr_right fun hf => forall₃_congr fun i _ _ => ?_
  have hav := adelicAnalysis_average_holds k (Blk n i)
  simp only [almost]
  unfold IsCell
  rw [meq]
  refine ⟨fun h => h _ _ ⟨hav.haar, hav.dom⟩, fun h ν D ⟨_, hD⟩ => h.mono fun g hg => fd_int hav _ (fun ξ x => ?_) hg ν D hD⟩
  show f (uni (AdelicAnalysis.ra ξ + x) * g) = f (uni x * g)
  rw [uni_add, mul_assoc, show uni (AdelicAnalysis.ra ξ) = RankinSelbergDefinitions.rat (uni ξ) from uni_rat ξ]
  exact hf.2.1 _ _ (fullRank_subgroup_condition _)
end SquareIntegrableCuspDictionary

open SquareIntegrableCuspDictionary in
theorem cuspSpaceDictionary_of_constantTerms (hn : 0 < n) (hμ : IsInvariant μ) (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) (h3 : SquareIntegrableConstantTerms n η) : CuspSpaceDictionary μ η := by
  refine ⟨⟨⟨⟨Measure.haar, inferInstance⟩, fun i => ?_⟩, fun f f' hf hf' => ?_, fun f hf i ν D hD => ?_, fun φ => ?_⟩, cusp hη h2, almost,
    fun f f' hf hf' => (h2.2.2.2.1 _ (lf hη hf hf')).2⟩
  · have hav := adelicAnalysis_average_holds k (Blk n i)
    unfold IsCell
    rw [Proofs₂.AdelicCuspForms.meq]
    exact ⟨_, _, hav.haar, hav.dom⟩
  · rw [l2 hη h2] at hf hf'
    exact (h2.2.2.2.1 _ (lf hη hf hf')).1 (hf.2.2.2.integrable_mul hf'.2.2.2.star)
  · obtain ⟨_, -, -, h, -⟩ := h3.2 i
    exact (almost _).2 ((h f ((l2 hη h2 f).1 hf)).mono fun g hg => hg.2 ν D hD)
  · rw [cusp hη h2]
    have hc := adelicAnalysis_cusp_holds k n φ
    have := h2.1
    refine ⟨fun ⟨h, hz⟩ => ⟨⟨⟨h.cont.measurable, (hc.1 h).1, hz, ?_⟩, fun i a b => ae_of_all _ ((hc.1 h).2 i a b)⟩, h.cont, h.bdd, h.6⟩,
      fun ⟨h, c, b, z⟩ => ⟨hc.2 c ⟨h.1.2.1, fun i p q => ?_⟩ (fun z => ⟨_, h.1.2.2.1 z⟩) b z, h.1.2.2.1⟩⟩
    · obtain ⟨C, hC⟩ := h.bdd
      exact MemLp.of_bound h.cont.measurable.aestronglyMeasurable C (ae_of_all _ hC)
    · have c' : Continuous (ct i φ) := (adelicAnalysis_average_holds k (Blk n i)).cont (G k n) (fun g x => φ (uni x * g))
        (c.comp ((Proofs₂.FourierCoefficientFourthPart.cont_uni.comp continuous_snd).mul continuous_fst))
      exact congrFun ((c'.ae_eq_iff_eq Measure.haar continuous_zero).1 (h.2 i p q))
end GeneralLinearForms.Spectrum
