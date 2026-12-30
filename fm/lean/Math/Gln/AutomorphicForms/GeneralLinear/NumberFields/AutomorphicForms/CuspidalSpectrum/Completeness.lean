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

namespace CuspSpaceCompleteness
open Classical in
def limitOrZero (a : ℕ → ℂ) : ℂ := if ∃ c, Tendsto a atTop (𝓝 c) then limUnder atTop a else 0

theorem limitOrZero_eq_of_tendsto {a : ℕ → ℂ} {c : ℂ} (h : Tendsto a atTop (𝓝 c)) : limitOrZero a = c := by
  rw [limitOrZero, if_pos ⟨c, h⟩, h.limUnder_eq]

theorem limitOrZero_const_mul {z : ℂ} (hz : z ≠ 0) (a : ℕ → ℂ) : limitOrZero (fun j => z * a j) = z * limitOrZero a := by
  by_cases h : ∃ c, Tendsto a atTop (𝓝 c)
  · obtain ⟨c, h⟩ := h
    rw [limitOrZero_eq_of_tendsto h, limitOrZero_eq_of_tendsto (h.const_mul z)]
  · have h' : ¬ ∃ c, Tendsto (fun j => z * a j) atTop (𝓝 c) := fun ⟨c, hc⟩ =>
      h ⟨z⁻¹ * c, by simpa [hz] using hc.const_mul z⁻¹⟩
    rw [limitOrZero, limitOrZero, if_neg h, if_neg h', mul_zero]

theorem measurable_limitOrZero {X : Type} [MeasurableSpace X] {f : ℕ → X → ℂ} (hf : ∀ j, Measurable (f j)) : Measurable fun x => limitOrZero fun j => f j x :=
  Measurable.ite (measurableSet_exists_tendsto hf) (StronglyMeasurable.limUnder fun j => (hf j).stronglyMeasurable).measurable measurable_const

theorem isSquareIntegrableAutomorphic_zero : IsSquareIntegrableAutomorphic η (0 : G k n → ℂ) := ⟨measurable_const, fun _ _ _ => rfl, fun _ _ => by simp, MemLp.zero⟩
theorem isSquareIntegrableAutomorphic_add {f f' : G k n → ℂ} (h : IsSquareIntegrableAutomorphic η f) (h' : IsSquareIntegrableAutomorphic η f') : IsSquareIntegrableAutomorphic η (f + f') :=
  ⟨h.1.add h'.1, fun γ g e => by simp only [Pi.add_apply, h.2.1 γ g e, h'.2.1 γ g e],
    fun z g => by simp only [Pi.add_apply, h.2.2.1 z g, h'.2.2.1 z g, mul_add], h.2.2.2.add h'.2.2.2⟩
theorem isSquareIntegrableAutomorphic_smul (c : ℂ) {f : G k n → ℂ} (h : IsSquareIntegrableAutomorphic η f) : IsSquareIntegrableAutomorphic η (c • f) :=
  ⟨h.1.const_smul c, fun γ g e => by simp only [Pi.smul_apply, h.2.1 γ g e],
    fun z g => by simp only [Pi.smul_apply, h.2.2.1 z g, smul_eq_mul]; ring, h.2.2.2.const_smul c⟩
theorem isSquareIntegrableAutomorphic_sub {f f' : G k n → ℂ} (h : IsSquareIntegrableAutomorphic η f) (h' : IsSquareIntegrableAutomorphic η f') : IsSquareIntegrableAutomorphic η (f - f') := by
  have := isSquareIntegrableAutomorphic_add h (isSquareIntegrableAutomorphic_smul (-1) h')
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

theorem constantTerm_add_ae (h3 : SquareIntegrableConstantTerms n η) (i : ℕ) {f f' : G k n → ℂ} (h : IsSquareIntegrableAutomorphic η f) (h' : IsSquareIntegrableAutomorphic η f') :
    ct i (f + f') =ᵐ[Measure.haar] ct i f + ct i f' := by
  obtain ⟨ν, -, e, I, -⟩ := h3.2 i
  filter_upwards [I f h, I f' h'] with g a b
  rw [Pi.add_apply, e _ h.1, e _ h'.1, e _ (isSquareIntegrableAutomorphic_add h h').1, ← integral_add a.1 b.1]
  rfl

theorem constantTerm_smul₄ (i : ℕ) (c : ℂ) (f : G k n → ℂ) (g : G k n) : ct i (c • f) g = c * ct i f g := by
  simp only [ct, RankinSelbergDefinitions.avg, Pi.smul_apply, smul_eq_mul, integral_const_mul]

theorem int_meas {X : Type} [Group X] [MeasurableSpace X] [MeasurableMul₂ X] (ν : Measure X) [SFinite ν] {f : X → ℂ} (hf : Measurable f) :
    Measurable fun g => ∫ u, f (u * g) ∂ν :=
  (StronglyMeasurable.integral_prod_left (f := fun u g => f (u * g)) (hf.comp measurable_mul).stronglyMeasurable).measurable

theorem ae_of_compact {X : Type} [TopologicalSpace X] [SigmaCompactSpace X] [MeasurableSpace X] (m : Measure X) {P : X → Prop}
    (h : ∀ C, IsCompact C → ∀ᵐ x ∂m.restrict C, P x) : ∀ᵐ x ∂m, P x := by
  rw [← m.restrict_univ, ← iUnion_compactCovering X, ae_restrict_iUnion_iff]
  exact fun j => h _ (isCompact_compactCovering X j)

theorem constantTerm_lim (h3 : SquareIntegrableConstantTerms n η) (i : ℕ) {F : G k n → ℂ} (hF : IsSquareIntegrableAutomorphic η F) {f : ℕ → G k n → ℂ} (hf : ∀ j, IsSquareIntegrableAutomorphic η (f j))
    (h0 : ∀ j, ct i (f j) =ᵐ[Measure.haar] 0) (hl : Tendsto (fun j => eLpNorm (F - f j) 2 (m1 k n)) atTop (𝓝 0)) :
    ct i F =ᵐ[Measure.haar] 0 := by
  obtain ⟨ν, _, e, -, B⟩ := h3.2 i
  have hm : Measurable (ct i F) := by
    rw [show ct i F = fun g => ∫ u, F (u * g) ∂ν from funext (e F hF.1)]
    exact int_meas ν hF.1
  refine ae_of_compact _ fun C hC => ?_
  obtain ⟨c, hc, B⟩ := B C hC
  have key : ∀ j, ∫⁻ g in C, ‖ct i F g‖ₑ ∂Measure.haar ≤ c * eLpNorm (F - f j) 2 (m1 k n) := fun j => by
    refine le_trans (lintegral_mono_ae (ae_restrict_of_ae ?_)) (B _ (isSquareIntegrableAutomorphic_sub hF (hf j)))
    filter_upwards [constantTerm_add_ae h3 i (isSquareIntegrableAutomorphic_sub hF (hf j)) (hf j), h0 j] with g a b
    rw [sub_add_cancel, Pi.add_apply, b, Pi.zero_apply, add_zero] at a
    rw [a, e _ (isSquareIntegrableAutomorphic_sub hF (hf j)).1]
    exact enorm_integral_le_lintegral_enorm _
  have z : ∫⁻ g in C, ‖ct i F g‖ₑ ∂Measure.haar = 0 := by
    have := ENNReal.Tendsto.const_mul (a := c) hl (Or.inr hc.ne)
    rw [mul_zero] at this
    exact le_zero_iff.1 (ge_of_tendsto' this key)
  filter_upwards [(lintegral_eq_zero_iff hm.enorm).1 z] with g hg
  simpa using hg
end CuspSpaceCompleteness
open CuspSpaceCompleteness

theorem cuspidalCompleteness_of_constantTerms (hn : 0 < n) (hμ : IsInvariant μ) (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) (h3 : SquareIntegrableConstantTerms n η) : CuspidalSquareIntegrableComplete n η := by
  refine ⟨⟨⟨⟨⟨{f | LL η f}, fun {f f'} h h' => ⟨isSquareIntegrableAutomorphic_add h.1 h'.1, fun i a b => ?_⟩⟩, isSquareIntegrableAutomorphic_zero, fun i _ _ => .of_forall fun g => ?_⟩,
    fun c f h => ⟨isSquareIntegrableAutomorphic_smul c h.1, fun i a b => ?_⟩⟩, fun _ => Iff.rfl⟩, fun f y h => ⟨((h3.1 f h.1).2.2 y).1, fun i a b => ?_⟩, IsSeqClosed.isClosed ?_⟩
  · filter_upwards [constantTerm_add_ae h3 i h.1 h'.1, h.2 i a b, h'.2 i a b] with g x y z
    rw [x, Pi.add_apply, y, z, Pi.zero_apply, add_zero]
  · simp [ct, RankinSelbergDefinitions.avg]
  · filter_upwards [h.2 i a b] with g x
    rw [constantTerm_smul₄, x, Pi.zero_apply, mul_zero]
  · filter_upwards [(quasiMeasurePreserving_mul_right Measure.haar y).ae (h.2 i a b)] with g x
    simpa only [ct, mul_assoc, Pi.zero_apply] using x
  intro ξs ξ hs hl
  choose f hf he using hs
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have e : ⇑ξ =ᵐ[m1 k n] fun g => limitOrZero fun j => f (ns j) g := by
    filter_upwards [hae, ae_all_iff.2 he] with g a b
    simp only [b] at a
    exact (limitOrZero_eq_of_tendsto a).symm
  have hF : IsSquareIntegrableAutomorphic η fun g => limitOrZero fun j => f (ns j) g := by
    refine ⟨measurable_limitOrZero fun j => (hf _).1.1, fun γ g q => ?_, fun z g => ?_, (Lp.memLp ξ).ae_eq e⟩
    · simp only [fun j => (hf j).1.2.1 γ g q]
    · simp only [fun j => (hf j).1.2.2.1 z g]
      exact limitOrZero_const_mul (fun h => by simpa [h] using hη.2.1 z) _
  refine ⟨_, ⟨hF, fun i a b => constantTerm_lim h3 i hF (fun j => (hf j).1) (fun j => (hf j).2 i a b) ?_⟩, e⟩
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hl).congr fun j => ?_
  rw [eLpNorm_sub_comm]
  exact eLpNorm_congr_ae (e.sub (he j))
end GeneralLinearForms.Spectrum
