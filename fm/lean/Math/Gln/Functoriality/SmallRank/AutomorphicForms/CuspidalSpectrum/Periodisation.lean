import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.TraceIdentity
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.BoundedOperators
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CasimirTensors
import Gln.Functoriality.SmallRank.HarmonicAnalysis.HilbertSchmidt.BlockKernel
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.RapidDecay
section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.PeriodisationDensity
open SymplecticTransfer LocalHarmonicAnalysis EisensteinContinuation.N
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
theorem finite_translates_meeting_compact (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {N Q : Set H} (hN : IsCompact N) (hQ : IsCompact Q) :
    {γ : Γ | ∃ x ∈ Q, γ.1 * x ∈ N}.Finite := by
  have h := disc _ (hN.mul hQ.inv)
  refine (h.preimage (f := (Subtype.val : Γ → H)) Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨x, hx, hn⟩
  exact ⟨Set.mem_mul.2 ⟨_, hn, x⁻¹, by simpa using hx, by simp⟩, γ.2⟩
theorem mult (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {N : Set H} (hN : IsCompact N) :
    ∃ m : ℕ, ∀ x : H, ∃ s : Finset Γ, s.card ≤ m ∧ ∀ γ : Γ, γ.1 * x ∈ N → γ ∈ s := by
  classical
  have h := (disc _ (hN.mul hN.inv)).preimage (f := (Subtype.val : Γ → H)) Subtype.val_injective.injOn
  refine ⟨h.toFinset.card, fun x => ?_⟩
  by_cases hx : ∃ γ0 : Γ, γ0.1 * x ∈ N
  · obtain ⟨γ0, h0⟩ := hx
    refine ⟨h.toFinset.image (· * γ0), Finset.card_image_le, fun γ hγ => ?_⟩
    refine Finset.mem_image.2 ⟨γ * γ0⁻¹, ?_, by simp⟩
    refine h.mem_toFinset.2 ⟨Set.mem_mul.2 ⟨_, hγ, (γ0.1 * x)⁻¹, by simpa using h0, ?_⟩, (γ * γ0⁻¹).2⟩
    simp [mul_assoc]
  · exact ⟨∅, by simp, fun γ hγ => (hx ⟨γ, hγ⟩).elim⟩
variable (Γ) in
def P (f : H → ℂ) (x : H) : ℂ := ∑ᶠ γ : Γ, f (γ.1 * x)
theorem P_eq {f : H → ℂ} {N : Set H} (hf : ∀ y, y ∉ N → f y = 0) {x : H} {s : Finset Γ}
    (hs : ∀ γ : Γ, γ.1 * x ∈ N → γ ∈ s) : P Γ f x = ∑ γ ∈ s, f (γ.1 * x) :=
  finsum_eq_sum_of_support_subset _ fun γ h => hs γ (by_contra fun c => h (hf _ c))
theorem P_sub {f g : H → ℂ} {N : Set H} (hf : ∀ y, y ∉ N → f y = 0) (hg : ∀ y, y ∉ N → g y = 0) {x : H} {s : Finset Γ}
    (hs : ∀ γ : Γ, γ.1 * x ∈ N → γ ∈ s) : P Γ (fun y => f y - g y) x = P Γ f x - P Γ g x := by
  rw [P_eq (N := N) (fun y hy => by simp [hf y hy, hg y hy]) hs, P_eq hf hs, P_eq hg hs, Finset.sum_sub_distrib]
theorem P_sq {e : H → ℂ} {N : Set H} (he : ∀ y, y ∉ N → e y = 0) {m : ℕ} {x : H} {s : Finset Γ} (hc : s.card ≤ m)
    (hs : ∀ γ : Γ, γ.1 * x ∈ N → γ ∈ s) : ‖P Γ e x‖ₑ ^ 2 ≤ m * ∑' γ : Γ, ‖e (γ.1 * x)‖ₑ ^ 2 := by
  rw [P_eq he hs]
  have h : ‖∑ γ ∈ s, e (γ.1 * x)‖₊ ^ 2 ≤ (s.card : ℝ≥0) * ∑ γ ∈ s, ‖e (γ.1 * x)‖₊ ^ 2 :=
    (pow_le_pow_left₀ zero_le (nnnorm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  have h2 : ‖∑ γ ∈ s, e (γ.1 * x)‖ₑ ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ γ ∈ s, ‖e (γ.1 * x)‖ₑ ^ 2 := by
    simp only [enorm_eq_nnnorm]
    exact_mod_cast h
  exact h2.trans (mul_le_mul' (by exact_mod_cast hc) (ENNReal.sum_le_tsum _))
theorem P_l2 (hD : IsFundamentalDomain Γ D μ) {e : H → ℂ} {N : Set H} (he : ∀ y, y ∉ N → e y = 0) (hm : AEStronglyMeasurable e μ)
    {m : ℕ} (hmul : ∀ x : H, ∃ s : Finset Γ, s.card ≤ m ∧ ∀ γ : Γ, γ.1 * x ∈ N → γ ∈ s) :
    eLpNorm (P Γ e) 2 (μ.restrict D) ^ 2 ≤ m * eLpNorm e 2 μ ^ 2 := by
  have hP : AEStronglyMeasurable (P Γ e) (μ.restrict D) := by
    have hE : P Γ e = fun x => ∑' γ : Γ, e (γ.1 * x) := funext fun x => by
      obtain ⟨s, -, hs⟩ := hmul x
      rw [P_eq he hs, tsum_eq_sum fun γ hγ => he _ fun h => hγ (hs γ h)]
    have hA : ∀ γ : Γ, AEMeasurable (fun x => e (γ.1 * x)) μ := fun γ =>
      hm.aemeasurable.comp_quasiMeasurePreserving (measurePreserving_smul γ μ).quasiMeasurePreserving
    rw [hE]
    exact (AEMeasurable.tsum hA).aestronglyMeasurable.restrict
  rw [WhittakerL2Bounds.eLpNorm_two_sq₂ _ hP, WhittakerL2Bounds.eLpNorm_two_sq₂ _ hm]
  have hF : AEMeasurable (fun y => ‖e y‖ₑ ^ 2) μ := (hm.enorm).pow_const 2
  calc ∫⁻ x in D, ‖P Γ e x‖ₑ ^ 2 ∂μ ≤ ∫⁻ x in D, (m : ℝ≥0∞) * ∑' γ : Γ, ‖e (γ.1 * x)‖ₑ ^ 2 ∂μ :=
        lintegral_mono fun x => let ⟨s, hc, hs⟩ := hmul x; P_sq he hc hs
    _ = m * ∑' γ : Γ, ∫⁻ x in D, ‖e (γ.1 * x)‖ₑ ^ 2 ∂μ := by
        have hh : ∀ γ : Γ, AEMeasurable (fun x => ‖e (γ.1 * x)‖ₑ ^ 2) (μ.restrict D) := fun γ =>
          (hF.comp_quasiMeasurePreserving (measurePreserving_smul γ μ).quasiMeasurePreserving).mono_measure
            Measure.restrict_le_self
        rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum hh]
    _ = m * ∫⁻ y, ‖e y‖ₑ ^ 2 ∂μ := by
        rw [hD.lintegral_eq_tsum'' (fun y => ‖e y‖ₑ ^ 2)]
        rfl
theorem P_cont (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {g : H → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Continuous (P Γ g) := by
  refine continuous_finsum (fun γ => hg.comp (continuous_const.mul continuous_id)) fun x => ?_
  obtain ⟨Q, hQ, hx⟩ := exists_compact_mem_nhds x
  refine ⟨Q, hx, (finite_translates_meeting_compact disc hc hQ).subset ?_⟩
  rintro γ ⟨y, hy, hq⟩
  exact ⟨y, hq, subset_tsupport _ hy⟩
theorem P_inv (g : H → ℂ) (δ : H) (hδ : δ ∈ Γ) (x : H) : P Γ g (δ * x) = P Γ g x := by
  have := finsum_comp_equiv (Equiv.mulRight (⟨δ, hδ⟩ : Γ)) (f := fun γ : Γ => g (γ.1 * x))
  simpa [P, mul_assoc] using this
theorem P_mem (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (vol : μ D < ⊤) {g : H → ℂ} (hg : Continuous g)
    (hc : HasCompactSupport g) : P Γ g ∈ C2S Γ μ D ∅ := by
  have := (⟨by simpa using vol⟩ : IsFiniteMeasure (μ.restrict D))
  have cP := P_cont disc hg hc
  refine ⟨cP, P_inv g, ?_, fun U hU => hU.elim⟩
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
  obtain ⟨m, hm⟩ := mult disc hc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  refine MemLp.of_bound cP.aestronglyMeasurable (m * C) (ae_of_all _ fun x => ?_)
  obtain ⟨s, hs, h⟩ := hm x
  rw [P_eq (fun y hy => image_eq_zero_of_notMem_tsupport hy) h]
  calc _ ≤ ∑ γ ∈ s, ‖g (γ.1 * x)‖ := norm_sum_le _ _
    _ ≤ ∑ γ ∈ s, C := Finset.sum_le_sum fun γ _ => hC _
    _ = s.card * C := by simp
    _ ≤ m * C := by gcongr
theorem ind_norm (hn : NullMeasurableSet D μ) (f : H → ℂ) : eLpNorm (D.indicator f) 2 μ = eLpNorm f 2 (μ.restrict D) := by
  obtain ⟨D', -, hm, he⟩ := hn.exists_measurable_superset_ae_eq
  rw [Measure.restrict_congr_set he.symm, ← eLpNorm_indicator_eq_eLpNorm_restrict hm]
  exact eLpNorm_congr_ae (indicator_ae_eq_of_ae_eq_set he.symm)
theorem approx (hD : IsFundamentalDomain Γ D μ) (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (vol : μ D < ⊤)
    (hU : ∀ x ∈ D, ∀ γ : Γ, γ.1 * x ∈ D → γ = 1) {u : H → ℂ} (hu : MemLp u 2 (μ.restrict D)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ ∈ C2S Γ μ D ∅, eLpNorm (u - φ) 2 (μ.restrict D) ≤ ε + ε := by
  have hn : NullMeasurableSet D μ := hD.nullMeasurableSet
  have hu0 : MemLp (D.indicator u) 2 μ :=
    MeasureTheory.memLp_iff.2 (by rw [ind_norm hn]; exact MeasureTheory.memLp_iff.1 hu)
  obtain ⟨g0, hc0, h0, c0, m0⟩ := hu0.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε
  have hKm : MeasurableSet (tsupport g0) := (isClosed_tsupport g0).measurableSet
  have hu1 : MemLp ((tsupport g0).indicator (D.indicator u)) 2 μ := hu0.indicator hKm
  obtain ⟨χ, h1, -, hχc, hχ⟩ := exists_continuous_one_zero_of_isCompact hc0 isClosed_empty (Set.disjoint_empty _)
  obtain ⟨m, hm⟩ := mult (Γ := Γ) disc hχc
  have hδ : ε / (m + 1) ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε, by simp⟩
  obtain ⟨g1, hc1, h1', c1, m1⟩ := hu1.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδ
  set u1 := (tsupport g0).indicator (D.indicator u) with hu1d
  set g : H → ℂ := fun x => (χ x : ℂ) * g1 x with hg
  have hχ0 : ∀ y, y ∉ tsupport χ → χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hKN : ∀ y, y ∈ tsupport g0 → y ∈ tsupport χ := fun y hy =>
    subset_tsupport _ (by simp [show χ y = 1 from h1 hy])
  have hgN : ∀ y, y ∉ tsupport χ → g y = 0 := fun y hy => by simp [hg, hχ0 y hy]
  have hu1N : ∀ y, y ∉ tsupport χ → u1 y = 0 := fun y hy =>
    Set.indicator_of_notMem (fun h => hy (hKN y h)) _
  have hgc : Continuous g := (Complex.continuous_ofReal.comp χ.continuous).mul c1
  have hgs : HasCompactSupport g := hc1.mul_left
  refine ⟨P Γ g, P_mem disc vol hgc hgs, ?_⟩
  have ha : AEStronglyMeasurable ((tsupport g0).indicator u) (μ.restrict D) := hu.aestronglyMeasurable.indicator hKm
  have hφ := (P_mem (Γ := Γ) (μ := μ) (D := D) disc vol hgc hgs).2.2.1
  have e1 : eLpNorm (u - (tsupport g0).indicator u) 2 (μ.restrict D) ≤ ε := by
    rw [← ind_norm hn]
    refine (eLpNorm_mono ((aestronglyMeasurable_indicator_iff₀ hn).2 (hu.aestronglyMeasurable.sub ha)) fun x => ?_).trans h0
    by_cases hx : x ∈ tsupport g0
    · by_cases hd : x ∈ D <;> simp [hx, hd]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx, Set.indicator]
  have hPu : ∀ x ∈ D, P Γ u1 x = (tsupport g0).indicator u x := fun x hx => by
    rw [P, finsum_eq_single _ (1 : Γ) fun γ hγ => ?_]
    · by_cases hk : x ∈ tsupport g0 <;> simp [hu1d, hk, hx]
    · by_contra hne
      have hd : γ.1 * x ∈ D := by
        by_contra hd
        exact hne (by simp [hu1d, Set.indicator, hd])
      exact hγ (hU x hx γ hd)
  have hPe : ∀ x ∈ D, P Γ (fun y => g y - u1 y) x = P Γ g x - (tsupport g0).indicator u x := fun x hx => by
    obtain ⟨s, -, hs⟩ := hm x
    rw [P_sub hgN hu1N hs, hPu x hx]
  have he : AEStronglyMeasurable (fun y => g y - u1 y) μ := hgc.aestronglyMeasurable.sub hu1.aestronglyMeasurable
  have eN : ∀ y, y ∉ tsupport χ → g y - u1 y = 0 := fun y hy => by rw [hgN y hy, hu1N y hy, sub_zero]
  have e2 : eLpNorm (fun y => g y - u1 y) 2 μ ≤ ε / (m + 1) := by
    refine (eLpNorm_mono he fun x => ?_).trans h1'
    by_cases hx : x ∈ tsupport g0
    · have : g x = g1 x := by simp [hg, show χ x = 1 from h1 hx]
      rw [this, Pi.sub_apply, norm_sub_rev]
    · have h0' : u1 x = 0 := Set.indicator_of_notMem hx _
      have hb : |χ x| ≤ 1 := abs_le.2 ⟨by linarith [(hχ x).1], (hχ x).2⟩
      simp only [Pi.sub_apply, h0', sub_zero, zero_sub, norm_neg, hg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hb
  have e3 : eLpNorm (P Γ fun y => g y - u1 y) 2 (μ.restrict D) ≤ ε := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ((P_l2 hD eN he hm).trans ?_)
    calc (m : ℝ≥0∞) * eLpNorm (fun y => g y - u1 y) 2 μ ^ 2 ≤ ((m : ℝ≥0∞) + 1) ^ 2 * (ε / (m + 1)) ^ 2 := by
          refine mul_le_mul' ?_ (pow_le_pow_left' e2 2)
          have : m ≤ (m + 1) ^ 2 := by nlinarith
          exact_mod_cast this
      _ = (((m : ℝ≥0∞) + 1) * (ε / (m + 1))) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ ε ^ 2 := pow_le_pow_left' ENNReal.mul_div_le 2
  have e4 : eLpNorm ((tsupport g0).indicator u - P Γ g) 2 (μ.restrict D) ≤ ε := by
    refine le_trans (eLpNorm_mono_ae (ha.sub (MemLp.aestronglyMeasurable hφ)) ?_) e3
    refine (ae_restrict_iff'₀ hn).2 (ae_of_all _ fun x hx => le_of_eq ?_)
    rw [hPe x hx, Pi.sub_apply, norm_sub_rev]
  have := eLpNorm_add_le (f := u - (tsupport g0).indicator u) (g := (tsupport g0).indicator u - P Γ g)
    (μ := μ.restrict D) (p := 2) (by norm_num)
  rw [sub_add_sub_cancel] at this
  exact this.trans (add_le_add e1 e4)
theorem top_eq (hD : IsFundamentalDomain Γ D μ) (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (vol : μ D < ⊤)
    (hU : ∀ x ∈ D, ∀ γ : Γ, γ.1 * x ∈ D → γ = 1) :
    (LinearMap.range (closedInvariantToLp (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD))).topologicalClosure = ⊤ := by
  refine eq_top_iff.2 fun u _ => Metric.mem_closure_iff.2 fun δ hδ => ?_
  have hε : ENNReal.ofReal (δ / 3) ≠ 0 := by simpa using (by positivity : 0 < δ / 3)
  obtain ⟨φ, hφ, h⟩ := approx hD disc vol hU (Lp.memLp u) hε
  refine ⟨_, ⟨⟨φ, hφ⟩, rfl⟩, ?_⟩
  rw [Lp.dist_def]
  have e : eLpNorm (⇑u - ⇑(closedInvariantToLp (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD) ⟨φ, hφ⟩)) 2 (μ.restrict D) =
      eLpNorm (⇑u - φ) 2 (μ.restrict D) :=
    eLpNorm_congr_ae ((ae_eq_refl _).sub (MemLp.coeFn_toLp hφ.2.2.1))
  rw [e]
  have h3 : eLpNorm (⇑u - φ) 2 (μ.restrict D) ≤ ENNReal.ofReal (δ / 3 + δ / 3) := by
    rwa [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h3).trans_lt (by linarith)
end UnitaryTraceFormula.PeriodisationDensity
end
end
section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.LpHilbertSchmidt
variable {X : Type} [MeasurableSpace X] {ν : Measure X}
theorem lp_norm_sq (f : Lp ℂ 2 ν) : ‖f‖ ^ 2 = ∫ x, ‖(f : X → ℂ) x‖ ^ 2 ∂ν := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  simp only [inner_self_eq_norm_sq_to_K] at h
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖(f : X → ℂ) x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    exact h
  exact_mod_cast h1
theorem lp_sum {ι : Type} (s : Finset ι) (c : ι → ℂ) (g : ι → Lp ℂ 2 ν) :
    ((∑ j ∈ s, c j • g j : Lp ℂ 2 ν) : X → ℂ) =ᵐ[ν] fun x => ∑ j ∈ s, c j * (g j : X → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 ν
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • g a) (∑ j ∈ s, c j • g j), Lp.coeFn_smul (c a) (g a), ih] with x h1 h2 h3
    rw [h1, Finset.sum_insert ha, Pi.add_apply, h2, h3]
    rfl
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
theorem hs1 [IsFiniteMeasure ν] (T : V →ₗ[ℂ] Lp ℂ 2 ν) {β : ℝ} (b0 : 0 ≤ β)
    (h : ∀ u, ∀ᵐ x ∂ν, ‖(T u : X → ℂ) x‖ ≤ β * ‖u‖) (s : Finset ℕ) (e : ℕ → V)
    (he : ∀ j ∈ s, ∀ k ∈ s, ⟪e j, e k⟫_ℂ = if j = k then 1 else 0) :
    ∑ j ∈ s, ‖T (e j)‖ ^ 2 ≤ β ^ 2 * ν.real Set.univ := by
  classical
  let v : s → V := fun j => e j
  have ov : Orthonormal ℂ v := orthonormal_iff_ite.2 fun i j => by
    show ⟪e i, e j⟫_ℂ = _
    rw [he i i.2 j j.2]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  let f : s → X → ℂ := fun j => (T (v j) : X → ℂ)
  obtain ⟨D₀, hc, hd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℂ s)
  have nw : ∀ c : EuclideanSpace ℂ s, ‖∑ j, c j • v j‖ = ‖c‖ := fun c => by
    have e1 := ov.inner_sum (fun j => c j) (fun j => c j) Finset.univ
    have e2 : ‖∑ j, c j • v j‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have e3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ j, c j • v j)
      rw [e1] at e3
      have e4 : ∀ j, conj (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := fun j => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [e4] at e3
      have : ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) = ((‖∑ j, c j • v j‖ ^ 2 : ℝ) : ℂ) := by
        push_cast at e3 ⊢
        exact e3
      exact_mod_cast this.symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e2
  have key : ∀ c : EuclideanSpace ℂ s, ∀ᵐ x ∂ν, ‖∑ j, c j * f j x‖ ≤ β * ‖c‖ := fun c => by
    have e1 := lp_sum (ν := ν) Finset.univ (fun j => c j) (fun j => T (v j))
    have e2 := h (∑ j, c j • v j)
    rw [nw, map_sum] at e2
    simp only [map_smul] at e2
    filter_upwards [e1, e2] with x h1 h2
    rwa [h1] at h2
  have ae1 : ∀ᵐ x ∂ν, ∀ c ∈ D₀, ‖∑ j, c j * f j x‖ ≤ β * ‖c‖ := (ae_ball_iff hc).2 fun c _ => key c
  have ae2 : ∀ᵐ x ∂ν, ∑ j, ‖f j x‖ ^ 2 ≤ β ^ 2 := by
    filter_upwards [ae1] with x hx
    have cl : IsClosed {c : EuclideanSpace ℂ s | ‖∑ j, c j * f j x‖ ≤ β * ‖c‖} := by
      refine isClosed_le ?_ (by fun_prop)
      refine continuous_norm.comp (continuous_finsetSum _ fun j _ => ?_)
      exact (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.mul continuous_const
    have all : ∀ c : EuclideanSpace ℂ s, ‖∑ j, c j * f j x‖ ≤ β * ‖c‖ := fun c =>
      cl.closure_subset_iff.2 hx (hd c)
    set S := ∑ j, ‖f j x‖ ^ 2
    have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
    have := all (WithLp.toLp 2 fun j => conj (f j x))
    have e1 : ∑ j, (WithLp.toLp 2 fun j => conj (f j x) : EuclideanSpace ℂ s) j * f j x = (S : ℂ) := by
      simp only [S]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      show conj (f j x) * f j x = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have e2 : ‖(WithLp.toLp 2 fun j => conj (f j x) : EuclideanSpace ℂ s)‖ = Real.sqrt S := by
      rw [EuclideanSpace.norm_eq]
      simp [S]
    rw [e1, e2, Complex.norm_real, Real.norm_of_nonneg S0] at this
    have q := Real.sq_sqrt S0
    by_cases hS : Real.sqrt S = 0
    · rw [hS] at q; nlinarith
    · have p : 0 < Real.sqrt S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hS)
      have : Real.sqrt S ≤ β := by
        have : Real.sqrt S * Real.sqrt S ≤ β * Real.sqrt S := by nlinarith
        exact le_of_mul_le_mul_right this p
      nlinarith
  have i1 : ∀ j, Integrable (fun x => ‖f j x‖ ^ 2) ν := fun j =>
    (Lp.memLp (T (v j))).integrable_norm_pow (by norm_num)
  have e0 : ∑ j ∈ s, ‖T (e j)‖ ^ 2 = ∫ x, ∑ j, ‖f j x‖ ^ 2 ∂ν := by
    rw [integral_finsetSum _ fun j _ => i1 j, ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun j _ => lp_norm_sq _
  rw [e0]
  calc _ ≤ ∫ x, β ^ 2 ∂ν := integral_mono_ae (integrable_finsetSum _ fun j _ => i1 j) (integrable_const _) ae2
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
theorem hs2 [CompleteSpace V] (S : V →L[ℂ] V) {b : ℝ} (h : HilbertSchmidtNormSqLe (ContinuousLinearMap.adjoint S) b) : HilbertSchmidtNormSqLe S b := by
  classical
  intro s e he
  let v : s → V := fun j => e j
  have ov : Orthonormal ℂ v := orthonormal_iff_ite.2 fun i j => by
    show ⟪e i, e j⟫_ℂ = _
    rw [he i i.2 j j.2]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  let F : Submodule ℂ V := Submodule.span ℂ (Set.range fun j : s => S (v j))
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let f := stdOrthonormalBasis ℂ F
  set m := Module.finrank ℂ F
  let e' : ℕ → V := fun k => if hk : k < m then (f ⟨k, hk⟩ : V) else 0
  have he' : ∀ j ∈ Finset.range m, ∀ k ∈ Finset.range m, ⟪e' j, e' k⟫_ℂ = if j = k then 1 else 0 := fun j hj k hk => by
    have a := Finset.mem_range.1 hj
    have b' := Finset.mem_range.1 hk
    simp only [e', dif_pos a, dif_pos b']
    have := orthonormal_iff_ite.1 f.orthonormal ⟨j, a⟩ ⟨k, b'⟩
    simpa [Fin.ext_iff] using this
  have H := h (Finset.range m) e' he'
  rw [Finset.sum_range] at H
  have e1 : ∀ j : s, ‖S (v j)‖ ^ 2 = ∑ k, ‖⟪(f k : V), S (v j)⟫_ℂ‖ ^ 2 := fun j => by
    have mem : S (v j) ∈ F := Submodule.subset_span ⟨j, rfl⟩
    have := f.sum_sq_norm_inner_right (⟨S (v j), mem⟩ : F)
    simpa using this.symm
  have e2 : ∀ k : Fin m, ∑ j : s, ‖⟪(f k : V), S (v j)⟫_ℂ‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint S (f k : V)‖ ^ 2 := fun k => by
    have := ov.sum_inner_products_le (x := ContinuousLinearMap.adjoint S (f k : V)) (s := Finset.univ)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) this
    rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, RCLike.norm_conj]
  calc ∑ j ∈ s, ‖S (e j)‖ ^ 2 = ∑ j : s, ‖S (v j)‖ ^ 2 := (Finset.sum_coe_sort s _).symm
    _ = ∑ k, ∑ j : s, ‖⟪(f k : V), S (v j)⟫_ℂ‖ ^ 2 := by
      simp only [e1]
      exact Finset.sum_comm
    _ ≤ ∑ k, ‖ContinuousLinearMap.adjoint S (f k : V)‖ ^ 2 := Finset.sum_le_sum fun k _ => e2 k
    _ ≤ b := by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) H
      simp [e', k.2]
end TwistedTraceFormula.S.LpHilbertSchmidt
end
end
section
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.PlacewiseFubini
open LocalHarmonicAnalysis TwistedTraceFormula.S
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
def tl (m : ℕ) : (Fin m → G) →* (Fin (m + 1) → G) where
  toFun y := Fin.cons 1 y
  map_one' := by ext i; cases i using Fin.cases <;> simp
  map_mul' a b := by ext i; cases i using Fin.cases <;> simp
theorem continuous_tl (m : ℕ) : Continuous (tl m : (Fin m → G) → (Fin (m + 1) → G)) :=
  continuous_pi fun i => by
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact continuous_apply i
theorem cons_eq {m : ℕ} (g : G) (x : Fin m → G) : (Fin.cons g x : Fin (m + 1) → G) = Pi.mulSingle 0 g * tl m x := by
  ext i; cases i using Fin.cases <;> simp [tl]
theorem tl_mulSingle {m : ℕ} (i : Fin m) (g : G) : tl m (Pi.mulSingle i g) = Pi.mulSingle i.succ g := by
  ext j; cases j using Fin.cases with
  | zero => simp [tl, (Fin.succ_ne_zero i).symm]
  | succ j => simp [tl, Pi.mulSingle_apply]
theorem continuous_prod_fin_apply {m : ℕ} {b : Fin m → G → ℂ} (hb : ∀ i, Continuous (b i)) : Continuous fun x : Fin m → G => ∏ i, b i (x i) :=
  continuous_finsetProd _ fun i _ => (hb i).comp (continuous_apply i)
theorem hasCompactSupport_prod_fin_apply {m : ℕ} {b : Fin m → G → ℂ} (hb : ∀ i, HasCompactSupport (b i)) : HasCompactSupport fun x : Fin m → G => ∏ i, b i (x i) :=
  HasCompactSupport.intro (isCompact_univ_pi fun i => hb i) fun x hx => by
    obtain ⟨i, -, hi⟩ : ∃ i, i ∈ Set.univ ∧ x i ∉ tsupport (b i) := by
      by_contra c
      exact hx fun i _ => by_contra fun h => c ⟨i, Set.mem_univ _, h⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)
variable (μ : Measure G) [μ.IsHaarMeasure]
theorem fold_pi (m : ℕ) (σ : UnitaryContinuousRep (Fin m → G)) (b : Fin m → G → ℂ) (hc : ∀ i, Continuous (b i)) (hs : ∀ i, HasCompactSupport (b i))
    (y : σ.E) : ∫ x, (∏ i, b i (x i)) • σ.ρ x y ∂(Measure.pi fun _ => μ) =
      (List.finRange m).foldr (fun i w => ∫ g, b i g • σ.ρ (Pi.mulSingle i g) w ∂μ) y := by
  induction m with
  | zero =>
    rw [Measure.pi_of_empty]
    have h0 : (fun a => isEmptyElim a : Fin 0 → G) = 1 := Subsingleton.elim _ _
    have h1 : σ.ρ (1 : Fin 0 → G) = 1 := map_one σ.ρ
    simp only [List.finRange_zero, List.foldr_nil, Finset.univ_eq_empty, Finset.prod_empty, one_smul, integral_dirac]
    rw [h0, h1]
    rfl
  | succ m ih =>
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => G) 0
    let F : (Fin (m + 1) → G) → σ.E := fun x => (∏ i, b i (x i)) • σ.ρ x y
    have cF : Continuous F := (continuous_prod_fin_apply hc).smul (σ.cont y)
    have sF : HasCompactSupport F := (hasCompactSupport_prod_fin_apply hs).smul_right
    have iF : Integrable F (Measure.pi fun _ => μ) := cF.integrable_of_hasCompactSupport sF
    let σ' := restrictUnitaryRep σ (tl m) (continuous_tl m)
    let b' : Fin m → G → ℂ := fun i => b i.succ
    let c' : (Fin m → G) → ℂ := fun x => ∏ i, b' i (x i)
    let F' : (Fin m → G) → σ.E := fun x => c' x • σ.ρ (tl m x) y
    have cF' : Continuous F' := (continuous_prod_fin_apply fun i => hc _).smul ((σ.cont y).comp (continuous_tl m))
    have sF' : HasCompactSupport F' := (hasCompactSupport_prod_fin_apply fun i => hs _).smul_right
    have iF' : Integrable F' (Measure.pi fun _ => μ) := cF'.integrable_of_hasCompactSupport sF'
    have I := ih σ' b' (fun i => hc _) (fun i => hs _) y
    have e1 : ∀ g, ∫ x', F (e.symm (g, x')) ∂(Measure.pi fun _ => μ) = b 0 g • σ.ρ (Pi.mulSingle 0 g) (∫ x', F' x' ∂(Measure.pi fun _ => μ)) := fun g => by
      have e2 : ∀ x' : Fin m → G, F (e.symm (g, x')) = b 0 g • (σ.ρ (Pi.mulSingle 0 g)) (F' x') := fun x' => by
        have e3 : e.symm (g, x') = Fin.cons g x' := by
          simp [e, MeasurableEquiv.piFinSuccAbove]
          rfl
        have rm : ∀ a b v, σ.ρ (a * b) v = σ.ρ a (σ.ρ b v) := fun a b v => by rw [map_mul]; rfl
        simp only [F, F', e3, cons_eq, rm, Fin.prod_univ_succ, map_smul, smul_smul, c', b']
        simp [tl]
      simp only [e2]
      rw [integral_smul]
      congr 1
      exact ((σ.ρ (Pi.mulSingle 0 g)).toContinuousLinearEquiv : σ.E →L[ℂ] σ.E).integral_comp_comm iF'
    rw [← (mp.symm e).integral_comp' F,
      integral_prod (fun p => F (e.symm p)) ((mp.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 iF)]
    simp only [e1]
    have I' : ∫ x', F' x' ∂(Measure.pi fun _ => μ) = (List.finRange m).foldr
        (fun i w => ∫ g, b i.succ g • σ.ρ (Pi.mulSingle i.succ g) w ∂μ) y := by
      refine I.trans ?_
      congr 1
      funext i w
      refine integral_congr_ae (.of_forall fun g => ?_)
      show b i.succ g • σ.ρ (tl m (Pi.mulSingle i g)) w = _
      rw [tl_mulSingle]
    rw [I', List.finRange_succ, List.foldr_cons, List.foldr_map]
section ten
variable {X Y H : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
theorem op_prod_kernel_eq_smul (ν : Measure X) [ν.IsHaarMeasure] (lam : Measure Y) [lam.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (τ : X × Y ≃ₜ* H) (π : UnitaryContinuousRep H) : ∃ c : ℂ, ∀ (a : X → ℂ) (f : Y → ℂ), Continuous a → HasCompactSupport a →
      Continuous f → HasCompactSupport f → ∀ v : π.E,
      ∫ x, a x • π.ρ (τ (x, 1)) (∫ y, f y • π.ρ (τ (1, y)) v ∂lam) ∂ν =
        c • SimpleTraceFormula.Op π μH (fun z => a (τ.symm z).1 * f (τ.symm z).2) v := by
  have hQ : (Measure.map τ (ν.prod lam)).IsHaarMeasure := τ.isHaarMeasure_map (ν.prod lam)
  set Q := Measure.map τ (ν.prod lam)
  set r := Measure.haarScalarFactor μH Q
  have er : μH = r • Q := Measure.isMulLeftInvariant_eq_smul μH Q
  have r0 : r ≠ 0 := fun h => by
    have : μH = 0 := by rw [er, h, zero_smul]
    exact NeZero.ne μH this
  have rc : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r0
  refine ⟨((r : ℝ) : ℂ)⁻¹, fun a f ac as fc fs v => ?_⟩
  let h : H → ℂ := fun z => a (τ.symm z).1 * f (τ.symm z).2
  have hc : Continuous h := (ac.comp (continuous_fst.comp τ.symm.continuous)).mul (fc.comp (continuous_snd.comp τ.symm.continuous))
  have cs : HasCompactSupport h := HasCompactSupport.intro ((as.prod fs).image τ.continuous) fun z hz => by
    have : τ.symm z ∉ tsupport a ×ˢ tsupport f := fun m => hz ⟨_, m, τ.apply_symm_apply z⟩
    rw [Set.mem_prod, not_and_or] at this
    rcases this with t | t
    · simp [h, image_eq_zero_of_notMem_tsupport t]
    · simp [h, image_eq_zero_of_notMem_tsupport t]
  have ih : Integrable h μH := hc.integrable_of_hasCompactSupport cs
  let Ff : Y → π.E := fun y => f y • π.ρ (τ (1, y)) v
  have cFf : Continuous Ff := fc.smul ((π.cont v).comp (τ.continuous.comp (by fun_prop)))
  have iFf : Integrable Ff lam := cFf.integrable_of_hasCompactSupport fs.smul_right
  let F : X × Y → π.E := fun p => (a p.1 * f p.2) • π.ρ (τ p) v
  have cF : Continuous F := ((ac.comp continuous_fst).mul (fc.comp continuous_snd)).smul ((π.cont v).comp τ.continuous)
  have sF : HasCompactSupport F := HasCompactSupport.intro (as.prod fs) fun p hp => by
    rw [Set.mem_prod, not_and_or] at hp
    rcases hp with t | t
    · simp [F, image_eq_zero_of_notMem_tsupport t]
    · simp [F, image_eq_zero_of_notMem_tsupport t]
  have iF : Integrable F (ν.prod lam) := cF.integrable_of_hasCompactSupport sF
  have e0 : ∫ z, h z • π.ρ z v ∂μH = (r : ℝ) • ∫ z, h z • π.ρ z v ∂Q := by
    conv_lhs => rw [er]
    exact integral_smul_nnreal_measure _ r
  have e1 : ∫ z, h z • π.ρ z v ∂Q = ∫ p, F p ∂(ν.prod lam) := by
    refine (τ.toHomeomorph.measurableEmbedding.integral_map (fun z => h z • π.ρ z v)).trans ?_
    refine integral_congr_ae (.of_forall fun p => ?_)
    show h (τ p) • π.ρ (τ p) v = _
    simp [h, F]
  have e2 : ∀ x, ∫ y, F (x, y) ∂lam = a x • π.ρ (τ (x, 1)) (∫ y, Ff y ∂lam) := fun x => by
    have e3 : ∀ y, F (x, y) = a x • π.ρ (τ (x, 1)) (Ff y) := fun y => by
      have : (x, y) = ((x, 1) : X × Y) * (1, y) := by simp
      have rm : π.ρ (τ (x, y)) v = π.ρ (τ (x, 1)) (π.ρ (τ (1, y)) v) := by
        rw [this, map_mul, map_mul]
        rfl
      simp only [F, Ff, map_smul, smul_smul, rm]
    simp only [e3]
    rw [integral_smul]
    congr 1
    exact ((π.ρ (τ (x, 1))).toContinuousLinearEquiv : π.E →L[ℂ] π.E).integral_comp_comm iFf
  rw [SimpleTraceFormula.SimpleTraceFormulaKernel.Op_eq π ih v, e0, e1, integral_prod F iF]
  simp only [e2]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  simp [rc]
  rfl
end ten
end TwistedTraceFormula.S.PlacewiseFubini
end
end
section
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
open MeasureTheory Filter NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.PlacewiseFubini
open LocalHarmonicAnalysis TwistedTraceFormula.S UnitaryTraceFormula UnitaryBaseChange
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (μ : Measure (GC (n + 1)))
attribute [local instance] complexPlaceLinearOrder
theorem op_eq' {H : Type} [Group H] [TopologicalSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (π : UnitaryContinuousRep H) (m : Measure H) {a : H → ℂ} (h : Integrable a m) (v : π.E) : SimpleTraceFormula.Op π m a v = ∫ x, a x • π.ρ x v ∂m := by
  rw [SimpleTraceFormula.Op, dif_pos h]
  rfl
theorem foldr_congr' {α β : Type} {f g : α → β → β} (l : List α) (h : ∀ a ∈ l, ∀ b, f a b = g a b) (w : β) :
    l.foldr f w = l.foldr g w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h a (by simp)]
def ComplexPlaceScalarOperator (i : (A0 E n).I) (b : GC (n + 1) → ℂ) : (L2A d).E →L[ℂ] (L2A d).E :=
  SimpleTraceFormula.Op (restrictUnitaryRep (L2A d) (jP d i) (continuous_jP d i)) μ b
theorem complexPlaceScalarOperator_eq_integral (i) {b : GC (n + 1) → ℂ} (hb : Integrable b μ) (w) :
    ComplexPlaceScalarOperator d μ i b w = ∫ x, b x • (L2A d).ρ (jP d i x) w ∂μ :=
  op_eq' (restrictUnitaryRep (L2A d) (jP d i) (continuous_jP d i)) μ hb w
theorem placeKernelOperator_X (i) (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hB : ∀ P Q, Integrable (fun x => B x P Q) μ) (c : GlobalCochainSpace d δ) (p : IxC E n δ) :
    placeKernelOperator d μ i B c p = ∑ r, ComplexPlaceScalarOperator d μ i (fun x => B x (p i) r) (c (Function.update p i r)) := by
  have hi : ∀ q : CochainIndex (n + 1) (δ i), Integrable (fun x => B x (p i) q • (L2A d).ρ (jP d i x) (c (Function.update p i q))) μ :=
    fun q => (restrictUnitaryRep (L2A d) (jP d i) (continuous_jP d i)).op_int (hB _ _) _
  refine (integral_finsetSum _ fun q _ => hi q).trans ?_
  exact Finset.sum_congr rfl fun q _ => (complexPlaceScalarOperator_eq_integral d μ i (hB _ _) _).symm
def IndicesAgreeingOff (l : List (A0 E n).I) (p : IxC E n δ) : Finset (IxC E n δ) := Finset.univ.filter fun q => ∀ j, j ∉ l → q j = p j
def Fl (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (l : List (A0 E n).I) (p q : IxC E n δ) (w : (L2A d).E) : (L2A d).E :=
  l.foldr (fun i w => ComplexPlaceScalarOperator d μ i (fun x => B i x (p i) (q i)) w) w
theorem fold_eq (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hB : ∀ i P Q, Integrable (fun x => B i x P Q) μ)
    (l : List (A0 E n).I) (nd : l.Nodup) (y : GlobalCochainSpace d δ) (p : IxC E n δ) :
    (l.foldr (fun i y => placeKernelOperator d μ i (B i) y) y) p = ∑ q ∈ IndicesAgreeingOff l p, Fl d μ B l p q (y q) := by
  induction l generalizing p with
  | nil =>
    have : IndicesAgreeingOff ([] : List (A0 E n).I) p = {p} := by
      ext q
      simp only [IndicesAgreeingOff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext fun j => h j (by simp), fun h j _ => by rw [h]⟩
    rw [this]
    simp [Fl]
  | cons i l ih =>
    obtain ⟨hi, nd'⟩ := List.nodup_cons.1 nd
    rw [List.foldr_cons, placeKernelOperator_X d μ i (B i) (hB i)]
    have e1 : ∀ r, ComplexPlaceScalarOperator d μ i (fun x => B i x (p i) r) ((l.foldr (fun i y => placeKernelOperator d μ i (B i) y) y) (Function.update p i r)) =
        ∑ q ∈ IndicesAgreeingOff (i :: l) p with q i = r, Fl d μ B (i :: l) p q (y q) := fun r => by
      rw [ih nd', map_sum]
      have es : IndicesAgreeingOff l (Function.update p i r) = (IndicesAgreeingOff (i :: l) p).filter fun q => q i = r := by
        ext q
        simp only [IndicesAgreeingOff, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, not_or]
        constructor
        · intro h
          refine ⟨fun j hj => ?_, by simpa using h i hi⟩
          simpa [Function.update_of_ne hj.1] using h j hj.2
        · rintro ⟨h1, h2⟩ j hj
          by_cases e : j = i
          · subst e; simpa using h2
          · simpa [Function.update_of_ne e] using h1 j ⟨e, hj⟩
      rw [es]
      refine Finset.sum_congr rfl fun q hq => ?_
      have qi := (Finset.mem_filter.1 hq).2
      simp only [Fl, List.foldr_cons, qi]
      congr 1
      refine foldr_congr' _ (fun j hj w => ?_) _
      have : j ≠ i := fun e => hi (e ▸ hj)
      simp [Function.update_of_ne this]
    simp only [e1]
    exact Finset.sum_fiberwise _ _ _
end TwistedTraceFormula.S.PlacewiseFubini
end
end
section
open scoped InnerProductSpace ComplexConjugate ENNReal Topology Classical Matrix.Norms.Operator
open MeasureTheory Filter NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.PlacewiseFubini
open LocalHarmonicAnalysis TwistedTraceFormula.S UnitaryTraceFormula UnitaryBaseChange
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (μ : Measure (GC (n + 1)))
attribute [local instance] complexPlaceLinearOrder
def rr {m : ℕ} {I G : Type} [Group G] [TopologicalSpace G] (e : Fin m ≃ I) : (Fin m → G) ≃ₜ* (I → G) where
  toFun x i := x (e.symm i)
  invFun y k := y (e k)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _
def placesProdFiniteEquiv {m : ℕ} (e : Fin m ≃ (A0 E n).I) : (Fin m → GC (n + 1)) × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) ≃ₜ* d.g.H where
  toFun p := d.g.e.symm (rr e p.1, p.2)
  invFun z := ((rr e).symm (d.g.e z).1, (d.g.e z).2)
  left_inv p := by simp
  right_inv z := by simp
  map_mul' p q := by
    rw [← map_mul]
    simp
  continuous_toFun := d.g.e.symm.continuous.comp (((rr e).continuous.comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := (((rr e).symm.continuous.comp (continuous_fst.comp d.g.e.continuous)).prodMk (continuous_snd.comp d.g.e.continuous))
def hK (b : (A0 E n).I → GC (n + 1) → ℂ) (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) : d.g.H → ℂ :=
  fun x => (∏ i, b i ((d.g.e x).1 i)) * φ (d.g.e x).2
set_option maxHeartbeats 1000000 in
theorem K_id (hμ : μ.IsHaarMeasure) (l : List (A0 E n).I) (nd : l.Nodup) (hl : ∀ i, i ∈ l) : ∃ κ : ℂ,
    ∀ (b : (A0 E n).I → GC (n + 1) → ℂ) (bc : ∀ i, Continuous (b i)) (bs : ∀ i, HasCompactSupport (b i))
      (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (fc : Continuous φ) (fs : HasCompactSupport φ) (w : (L2A d).E),
      l.foldr (fun i w => ComplexPlaceScalarOperator d μ i (b i) w) (SimpleTraceFormula.Op (L2f d) d.μf φ w) = κ • SimpleTraceFormula.Op (L2A d) d.g.μ (hK d b φ) w := by
  have := d.lgF
  have := d.hf
  have := hμ
  have i1 : SecondCountableTopology (GC (n + 1)) := SymplecticTransfer.glSecondCountable
  have hsf : SigmaFinite μ := inferInstance
  have hp : (Measure.pi fun _ : Fin l.length => μ).IsHaarMeasure := Measure.pi.isHaarMeasure _
  let e : Fin l.length ≃ (A0 E n).I := nd.getEquivOfForallMemList l hl
  obtain ⟨c, hc⟩ := op_prod_kernel_eq_smul (Measure.pi fun _ : Fin l.length => μ) d.μf d.g.μ (placesProdFiniteEquiv d e) (L2A d)
  refine ⟨c, fun b bc bs φ fc fs w => ?_⟩
  let a : (Fin l.length → GC (n + 1)) → ℂ := fun x => ∏ k, b (e k) (x k)
  have T := hc a φ (continuous_prod_fin_apply fun k => bc (e k)) (hasCompactSupport_prod_fin_apply fun k => bs (e k)) fc fs w
  let hom : (Fin l.length → GC (n + 1)) →* d.g.H := ((placesProdFiniteEquiv d e).toMulEquiv.toMonoidHom).comp (MonoidHom.inl _ _)
  have hcont : Continuous hom := (placesProdFiniteEquiv d e).continuous.comp (continuous_id.prodMk continuous_const)
  let σ := restrictUnitaryRep (L2A d) hom hcont
  let y₀ := ∫ y, φ y • (L2A d).ρ (placesProdFiniteEquiv d e (1, y)) w ∂d.μf
  have F := fold_pi μ l.length σ (fun k => b (e k)) (fun k => bc _) (fun k => bs _) y₀
  have e1 : SimpleTraceFormula.Op (L2f d) d.μf φ w = y₀ := by
    refine (op_eq' (L2f d) d.μf (fc.integrable_of_hasCompactSupport fs) w).trans ?_
    refine integral_congr_ae (.of_forall fun y => ?_)
    have j : Glob.j2 d.g y = placesProdFiniteEquiv d e (1, y) := by
      show d.g.e.symm (1, y) = d.g.e.symm (rr e 1, y)
      rw [map_one]
    exact congrArg (fun z : d.g.H => φ y • (L2A d).ρ z w) j
  have e2 : (List.finRange l.length).map e = l := List.map_get_finRange l
  have e3 : ∀ k w', ComplexPlaceScalarOperator d μ (e k) (b (e k)) w' = ∫ g, b (e k) g • σ.ρ (Pi.mulSingle k g) w' ∂μ := fun k w' => by
    refine (complexPlaceScalarOperator_eq_integral d μ (e k) ((bc _).integrable_of_hasCompactSupport (bs _)) w').trans ?_
    refine integral_congr_ae (.of_forall fun g => ?_)
    have j : jP d (e k) g = hom (Pi.mulSingle k g) := by
      show d.g.e.symm (Pi.mulSingle (e k) g, 1) = d.g.e.symm (rr e (Pi.mulSingle k g), 1)
      congr 2
      funext i
      show _ = (Pi.mulSingle k g : Fin l.length → GC (n + 1)) (e.symm i)
      by_cases h : i = e k
      · subst h; simp
      · have : e.symm i ≠ k := fun q => h (by rw [← q]; simp)
        simp [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne this]
    exact congrArg (fun z : d.g.H => b (e k) g • (L2A d).ρ z w') j
  have e4 : l.foldr (fun i w => ComplexPlaceScalarOperator d μ i (b i) w) y₀ = (List.finRange l.length).foldr (fun k w => ComplexPlaceScalarOperator d μ (e k) (b (e k)) w) y₀ := by
    conv_lhs => rw [← e2]
    exact List.foldr_map ..
  have e5 : (fun z => a ((placesProdFiniteEquiv d e).symm z).1 * φ ((placesProdFiniteEquiv d e).symm z).2) = hK d b φ := by
    funext z
    show (∏ k, b (e k) ((d.g.e z).1 (e k))) * φ (d.g.e z).2 = (∏ i, b i ((d.g.e z).1 i)) * φ (d.g.e z).2
    rw [Equiv.prod_comp e fun i => b i ((d.g.e z).1 i)]
  rw [e1, e4, ← e5, ← T]
  refine Eq.trans ?_ F.symm
  exact foldr_congr' _ (fun k _ w' => e3 k w') _
set_option maxHeartbeats 1000000 in
theorem A_rep (hμ : μ.IsHaarMeasure) {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hB : ∀ i, Ker (w i) (B i))
    {φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) {A : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hA : opB d μ B φ A) :
    ∃ κ : ℂ, ∀ (c : GlobalCochainSpace d δ) (p : IxC E n δ), A c p = ∑ q, κ • SimpleTraceFormula.Op (L2A d) d.g.μ (hK d (fun i x => B i x (p i) (q i)) φ) (c q) := by
  let l : List (A0 E n).I := Finset.univ.sort (· ≤ ·)
  have nd : l.Nodup := Finset.sort_nodup _ _
  have hl : ∀ i, i ∈ l := fun i => (Finset.mem_sort _).2 (Finset.mem_univ i)
  obtain ⟨κ, hκ⟩ := K_id d μ hμ l nd hl
  refine ⟨κ, fun c p => ?_⟩
  have hc : ∀ i P Q, Continuous fun x => B i x P Q := fun i P Q => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨F, hF, e⟩ := (hB i).sm P Q x
    have : ContinuousAt (fun y : GC (n + 1) => F (y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) x :=
      (hF.continuous.comp Units.continuous_val).continuousAt
    exact this.congr (e.mono fun y hy => hy.symm)
  have hs : ∀ i P Q, HasCompactSupport fun x => B i x P Q := fun i P Q =>
    (hB i).cs.comp_left (g := fun M : CochainMatrix (n + 1) (δ i) => M P Q) rfl
  rw [hA c, fold_eq d μ B (fun i P Q => ker_int (hB i) hμ P Q) l nd _ p]
  have es : IndicesAgreeingOff l p = Finset.univ := Finset.filter_true_of_mem fun q _ j hj => absurd (hl j) hj
  rw [es]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact hκ _ (fun i => hc i _ _) (fun i => hs i _ _) φ hφ.1.continuous hφ.2 (c q)
end TwistedTraceFormula.S.PlacewiseFubini
end
end
section
open scoped InnerProductSpace ComplexConjugate ENNReal Topology Classical Matrix.Norms.Operator
open MeasureTheory Filter NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.PlacewiseFubini
open LocalHarmonicAnalysis TwistedTraceFormula.S UnitaryTraceFormula UnitaryBaseChange
section ext
variable {N : ℕ}
def emb (g : GC N) : Fin N → Fin N → ℂ := fun i j => g.val i j
theorem emb_open : Topology.IsOpenEmbedding (emb : GC N → _) := by
  have h1 : Topology.IsEmbedding (Units.val : GC N → Matrix (Fin N) (Fin N) ℂ) := LocalHarmonicAnalysis.NumberFieldFlath.val_emb
  have h2 : IsOpen (Set.range (Units.val : GC N → Matrix (Fin N) (Fin N) ℂ)) := by
    have : Set.range (Units.val : GC N → Matrix (Fin N) (Fin N) ℂ) = {M | M.det ≠ 0} := by
      ext M
      constructor
      · rintro ⟨u, rfl⟩
        exact ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero
      · intro h
        exact ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
    rw [this]
    exact isOpen_ne_fun (continuous_id.matrix_det) continuous_const
  exact ⟨h1, h2⟩
theorem contDiff_matrix_of : ContDiff ℝ (⊤ : ℕ∞) (fun Y : Fin N → Fin N → ℂ => (Matrix.of Y : Matrix (Fin N) (Fin N) ℂ)) := by
  let L : (Fin N → Fin N → ℂ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun Y => Matrix.of Y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).contDiff
theorem glob_ext {b : GC N → ℂ} (hl : ∀ x, ∃ F : Matrix (Fin N) (Fin N) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ᶠ y in 𝓝 x, b y = F (y : Matrix (Fin N) (Fin N) ℂ)) (cs : HasCompactSupport b) :
    ∃ Ψ : (Fin N → Fin N → ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ ∀ g : GC N, b g = Ψ (emb g) := by
  let Ψ : (Fin N → Fin N → ℂ) → ℂ := fun Y => if h : ∃ g, emb g = Y then b h.choose else 0
  have e0 : ∀ g : GC N, Ψ (emb g) = b g := fun g => by
    have h : ∃ g', emb g' = emb g := ⟨g, rfl⟩
    simp only [Ψ, dif_pos h]
    rw [emb_open.injective h.choose_spec]
  refine ⟨Ψ, contDiff_iff_contDiffAt.2 fun Y => ?_, fun g => (e0 g).symm⟩
  by_cases hY : ∃ g, emb g = Y
  · obtain ⟨x, rfl⟩ := hY
    obtain ⟨F, hF, e⟩ := hl x
    have c := (hF.comp contDiff_matrix_of).contDiffAt (x := emb x)
    refine c.congr_of_eventuallyEq ?_
    have := emb_open.isOpenMap.image_mem_nhds e
    filter_upwards [this] with Y' h'
    obtain ⟨y, hy, rfl⟩ := h'
    rw [e0, hy]
    rfl
  · have K := cs.isCompact.image emb_open.continuous
    have : Y ∉ emb '' tsupport b := fun ⟨g, _, h⟩ => hY ⟨g, h⟩
    have hn := K.isClosed.isOpen_compl.mem_nhds this
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hn] with Y' h'
    by_cases hu : ∃ g, emb g = Y'
    · obtain ⟨g, rfl⟩ := hu
      rw [e0]
      exact image_eq_zero_of_notMem_tsupport fun m => h' ⟨g, m, rfl⟩
    · simp only [Ψ, dif_neg hu]
end ext
section ker
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem hasCompactSupport_prod_apply {I G : Type} [Fintype I] [TopologicalSpace G] [T2Space G] {b : I → G → ℂ} (hb : ∀ i, HasCompactSupport (b i)) :
    HasCompactSupport fun x : I → G => ∏ i, b i (x i) :=
  HasCompactSupport.intro (isCompact_univ_pi fun i => hb i) fun x hx => by
    obtain ⟨i, -, hi⟩ : ∃ i, i ∈ Set.univ ∧ x i ∉ tsupport (b i) := by
      by_contra c
      exact hx fun i _ => by_contra fun h => c ⟨i, Set.mem_univ _, h⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)
theorem contDiff_conj_entries {N : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (fun Y : Fin N → Fin N → ℂ => fun i j => conj (Y i j)) := by
  let L : (Fin N → Fin N → ℂ) →ₗ[ℝ] (Fin N → Fin N → ℂ) :=
    { toFun := fun Y i j => conj (Y i j)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  exact (LinearMap.toContinuousLinearMap L).contDiff
theorem smooth_prod_complex_kernels (b : (A0 E n).I → GC (n + 1) → ℂ) (hl : ∀ i x, ∃ F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ᶠ y in 𝓝 x, b i y = F (y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (cs : ∀ i, HasCompactSupport (b i)) :
    SimpleTraceFormula.SmI (K := E) (n := n + 1) fun g => ∏ i, b i (MatrixLatticeDatum.eI (A0 E n) 1 g i) := by
  have h1 : ∀ i, ∃ Ψ : (Fin (n + 1) → Fin (n + 1) → ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
      ∀ g : GC (n + 1), b i (MatrixLatticeDatum.sw (A0 E n) i g) = Ψ (emb g) := fun i => by
    obtain ⟨Ψ, hΨ, e⟩ := glob_ext (hl i) (cs i)
    unfold MatrixLatticeDatum.sw
    split_ifs
    · exact ⟨Ψ, hΨ, fun g => e g⟩
    · refine ⟨fun Y => Ψ fun i j => conj (Y i j), hΨ.comp contDiff_conj_entries, fun g => e _⟩
  choose Ψ hΨ eΨ using h1
  refine ⟨(hasCompactSupport_prod_apply cs).comp_homeomorph (MatrixLatticeDatum.eI (A0 E n) 1).toHomeomorph, fun p => ∏ i, Ψ i (p.2 (MatrixLatticeDatum.wI (A0 E n) i)), ?_, fun g => ?_⟩
  · refine contDiff_prod fun i _ => (hΨ i).comp ?_
    fun_prop
  · refine Finset.prod_congr rfl fun i _ => ?_
    have : MatrixLatticeDatum.eI (A0 E n) 1 g i = MatrixLatticeDatum.sw (A0 E n) i (g.2 (MatrixLatticeDatum.wI (A0 E n) i)) := by
      show (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) i * _ * ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) i)⁻¹ = _
      simp
    rw [this, eΨ]
    rfl
theorem adj_form (b : (A0 E n).I → GC (n + 1) → ℂ) (hl : ∀ i x, ∃ F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ᶠ y in 𝓝 x, b i y = F (y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (cs : ∀ i, HasCompactSupport (b i))
    {φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) : ∃ (a : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1) → ℂ) (f : SimpleTraceFormula.GF E (n + 1) → ℂ), SimpleTraceFormula.SmI a ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f ∧
      SimpleTraceFormula.adj (hK d b φ) = fun x : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) => a x.1 * f x.2 := by
  have lgF := d.hS.lgF
  have ha := smooth_prod_complex_kernels b hl cs
  let a₀ : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1) → ℂ := fun g => ∏ i, b i (MatrixLatticeDatum.eI (A0 E n) 1 g i)
  let f₀ : SimpleTraceFormula.GF E (n + 1) → ℂ := fun g => φ ((e0 E (n + 1)).symm g)
  refine ⟨fun x => conj (a₀ x⁻¹), fun y => conj (f₀ y⁻¹), (d.hS.smoothInverse a₀ ha).2.1, ⟨?_, ?_⟩, ?_⟩
  · refine IsLocallyConstant.comp (hφ.1.comp_continuous ?_) _
    exact (e0 E (n + 1)).symm.continuous.comp continuous_inv
  · have := hφ.2.comp_homeomorph ((Homeomorph.inv (SimpleTraceFormula.GF E (n + 1))).trans (e0 E (n + 1)).symm.toHomeomorph)
    exact this.comp_left (g := conj) (map_zero _)
  · funext x
    show conj (a₀ (x⁻¹).1 * f₀ (x⁻¹).2) = _
    rw [map_mul]
    rfl
end ker
end TwistedTraceFormula.S.PlacewiseFubini
end
end
section
open scoped InnerProductSpace ComplexConjugate ENNReal Topology Classical Matrix.Norms.Operator
open MeasureTheory Filter NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CoordinatewiseAdjoints
open LocalHarmonicAnalysis TwistedTraceFormula.S UnitaryTraceFormula UnitaryBaseChange
section abs
variable {ι : Type} [Fintype ι] {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
theorem adj_mat (T : ι → ι → L →L[ℂ] L) (A : PiLp 2 (fun _ : ι => L) →L[ℂ] PiLp 2 (fun _ : ι => L))
    (hA : ∀ c p, A c p = ∑ q, T p q (c q)) (v : PiLp 2 (fun _ : ι => L)) (q : ι) :
    ContinuousLinearMap.adjoint A v q = ∑ p, ContinuousLinearMap.adjoint (T p q) (v p) := by
  let W : PiLp 2 (fun _ : ι => L) := WithLp.toLp 2 fun q => ∑ p, ContinuousLinearMap.adjoint (T p q) (v p)
  have e : ContinuousLinearMap.adjoint A v = W := ext_inner_left ℂ fun c => by
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    simp only [hA, W, sum_inner, inner_sum, ContinuousLinearMap.adjoint_inner_right]
    exact Finset.sum_comm
  rw [e]
theorem cwL_apply₂ (M : L →L[ℂ] L) (c : PiLp 2 (fun _ : ι => L)) (q : ι) : cwL ι M c q = M (c q) := rfl
theorem adjoint_cwL_of_symmetric {M : L →L[ℂ] L} (h : ∀ u v, ⟪M u, v⟫_ℂ = ⟪u, M v⟫_ℂ) : ContinuousLinearMap.adjoint (cwL ι M) = cwL ι M := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun q _ => h _ _
theorem proj_facts {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (W : Submodule ℂ V) (P : V →L[ℂ] V)
    (h1 : ∀ c, P c ∈ W) (h3 : ∀ c, c - P c ∈ Wᗮ) : ContinuousLinearMap.adjoint P = P ∧ ∀ u, ‖P u‖ ≤ ‖u‖ := by
  have s : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := fun x y => by
    have a : ⟪P x, y - P y⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal (h1 x) (h3 y)
    have b : ⟪x - P x, P y⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal (h1 y) (h3 x)
    rw [inner_sub_right, sub_eq_zero] at a
    rw [inner_sub_left, sub_eq_zero] at b
    rw [a, b]
  refine ⟨((ContinuousLinearMap.eq_adjoint_iff _ _).2 s).symm, fun u => ?_⟩
  have o : ⟪P u, u - P u⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal (h1 u) (h3 u)
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o
  rw [add_sub_cancel] at this
  have h0 : ‖P u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u - P u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h0
end abs
theorem hsA {ι : Type} [Fintype ι] {L X : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] (j : L →ₗ[ℂ] Lp ℂ 2 ν) (hj : ∀ x, ‖j x‖ = ‖x‖)
    (R : PiLp 2 (fun _ : ι => L) →L[ℂ] PiLp 2 (fun _ : ι => L)) {β : ℝ} (b0 : 0 ≤ β)
    (h : ∀ u q, ∀ᵐ x ∂ν, ‖(j (R u q) : X → ℂ) x‖ ≤ β * ‖u‖) :
    HilbertSchmidtNormSqLe R (Fintype.card ι * (β ^ 2 * ν.real Set.univ)) := by
  intro s e he
  let T : ι → PiLp 2 (fun _ : ι => L) →ₗ[ℂ] Lp ℂ 2 ν := fun q =>
    { toFun := fun u => j (R u q)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  have H := fun q => TwistedTraceFormula.S.LpHilbertSchmidt.hs1 (T q) b0 (h · q) s e he
  calc ∑ j ∈ s, ‖R (e j)‖ ^ 2 = ∑ j ∈ s, ∑ q, ‖T q (e j)‖ ^ 2 := Finset.sum_congr rfl fun k _ => by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun q _ => by simp [T, hj]
    _ = ∑ q, ∑ j ∈ s, ‖T q (e j)‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ q : ι, β ^ 2 * ν.real Set.univ := Finset.sum_le_sum fun q _ => H q
    _ = _ := by simp
section gj
open SimpleTraceFormula EisensteinContinuation.N
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  (hD : IsFundamentalDomain Γ D μ)
def jS : (LC (∅ : Set (Subgroup H)) hD).E →ₗ[ℂ] Lp ℂ 2 (μ.restrict D) :=
  (LinearMap.range (closedInvariantToLp (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD))).topologicalClosure.subtype
end gj
section glob
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem mul_symm {X : Type} [MeasurableSpace X] {ν : Measure X} {r : X → ℝ} {u v f g : Lp ℂ 2 ν}
    (hf : (f : X → ℂ) =ᵐ[ν] fun x => (r x : ℂ) * (u : X → ℂ) x) (hg : (g : X → ℂ) =ᵐ[ν] fun x => (r x : ℂ) * (v : X → ℂ) x) :
    ⟪f, v⟫_ℂ = ⟪u, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring
theorem inner_symm_of_isMul {g : d.g.H → ℝ} {M : (L2A d).E →L[ℂ] (L2A d).E} (h : IsMul d g M) (u v : (L2A d).E) :
    ⟪M u, v⟫_ℂ = ⟪u, M v⟫_ℂ :=
  mul_symm (h u) (h v)
theorem hsPi {ι : Type} [Fintype ι] (R : PiLp 2 (fun _ : ι => (L2A d).E) →L[ℂ] PiLp 2 (fun _ : ι => (L2A d).E)) {β : ℝ} (b0 : 0 ≤ β)
    (h : ∀ u q, ∀ᵐ x ∂d.g.μ.restrict d.g.D, ‖((R u q).1 : d.g.H → ℂ) x‖ ≤ β * ‖u‖) :
    HilbertSchmidtNormSqLe R (Fintype.card ι * (β ^ 2 * (d.g.μ.restrict d.g.D).real Set.univ)) := by
  have : IsFiniteMeasure (d.g.μ.restrict d.g.D) := ⟨by simpa using d.g.vol⟩
  exact hsA (jS d.g.hD) (fun _ => rfl) R b0 h
end glob
end TwistedTraceFormula.S.CoordinatewiseAdjoints
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
def TwistingIsometryFacts : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n),
  ∃ Iθ : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E, SimpleTraceFormula.IsCompositionOperator ∅ d.g.hD d.g.θ Iθ ∧
    ∀ (F : d.g.H → ℝ) (M : (L2A d).E →L[ℂ] (L2A d).E), Measurable F → (∀ x, F (d.g.θ x) = F x) →
      (∀ γ ∈ d.g.Γ, ∀ x, F (γ * x) = F x) → IsMul d F M →
      ∀ v, M (Iθ v) = Iθ (M v)
def SquareRootMultiplicationOperators : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (F : d.g.H → ℝ),
  Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
  ∃ Mh Mh' : (L2A d).E →L[ℂ] (L2A d).E, IsMul d (fun x => Real.sqrt (F x)) Mh ∧
    IsMul d (fun x => Real.sqrt (1 - F x)) Mh' ∧ ∀ x, Mh (Mh x) + Mh' (Mh' x) = x
def TruncationFunctionFacts : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (h2 : C.DegreeSupermodularNorthcott) (χ : ℝ → ℝ),
  C.IsCutoffProfile χ → ∀ T : ℝ, 1 ≤ T → (∀ x : d.g.H, 0 ≤ TwistedTraceFormula.C.FT h2 χ T x) ∧ (∀ x : d.g.H, TwistedTraceFormula.C.FT h2 χ T x ≤ 1) ∧
      Measurable (fun x : d.g.H => TwistedTraceFormula.C.FT h2 χ T x) ∧
      (∀ γ ∈ d.g.Γ, ∀ x, TwistedTraceFormula.C.FT h2 χ T (γ * x) = TwistedTraceFormula.C.FT h2 χ T x) ∧
      (∀ x : d.g.H, TwistedTraceFormula.C.FT h2 χ T (d.g.θ x) = TwistedTraceFormula.C.FT h2 χ T x) ∧
      (∃ Ω : Set d.g.H, IsCompact Ω ∧ ∀ x : d.g.H, TwistedTraceFormula.C.FT h2 χ T x ≠ 0 → ∃ γ ∈ d.g.Γ, γ * x ∈ Ω)
def SupertraceAdjointFacts : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (U : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E), ∃ G Q : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _,
    (∀ x, G x = sIG d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (cwL _ U.toContinuousLinearEquiv.toContinuousLinearMap x)) ∧
    (∀ x y, ⟪Q x, Q y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ (∀ x y, ⟪G x, y⟫_ℂ = ⟪x, Q y⟫_ℂ) ∧
    ∀ M : (L2A d).E →L[ℂ] (L2A d).E, (∀ v, M (U v) = U (M v)) → (∀ u v, ⟪M u, v⟫_ℂ = ⟪u, M v⟫_ℂ) →
      ∀ x y, ⟪cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) M (G x), y⟫_ℂ =
        ⟪x, cwL (IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) M (Q y)⟫_ℂ
def KernelTestFunctionFacts : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure →
  (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∀ (V : Finset (Pl E)) (u : Pl E) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ), u ∉ V → (∀ w ∈ V, AutomorphicTensorProduct.Split w) →
    (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) → AutomorphicTensorProduct.Split u → TestFn J u φ →
  ∀ (P : MvPolynomial (V × Fin (n + 1)) ℂ) (c : ℝ) (S Φ' Φ'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (ηS : (A0 E n).I → ℝ) (a : ℕ),
    (∀ i, SpK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ c (S i) (ηS i)) → (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ' i)) →
    (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ'' i)) →
  SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (φ ∘ e0 E (n + 1)) ∧ ∀ m : ℕ,
    (∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i))) ∧
      SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (hP V (P ^ m) φ ∘ e0 E (n + 1)) ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (hP V (P ^ m) φ) ∧
      (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (kernelConvolution₂ μ (Φ' i) (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i))))
def BoundedOperatorCommutations : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure →
  (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∀ (V : Finset (Pl E)) (u : Pl E) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ), u ∉ V → (∀ w ∈ V, AutomorphicTensorProduct.Split w) →
    (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) → AutomorphicTensorProduct.Split u → TestFn J u φ →
  ∀ (P : MvPolynomial (V × Fin (n + 1)) ℂ) (c : ℝ) (S Φ' Φ'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (ηS : (A0 E n).I → ℝ) (a : ℕ),
    (∀ i, SpK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ c (S i) (ηS i)) → (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ' i)) →
    (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ'' i)) →
  ∃ (Pc AR Ucl : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _),
    IsCuspidalProjection d Pc ∧ (∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (kernelConvolution₂ μ (S i) (Φ'' i))) ∧
    opB d μ (fun i => kernelConvolution₂ μ (S i) (Φ'' i)) (φ ∘ e0 E (n + 1)) AR ∧
    (∀ x, Ucl x = Uop d μ S a (opFin d _ (hkP d J V P)) x) ∧
    (∀ x, Pc (AR x) = AR (Pc x)) ∧ (∀ x ∈ cuspidalCochains d _, Ucl x ∈ cuspidalCochains d _) ∧
    (∀ x, AR x ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∧ AR x ∈ LevelInvariantGlobalCochains d _ J) ∧
    (∀ x, x ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) → x ∈ LevelInvariantGlobalCochains d _ J → x - Pc x ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∧ x - Pc x ∈ LevelInvariantGlobalCochains d _ J) ∧
    ∀ m : ℕ, ∃ Am : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _, opB d μ (fun i => kernelConvolution₂ μ (Φ' i) (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i))) (hP V (P ^ m) φ ∘ e0 E (n + 1)) Am ∧
      ∀ x, Am x = (Finset.univ.sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (Φ' i)
          (placeKernelOperator d μ i (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)) y))
          (opFin d _ (hP V (P ^ m) φ ∘ e0 E (n + 1)) x)
def HeckeConvolutionIdentity : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure →
  (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∀ (V : Finset (Pl E)) (u : Pl E) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ), u ∉ V → (∀ w ∈ V, AutomorphicTensorProduct.Split w) →
    (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) → AutomorphicTensorProduct.Split u → TestFn J u φ →
  ∀ (P : MvPolynomial (V × Fin (n + 1)) ℂ) (c : ℝ) (S Φ' Φ'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (ηS : (A0 E n).I → ℝ) (a : ℕ),
    (∀ i, SpK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ c (S i) (ηS i)) → (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ' i)) →
    (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Φ'' i)) →
  ∀ (AR Ucl : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _), opB d μ (fun i => kernelConvolution₂ μ (S i) (Φ'' i)) (φ ∘ e0 E (n + 1)) AR →
    (∀ x, Ucl x = Uop d μ S a (opFin d _ (hkP d J V P)) x) →
  ∃ (AL Lf : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] _) (Φs : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (ej : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ), (∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (Φs i)) ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ ej ∧
    opB d μ Φs ej AL ∧ (∀ x y, ⟪Lf x, y⟫_ℂ = ⟪x, AL y⟫_ℂ) ∧
    ∀ (m : ℕ) (x : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))), (Finset.univ.sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (Φ' i)
          (placeKernelOperator d μ i (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)) y))
          (opFin d _ (hP V (P ^ m) φ ∘ e0 E (n + 1)) x) = Lf ((Ucl ^ m) (AR x))
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
set_option maxHeartbeats 3200000 in
theorem c4G_of (hI : TwistingIsometryFacts) (hM : SquareRootMultiplicationOperators) (hF : TruncationFunctionFacts) (hG : SupertraceAdjointFacts) (hK : KernelTestFunctionFacts) (hO : BoundedOperatorCommutations) (hH : HeckeConvolutionIdentity) : C4G := by
  intro E _ _ n d l μ hμ hμG hU h2 χ hχ J hJ V u φ hu hV hVJ hu' hφ P c S Φ' Φ'' ηS a hS h1 h1'
  have hI0 := hI E n d
  obtain ⟨Iθ, hIθ, hIc⟩ := hI0
  have hO0 :=
    hO E n d l μ hμ hμG hU J hJ V u φ hu hV hVJ hu' hφ P c S Φ' Φ'' ηS a hS h1 h1'
  obtain ⟨Pc, AR, Ucl, hPc, hKr, hAR, hUcl, hcomm, hcusp, hrange, hsub, hAm⟩ := hO0
  have hH0 :=
    hH E n d l μ hμ hμG hU J hJ V u φ hu hV hVJ hu' hφ P c S Φ' Φ'' ηS a hS h1 h1' AR Ucl hAR hUcl
  obtain ⟨AL, Lf, Φs, ej, hΦs, hej, hAL, hLf, hid⟩ := hH0
  have hK0 := hK E n d l μ hμ hμG hU J hJ V u φ hu hV hVJ hu' hφ P c S Φ' Φ'' ηS a hS h1 h1'
  obtain ⟨hφe, hm⟩ := hK0
  have hG0 := hG E n d l Iθ
  obtain ⟨G, Q, hG1, hQ, hGQ, hMG⟩ := hG0
  refine ⟨Iθ, Pc, AL, AR, Lf, Ucl, G, Q, Φs, (fun i => kernelConvolution₂ μ (S i) (Φ'' i)), ej, hIθ, hPc, hej, hφe, hΦs,
    fun i => (h1 i).1.1, hKr, hAL, hAR, hLf, hUcl, hG1, hQ, hGQ, hcomm, hcusp, hrange, hsub, fun m => ?_, fun T hT => ?_⟩
  · have hm0 := hm m
    obtain ⟨k1, k2, k3, k4⟩ := hm0
    have hAm0 := hAm m
    obtain ⟨Am, hAm1, hAm2⟩ := hAm0
    refine ⟨k1, k2, k3, k4, hid m, Am, hAm1, fun x => ?_⟩
    rw [hAm2, hid, hcomm]
  · have hF0 := hF E n d h2 χ hχ T hT
    obtain ⟨f0, f1, fm, fΓ, fθ, fΩ⟩ := hF0
    have hM0 := hM E n d (fun x => TwistedTraceFormula.C.FT h2 χ T x) fm (fun x => ⟨f0 x, f1 x⟩)
    obtain ⟨Mh, Mh', hMh, hMh', hsum⟩ := hM0
    have hs1 : Measurable (fun x : d.g.H => Real.sqrt (TwistedTraceFormula.C.FT h2 χ T x)) := Real.continuous_sqrt.measurable.comp fm
    have hs2 : Measurable (fun x : d.g.H => Real.sqrt (1 - TwistedTraceFormula.C.FT h2 χ T x)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.sub fm)
    refine ⟨f0, f1, fm, fΓ, fθ, fΩ, Mh, Mh', hMh, hMh', fun x => ?_,
      hMG Mh (hIc _ Mh hs1 (fun x => by simp only [fθ]) (fun γ hγ x => by simp only [fΓ γ hγ x]) hMh) (CoordinatewiseAdjoints.inner_symm_of_isMul d hMh),
      hMG Mh' (hIc _ Mh' hs2 (fun x => by simp only [fθ]) (fun γ hγ x => by simp only [fΓ γ hγ x]) hMh') (CoordinatewiseAdjoints.inner_symm_of_isMul d hMh')⟩
    ext p
    simp only [PiLp.add_apply, CoordinatewiseAdjoints.cwL_apply₂]
    exact hsum _
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.PeriodisationDensity
section lp
variable {X : Type} [MeasurableSpace X] {ν : Measure X}
theorem mem_mul {r : X → ℝ} (hr : Measurable r) (hb : ∀ x, |r x| ≤ 1) (v : Lp ℂ 2 ν) :
    MemLp (fun x => (r x : ℂ) * (v : X → ℂ) x) 2 ν :=
  (Lp.memLp v).mono ((Complex.measurable_ofReal.comp hr).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (ae_of_all _ fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb x))
def mulL {r : X → ℝ} (hr : Measurable r) (hb : ∀ x, |r x| ≤ 1) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun v => (mem_mul hr hb v).toLp _
      map_add' := fun a b => Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (mem_mul hr hb (a + b)), MemLp.coeFn_toLp (mem_mul hr hb a),
          MemLp.coeFn_toLp (mem_mul hr hb b), Lp.coeFn_add a b,
          Lp.coeFn_add ((mem_mul hr hb a).toLp _) ((mem_mul hr hb b).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add])
      map_smul' := fun c a => Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (mem_mul hr hb (c • a)), MemLp.coeFn_toLp (mem_mul hr hb a),
          Lp.coeFn_smul c a, Lp.coeFn_smul c ((mem_mul hr hb a).toLp _)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring) } 1 fun v => by
    rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [MemLp.coeFn_toLp (mem_mul hr hb v)] with x h
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
theorem mulL_ae {r : X → ℝ} (hr : Measurable r) (hb : ∀ x, |r x| ≤ 1) (v : Lp ℂ 2 ν) :
    (mulL hr hb v : X → ℂ) =ᵐ[ν] fun x => (r x : ℂ) * (v : X → ℂ) x :=
  MemLp.coeFn_toLp (mem_mul hr hb v)
end lp
section hs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
open EisensteinContinuation.N SymplecticTransfer
theorem strict (hD : ∀ ν : Measure H, IsFundamentalDomain Γ D ν) (x : H) (hx : x ∈ D) (γ : Γ) (hγ : γ.1 * x ∈ D) : γ = 1 := by
  by_contra hne
  have h := (hD (Measure.dirac x)).aedisjoint (show γ⁻¹ ≠ 1 by simpa using hne)
  have hm : x ∈ (γ⁻¹ • D) ∩ ((1 : Γ) • D) := ⟨Set.mem_inv_smul_set_iff.2 hγ, by simpa using hx⟩
  have h0 : Measure.dirac x ((γ⁻¹ • D) ∩ ((1 : Γ) • D)) = 0 := h
  rw [Measure.dirac_apply, Set.indicator_of_mem hm] at h0
  simp at h0
def opH (hσ : ClosedInv Γ 𝒩 μ D σ) (ht : (LinearMap.range (closedInvariantToLp hσ)).topologicalClosure = ⊤) {r : H → ℝ} (hr : Measurable r)
    (hb : ∀ x, |r x| ≤ 1) : HS hσ →L[ℂ] HS hσ :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨mulL hr hb v.1, Submodule.eq_top_iff'.1 ht _⟩
      map_add' := fun a b => Subtype.ext (map_add (mulL hr hb) a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul (mulL hr hb) c a.1) } 1 fun v => by
    rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le (f := mulL hr hb v.1) (g := v.1) ?_
    filter_upwards [mulL_ae hr hb v.1] with x h
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
theorem opH_ae_eq_mul (hσ : ClosedInv Γ 𝒩 μ D σ) (ht : (LinearMap.range (closedInvariantToLp hσ)).topologicalClosure = ⊤) {r : H → ℝ} (hr : Measurable r)
    (hb : ∀ x, |r x| ≤ 1) (v : HS hσ) : ((opH hσ ht hr hb v).1 : H → ℂ) =ᵐ[μ.restrict D] fun x => (r x : ℂ) * (v.1 : H → ℂ) x :=
  mulL_ae hr hb v.1
theorem ex_mul (hσ : ClosedInv Γ 𝒩 μ D σ) (ht : (LinearMap.range (closedInvariantToLp hσ)).topologicalClosure = ⊤) {F : H → ℝ} (hF : Measurable F)
    (hb : ∀ x, 0 ≤ F x ∧ F x ≤ 1) : ∃ Mh Mh' : HS hσ →L[ℂ] HS hσ,
      (∀ v : HS hσ, ((Mh v).1 : H → ℂ) =ᵐ[μ.restrict D] fun x => ((Real.sqrt (F x) : ℝ) : ℂ) * (v.1 : H → ℂ) x) ∧
      (∀ v : HS hσ, ((Mh' v).1 : H → ℂ) =ᵐ[μ.restrict D] fun x => ((Real.sqrt (1 - F x) : ℝ) : ℂ) * (v.1 : H → ℂ) x) ∧
      ∀ x, Mh (Mh x) + Mh' (Mh' x) = x := by
  have a1 : Measurable fun x => Real.sqrt (F x) := hF.sqrt
  have a2 : Measurable fun x => Real.sqrt (1 - F x) := (measurable_const.sub hF).sqrt
  have b1 : ∀ x, |Real.sqrt (F x)| ≤ 1 := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (hb x).2
  have b2 : ∀ x, |Real.sqrt (1 - F x)| ≤ 1 := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (by linarith [(hb x).1])
  have i1 := opH_ae_eq_mul hσ ht a1 b1
  have i2 := opH_ae_eq_mul hσ ht a2 b2
  refine ⟨opH hσ ht a1 b1, opH hσ ht a2 b2, i1, i2, fun v => Subtype.ext (Lp.ext ?_)⟩
  set Mh := opH hσ ht a1 b1
  set Mh' := opH hσ ht a2 b2
  have hadd : (Mh (Mh v) + Mh' (Mh' v) : HS hσ).1 = (Mh (Mh v)).1 + (Mh' (Mh' v)).1 := rfl
  rw [hadd]
  filter_upwards [i1 (Mh v), i1 v, i2 (Mh' v), i2 v, Lp.coeFn_add (Mh (Mh v)).1 (Mh' (Mh' v)).1] with x h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h1, h2, h3, h4, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hb x).1, Real.mul_self_sqrt (by linarith [(hb x).2]), ← add_mul, ← Complex.ofReal_add]
  simp
end hs
end UnitaryTraceFormula.PeriodisationDensity
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
theorem squareRootMultiplicationOperators₂ : SquareRootMultiplicationOperators := by
  intro E _ _ n d F hF hb
  exact PeriodisationDensity.ex_mul (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup d.g.H))) d.g.hD)
    (PeriodisationDensity.top_eq d.g.hD d.g.disc d.g.vol (PeriodisationDensity.strict (Γ := d.g.Γ) (D := d.g.D) d.hD)) hF hb
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator Kronecker
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace HermitianKernelProducts
theorem Sw_conjTranspose (m : ℕ) : (UnitaryBaseChange.Wt.Sw m)ᴴ = UnitaryBaseChange.Wt.Sw m := by
  ext p q
  simp only [Matrix.conjTranspose_apply, UnitaryBaseChange.Wt.Sw, Matrix.of_apply]
  have : (q = p.swap) ↔ (p = q.swap) := by
    constructor <;> (rintro rfl; simp)
  by_cases h : p = q.swap
  · rw [if_pos h, if_pos (this.2 h)]; simp
  · rw [if_neg h, if_neg (fun k => h (this.1 k))]; simp
theorem sI_conjTranspose {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (h : w.Iᴴ = w.I) :
    (sI w)ᴴ = sI w := by
  rw [ChainKernelIdentities.signedInvolution_eq_one_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, h]
theorem sI_mul_self {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (h : w.I * w.I = 1) :
    sI w * sI w = 1 := by
  rw [ChainKernelIdentities.signedInvolution_eq_one_kronecker, ← Matrix.mul_kronecker_mul, h, Matrix.mul_one, Matrix.one_kronecker_one]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem hs0 (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (c : GlobalCochainSpace d δ) : sIG d w c = mS (fun p q : IxC E n δ => ∏ i, sI (w i) (p i) (q i)) c := by
  refine PiLp.ext fun p => ?_
  rw [mS_apply]
  rfl
theorem hB0 {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (hH : ∀ i, (w i).Iᴴ = (w i).I) (p q : IxC E n δ) :
    (starRingEnd ℂ) (∏ i, sI (w i) (p i) (q i)) = ∏ i, sI (w i) (q i) (p i) :=
  prod_herm (fun i => sI (w i)) (fun i => sI_conjTranspose _ (hH i)) p q
theorem hJ0 {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (hI : ∀ i, (w i).I * (w i).I = 1) (p r : IxC E n δ) :
    ∑ q : IxC E n δ, (∏ i, sI (w i) (p i) (q i)) * (∏ i, sI (w i) (q i) (r i)) = if p = r then 1 else 0 :=
  prod_inv (fun i => sI (w i)) (fun i => sI_mul_self _ (hI i)) p r
theorem gen (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (hH : ∀ i, (w i).Iᴴ = (w i).I) (hI : ∀ i, (w i).I * (w i).I = 1)
    (U : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E) : ∃ G Q : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ,
    (∀ x, G x = sIG d w (cwL _ U.toContinuousLinearEquiv.toContinuousLinearMap x)) ∧
    (∀ x y, ⟪Q x, Q y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ (∀ x y, ⟪G x, y⟫_ℂ = ⟪x, Q y⟫_ℂ) ∧
    ∀ M : (L2A d).E →L[ℂ] (L2A d).E, (∀ v, M (U v) = U (M v)) → (∀ u v, ⟪M u, v⟫_ℂ = ⟪u, M v⟫_ℂ) →
      ∀ x y, ⟪cwL (IxC E n δ) M (G x), y⟫_ℂ = ⟪x, cwL (IxC E n δ) M (Q y)⟫_ℂ := by
  have c := core (ι := IxC E n δ) (L := (L2A d).E) (B := fun p q : IxC E n δ => ∏ i, sI (w i) (p i) (q i)) (hB0 w hH) (hJ0 w hI) U
  exact c.imp fun G h => h.imp fun Q h => ⟨fun x => (h.1 x).trans (hs0 d w _).symm, h.2.1, h.2.2.1, h.2.2.2⟩
end HermitianKernelProducts
theorem supertraceAdjointFacts_holds : SupertraceAdjointFacts := by
  intro E _ _ n d l U
  exact HermitianKernelProducts.gen d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (fun i => by rw [UnitaryBaseChange.Wt.generalLinearCoefficientSystem_I]; exact HermitianKernelProducts.Sw_conjTranspose _)
    (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem_I_mul_I _) U
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace ComplexConjugate ENNReal Topology Classical Matrix.Norms.Operator
open MeasureTheory Filter NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CoordinatewiseAdjoints
open LocalHarmonicAnalysis TwistedTraceFormula.S UnitaryTraceFormula UnitaryBaseChange TwistedTraceFormula.S.PlacewiseFubini
section gj
open SimpleTraceFormula EisensteinContinuation.N
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  (hD : IsFundamentalDomain Γ D μ)
theorem sum_ae {ι : Type} [Fintype ι] {k : ℂ} {g : ι → (LC (∅ : Set (Subgroup H)) hD).E} {A : Set H} {c : ι → ℝ}
    (h : ∀ p, ∀ᵐ x ∂μ.restrict D, x ∈ A → ‖((g p).1 : H → ℂ) x‖ ≤ c p) :
    ∀ᵐ x ∂μ.restrict D, x ∈ A → ‖((∑ p, k • g p : (LC (∅ : Set (Subgroup H)) hD).E).1 : H → ℂ) x‖ ≤ ‖k‖ * ∑ p, c p := by
  have e : (jS hD (∑ p, k • g p)) = ∑ p, k • jS hD (g p) := by simp only [map_sum, map_smul]
  have l := TwistedTraceFormula.S.LpHilbertSchmidt.lp_sum (ν := μ.restrict D) Finset.univ (fun _ : ι => k) (fun p => jS hD (g p))
  rw [← e] at l
  filter_upwards [l, ae_all_iff.2 h] with x h1 h2 hA
  refine (show ‖((jS hD (∑ p, k • g p)) : H → ℂ) x‖ ≤ _ from ?_)
  rw [h1, ← Finset.mul_sum, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => h2 p hA)) (norm_nonneg _)
theorem ae_norm_adjoint_apply_le {ι : Type} [Fintype ι] (A : PiLp 2 (fun _ : ι => (LC (∅ : Set (Subgroup H)) hD).E) →L[ℂ] PiLp 2 (fun _ : ι => (LC (∅ : Set (Subgroup H)) hD).E))
    (Tq U : ι → ι → (LC (∅ : Set (Subgroup H)) hD).E →L[ℂ] (LC (∅ : Set (Subgroup H)) hD).E) (κ : ℂ)
    (hA : ∀ c p, A c p = ∑ q, κ • Tq p q (c q)) (hU : ∀ p q, ContinuousLinearMap.adjoint (Tq p q) = U p q)
    (W : Submodule ℂ (LC (∅ : Set (Subgroup H)) hD).E) (A₀ : Set H) {s : ℝ} (s0 : 0 ≤ s) (Cq : ι → ι → ℝ) (C0 : ∀ p q, 0 ≤ Cq p q)
    (Hb : ∀ p q, ∀ v ∈ W, ∀ᵐ x ∂μ.restrict D, x ∈ A₀ → ‖((U p q v).1 : H → ℂ) x‖ ≤ Cq p q * s * ‖v‖)
    (v : PiLp 2 (fun _ : ι => (LC (∅ : Set (Subgroup H)) hD).E)) (hv : ∀ p, v p ∈ W) (q : ι) :
    ∀ᵐ x ∂μ.restrict D, x ∈ A₀ → ‖((ContinuousLinearMap.adjoint A v q).1 : H → ℂ) x‖ ≤
      (‖κ‖ * ∑ q, ∑ p, Cq p q) * s * ‖v‖ := by
  have e1 : ContinuousLinearMap.adjoint A v q = ∑ p, conj κ • U p q (v p) := by
    rw [adj_mat (fun p q => κ • Tq p q) A (fun c p => hA c p) v q]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smulₛₗ, hU]
    rfl
  have h1 := sum_ae hD (k := conj κ) (g := fun p => U p q (v p)) (A := A₀) (c := fun p => Cq p q * s * ‖v‖) fun p => by
    filter_upwards [Hb p q (v p) (hv p)] with x hx hA
    refine (hx hA).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v p) (mul_nonneg (C0 p q) s0))
  filter_upwards [h1] with x hx hA
  rw [e1]
  refine (hx hA).trans ?_
  rw [RCLike.norm_conj, ← Finset.sum_mul, ← Finset.sum_mul, mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Finset.single_le_sum (f := fun q => ∑ p, Cq p q) (fun q _ => Finset.sum_nonneg fun p _ => C0 p q) (Finset.mem_univ q)
theorem adj_op {h : H → ℂ} (hi : Integrable h μ) :
    ContinuousLinearMap.adjoint (Op (LC (∅ : Set (Subgroup H)) hD) μ h) = Op (LC (∅ : Set (Subgroup H)) hD) μ (adj h) := by
  rw [SimpleTraceFormula.SimpleTraceFormulaKernel.Op_adj _ hi, ContinuousLinearMap.star_eq_adjoint]
end gj
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (μ : Measure (GC (n + 1)))
attribute [local instance] complexPlaceLinearOrder
theorem hK_continuous_hasCompactSupport (b : (A0 E n).I → GC (n + 1) → ℂ) (hl : ∀ i x, ∃ F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ᶠ y in 𝓝 x, b i y = F (y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (cs : ∀ i, HasCompactSupport (b i))
    {φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) : Continuous (hK d b φ) ∧ HasCompactSupport (hK d b φ) := by
  have lgF := d.hS.lgF
  have ha := smooth_prod_complex_kernels b hl cs
  have hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (fun g : SimpleTraceFormula.GF E (n + 1) => φ ((e0 E (n + 1)).symm g)) :=
    ⟨hφ.1.comp_continuous (e0 E (n + 1)).symm.continuous, hφ.2.comp_homeomorph (e0 E (n + 1)).symm.toHomeomorph⟩
  have hK' : UnitaryWhittaker.R.FiniteOrderFactorisation.IsContDiffTestFunction 0 _ := ⟨ha.1, let ⟨Φ, hΦ, e⟩ := ha.2; ⟨Φ, hΦ.of_le (by exact_mod_cast le_top), e⟩⟩
  have k := UnitaryWhittaker.R.FiniteOrderFactorisation.isContDiffKernel_tensor hK' hf
  exact ⟨k.1, k.2.1⟩
set_option maxHeartbeats 1000000 in
theorem wF (b : (A0 E n).I → GC (n + 1) → ℂ) (hl : ∀ i x, ∃ F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ᶠ y in 𝓝 x, b i y = F (y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (cs : ∀ i, HasCompactSupport (b i))
    {φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) (h2 : C.DegreeSupermodularNorthcott) {χ : ℝ → ℝ} (hχ : C.IsCutoffProfile χ) (Aexp : ℝ) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ v ∈ cuspidalL2Submodule d,
      (∀ᵐ x ∂d.g.μ.restrict d.g.D, ‖((SimpleTraceFormula.Op (L2A d) d.g.μ (SimpleTraceFormula.adj (hK d b φ)) v).1 : d.g.H → ℂ) x‖ ≤ Cc * ‖v‖) ∧
      ∀ T, 1 ≤ T → ∀ᵐ x ∂d.g.μ.restrict d.g.D, C.FT h2 χ T (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≠ 1 →
        ‖((SimpleTraceFormula.Op (L2A d) d.g.μ (SimpleTraceFormula.adj (hK d b φ)) v).1 : d.g.H → ℂ) x‖ ≤ Cc * Real.exp (-(Aexp * T)) * ‖v‖ := by
  have X := adj_form d b hl cs hφ
  obtain ⟨a, X⟩ := X
  obtain ⟨f, ha, hf, e⟩ := X
  have Y := TwistedTraceFormula.S.CuspFormRapidDecay.opBd d h2 hχ ha hf Aexp
  generalize SimpleTraceFormula.adj (hK d b φ) = h at e ⊢
  subst e
  exact Y
end TwistedTraceFormula.S.CoordinatewiseAdjoints
end
end
section
open scoped InnerProductSpace ComplexConjugate ENNReal Topology Classical Matrix.Norms.Operator
open MeasureTheory Filter NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CoordinatewiseAdjoints
open LocalHarmonicAnalysis TwistedTraceFormula.S UnitaryTraceFormula UnitaryBaseChange TwistedTraceFormula.S.PlacewiseFubini
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (μ : Measure (GC (n + 1)))
attribute [local instance] complexPlaceLinearOrder
set_option maxHeartbeats 1600000 in
theorem norm_adjoint_apply_le_exp_neg (hμ : μ.IsHaarMeasure) {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hB : ∀ i, Ker (w i) (B i))
    {φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) (h2 : C.DegreeSupermodularNorthcott) {χ : ℝ → ℝ} (hχ : C.IsCutoffProfile χ) {A : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ}
    (hA : opB d μ B φ A) (Aexp : ℝ) : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ v : GlobalCochainSpace d δ, v ∈ cuspidalCochains d δ → ∀ q,
      (∀ᵐ x ∂d.g.μ.restrict d.g.D, ‖((ContinuousLinearMap.adjoint A v q).1 : d.g.H → ℂ) x‖ ≤ Cc * ‖v‖) ∧
      ∀ T, 1 ≤ T → ∀ᵐ x ∂d.g.μ.restrict d.g.D, C.FT h2 χ T (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≠ 1 →
        ‖((ContinuousLinearMap.adjoint A v q).1 : d.g.H → ℂ) x‖ ≤ Cc * Real.exp (-(Aexp * T)) * ‖v‖ := by
  have X0 := A_rep d μ hμ B hB hφ hA
  obtain ⟨κ, hκ⟩ := X0
  have hl : ∀ (p q : IxC E n δ) i x, ∃ F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ᶠ y in 𝓝 x, B i y (p i) (q i) = F (y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := fun p q i x => (hB i).sm _ _ x
  have hs : ∀ (p q : IxC E n δ) i, HasCompactSupport fun x => B i x (p i) (q i) := fun p q i =>
    (hB i).cs.comp_left (g := fun M : CochainMatrix (n + 1) (δ i) => M (p i) (q i)) rfl
  have F := fun p q => wF d (fun i x => B i x (p i) (q i)) (hl p q) (hs p q) hφ h2 hχ Aexp
  choose Cq C0 H using F
  have hU : ∀ p q : IxC E n δ, ContinuousLinearMap.adjoint (SimpleTraceFormula.Op (L2A d) d.g.μ (hK d (fun i x => B i x (p i) (q i)) φ)) =
      SimpleTraceFormula.Op (L2A d) d.g.μ (SimpleTraceFormula.adj (hK d (fun i x => B i x (p i) (q i)) φ)) := fun p q => by
    have cc := hK_continuous_hasCompactSupport d _ (hl p q) (hs p q) hφ
    exact adj_op d.g.hD (cc.1.integrable_of_hasCompactSupport cc.2)
  have Ct0 : 0 ≤ ‖κ‖ * ∑ q, ∑ p, Cq p q := mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun p _ => C0 p q)
  refine ⟨_, Ct0, fun v hv q => ⟨?_, fun T T1 => ?_⟩⟩
  · have Z := ae_norm_adjoint_apply_le d.g.hD A (fun p q => SimpleTraceFormula.Op (L2A d) d.g.μ (hK d (fun i x => B i x (p i) (q i)) φ))
      (fun p q => SimpleTraceFormula.Op (L2A d) d.g.μ (SimpleTraceFormula.adj (hK d (fun i x => B i x (p i) (q i)) φ))) κ (fun c p => hκ c p) hU
      (cuspidalL2Submodule d) Set.univ zero_le_one Cq C0 (fun p q v hv' => by
        filter_upwards [(H p q v hv').1] with x hx _
        simpa using hx) v hv q
    filter_upwards [Z] with x hx
    simpa using hx (Set.mem_univ x)
  · exact ae_norm_adjoint_apply_le d.g.hD A (fun p q => SimpleTraceFormula.Op (L2A d) d.g.μ (hK d (fun i x => B i x (p i) (q i)) φ))
      (fun p q => SimpleTraceFormula.Op (L2A d) d.g.μ (SimpleTraceFormula.adj (hK d (fun i x => B i x (p i) (q i)) φ))) κ (fun c p => hκ c p) hU
      (cuspidalL2Submodule d) {x | C.FT h2 χ T (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≠ 1} (Real.exp_pos _).le Cq C0 (fun p q v hv' => (H p q v hv').2 T T1) v hv q
theorem sq_bd {F z b : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) (hz : F ≠ 1 → z ≤ b) (z0 : 0 ≤ z) (b0 : 0 ≤ b) : Real.sqrt (1 - F) * z ≤ b := by
  by_cases e : F = 1
  · rw [e]; simpa using b0
  · have : Real.sqrt (1 - F) ≤ 1 := by
      exact Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith⟩
    calc _ ≤ 1 * z := mul_le_mul_of_nonneg_right this z0
      _ ≤ b := by simpa using hz e
section gj
open SimpleTraceFormula EisensteinContinuation.N
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ' : Measure H} [μ'.IsHaarMeasure] [μ'.IsMulRightInvariant] {D : Set H}
  (hD : IsFundamentalDomain Γ D μ') {ι : Type} [Fintype ι]
theorem G1 (hf : μ' D < ⊤) (Pc A : PiLp 2 (fun _ : ι => (LC (∅ : Set (Subgroup H)) hD).E) →L[ℂ] PiLp 2 (fun _ : ι => (LC (∅ : Set (Subgroup H)) hD).E))
    (a1 : ContinuousLinearMap.adjoint Pc = Pc) (a2 : ∀ u, ‖Pc u‖ ≤ ‖u‖) {C : ℝ} (C0 : 0 ≤ C)
    (W : ∀ u q, ∀ᵐ x ∂μ'.restrict D, ‖((ContinuousLinearMap.adjoint A (Pc u) q).1 : H → ℂ) x‖ ≤ C * ‖Pc u‖) :
    HilbertSchmidtNormSqLe (Pc.comp A) (Fintype.card ι * (C ^ 2 * (μ'.restrict D).real Set.univ)) := by
  have : IsFiniteMeasure (μ'.restrict D) := ⟨by simpa using hf⟩
  refine TwistedTraceFormula.S.LpHilbertSchmidt.hs2 _ ?_
  have e : ContinuousLinearMap.adjoint (Pc.comp A) = (ContinuousLinearMap.adjoint A).comp Pc := by
    rw [ContinuousLinearMap.adjoint_comp, a1]
  rw [e]
  refine hsA (jS hD) (fun _ => rfl) _ C0 fun u q => ?_
  filter_upwards [W u q] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_left (a2 u) C0)
theorem G2 (hf : μ' D < ⊤) (Pc A : PiLp 2 (fun _ : ι => (LC (∅ : Set (Subgroup H)) hD).E) →L[ℂ] PiLp 2 (fun _ : ι => (LC (∅ : Set (Subgroup H)) hD).E))
    (a1 : ContinuousLinearMap.adjoint Pc = Pc) (a2 : ∀ u, ‖Pc u‖ ≤ ‖u‖) {β : ℝ} (b0 : 0 ≤ β)
    (Mh : (LC (∅ : Set (Subgroup H)) hD).E →L[ℂ] (LC (∅ : Set (Subgroup H)) hD).E) (F : H → ℝ) (F01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hM : ∀ v, ((Mh v).1 : H → ℂ) =ᵐ[μ'.restrict D] fun x => ((Real.sqrt (1 - F x) : ℝ) : ℂ) * (v.1 : H → ℂ) x)
    (W : ∀ u q, ∀ᵐ x ∂μ'.restrict D, F x ≠ 1 → ‖((ContinuousLinearMap.adjoint A (Pc u) q).1 : H → ℂ) x‖ ≤ β * ‖Pc u‖) :
    HilbertSchmidtNormSqLe ((Pc.comp A).comp (cwL ι Mh)) (Fintype.card ι * (β ^ 2 * (μ'.restrict D).real Set.univ)) := by
  have : IsFiniteMeasure (μ'.restrict D) := ⟨by simpa using hf⟩
  refine TwistedTraceFormula.S.LpHilbertSchmidt.hs2 _ ?_
  have sm : ∀ u v, ⟪Mh u, v⟫_ℂ = ⟪u, Mh v⟫_ℂ := fun u v => mul_symm (hM u) (hM v)
  have e : ContinuousLinearMap.adjoint ((Pc.comp A).comp (cwL ι Mh)) = (cwL ι Mh).comp ((ContinuousLinearMap.adjoint A).comp Pc) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, a1, adjoint_cwL_of_symmetric sm]
  rw [e]
  refine hsA (jS hD) (fun _ => rfl) _ b0 fun u q => ?_
  filter_upwards [W u q, hM (ContinuousLinearMap.adjoint A (Pc u) q)] with x hz hy
  show ‖((Mh (ContinuousLinearMap.adjoint A (Pc u) q)).1 : H → ℂ) x‖ ≤ _
  rw [hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sq_bd (F01 x).1 (F01 x).2 (fun h => (hz h).trans (mul_le_mul_of_nonneg_left (a2 u) b0)) (norm_nonneg _)
    (mul_nonneg b0 (norm_nonneg _))
end gj
end TwistedTraceFormula.S.CoordinatewiseAdjoints
namespace TwistedTraceFormula
open LocalHarmonicAnalysis TwistedTraceFormula.S UnitaryTraceFormula UnitaryBaseChange TwistedTraceFormula.S.PlacewiseFubini TwistedTraceFormula.S.CoordinatewiseAdjoints
attribute [local instance] complexPlaceLinearOrder
set_option maxHeartbeats 1600000 in
theorem cuspDec : CuspDec := by
  intro E _ _ n d μ hμ δ _ _ w B φ h2 χ Pc A hB hφ hχ hP hA
  have X0 := proj_facts (cuspidalCochains d δ) Pc hP.1 hP.2.2
  obtain ⟨a1, a2⟩ := X0
  have X1 := norm_adjoint_apply_le_exp_neg d μ hμ B hB hφ h2 hχ hA 0
  obtain ⟨C1, X1⟩ := X1
  obtain ⟨C10, W1⟩ := X1
  constructor
  · refine ⟨_, G1 d.g.hD d.g.vol Pc A a1 a2 C10 fun u q => (W1 (Pc u) (hP.1 u) q).1⟩
  · intro Aexp A0
    have X2 := norm_adjoint_apply_le_exp_neg d μ hμ B hB hφ h2 hχ hA (Aexp / 2)
    obtain ⟨C2, X2⟩ := X2
    obtain ⟨C20, W2⟩ := X2
    refine ⟨Fintype.card (IxC E n δ) * (C2 ^ 2 * (d.g.μ.restrict d.g.D).real Set.univ), fun T T1 Mh hM => ?_⟩
    have T0 : 0 < T := by linarith
    have fp := C.truncationInvariantCompactSupport_holds E n h2 χ hχ T T0
    have β0 : 0 ≤ C2 * Real.exp (-(Aexp / 2 * T)) := by positivity
    have eb : Fintype.card (IxC E n δ) * (C2 ^ 2 * (d.g.μ.restrict d.g.D).real Set.univ) * Real.exp (-(Aexp * T)) =
        Fintype.card (IxC E n δ) * ((C2 * Real.exp (-(Aexp / 2 * T))) ^ 2 * (d.g.μ.restrict d.g.D).real Set.univ) := by
      have : Real.exp (-(Aexp * T)) = Real.exp (-(Aexp / 2 * T)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [this]
      ring
    rw [eb]
    exact G2 d.g.hD d.g.vol Pc A a1 a2 β0 Mh (fun x => C.FT h2 χ T x) fp.2.2.1 hM
      fun u q => (W2 (Pc u) (hP.1 u) q).2 T T1
end TwistedTraceFormula
end
end
