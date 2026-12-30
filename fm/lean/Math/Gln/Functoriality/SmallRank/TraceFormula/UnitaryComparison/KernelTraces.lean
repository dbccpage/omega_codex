import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Tr
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem ex_basis [SecondCountableTopology E] : ∃ (ι : Type) (_ : Countable ι), Nonempty (HilbertBasis ι ℂ E) := by
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ E
  refine ⟨s, ?_, ⟨b⟩⟩
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i : s => Metric.ball (b i) (1 / 2)) (fun i j h => ?_)
    (fun _ => Metric.isOpen_ball) fun i => Metric.nonempty_ball.2 (by norm_num)
  refine Metric.ball_disjoint_ball ?_
  have h1 := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
  rw [b.orthonormal.2 h, b.orthonormal.1, b.orthonormal.1] at h1
  rw [dist_eq_norm]
  simp only [map_zero] at h1
  nlinarith [norm_nonneg (b i - b j)]
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
def IsBoundedMeasurable (ν : Measure X) (u : X → E) : Prop := AEStronglyMeasurable u ν ∧ ∃ C, ∀ z, ‖u z‖ ≤ C
theorem pettis_aeStronglyMeasurable [SecondCountableTopology E] {u : X → E} (h : ∀ e, AEStronglyMeasurable (fun z => ⟪e, u z⟫_ℂ) ν) :
    AEStronglyMeasurable u ν := by
  obtain ⟨ι, _, ⟨b⟩⟩ := ex_basis (E := E)
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
    (f := fun s z => ∑ i ∈ s, b.repr (u z) i • b i) (fun s => ?_) (.of_forall fun z => b.hasSum_repr (u z))
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  simp only [b.repr_apply_apply]
  exact (h _).smul_const _
theorem IsBoundedMeasurable.map {u : X → E} (h : IsBoundedMeasurable ν u) (Q : E →L[ℂ] E) : IsBoundedMeasurable ν fun z => Q (u z) :=
  ⟨Q.continuous.comp_aestronglyMeasurable h.1, let ⟨C, hC⟩ := h.2
    ⟨‖Q‖ * C, fun z => (Q.le_opNorm _).trans (by gcongr; exact hC z)⟩⟩
theorem IsBoundedMeasurable.const (e : E) : IsBoundedMeasurable ν fun _ => e := ⟨aestronglyMeasurable_const, _, fun _ => le_rfl⟩
theorem IsBoundedMeasurable.inn {u w : X → E} (h : IsBoundedMeasurable ν u) (h' : IsBoundedMeasurable ν w) : IsBoundedMeasurable ν fun z => ⟪w z, u z⟫_ℂ :=
  ⟨h'.1.inner h.1, let ⟨C, hC⟩ := h.2; let ⟨C', hC'⟩ := h'.2
    ⟨C' * C, fun z => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hC' z) (hC z) (norm_nonneg _) ((norm_nonneg _).trans (hC' z)))⟩⟩
theorem IsBoundedMeasurable.smul {a : X → ℂ} {u : X → E} (h : IsBoundedMeasurable ν a) (h' : IsBoundedMeasurable ν u) : IsBoundedMeasurable ν fun z => a z • u z :=
  ⟨h.1.smul h'.1, let ⟨C, hC⟩ := h.2; let ⟨C', hC'⟩ := h'.2
    ⟨C * C', fun z => (norm_smul_le _ _).trans
      (mul_le_mul (hC z) (hC' z) (norm_nonneg _) ((norm_nonneg _).trans (hC z)))⟩⟩
theorem IsBoundedMeasurable.int {u : X → E} (h : IsBoundedMeasurable ν u) : Integrable u ν :=
  let ⟨C, hC⟩ := h.2; .of_bound h.1 C (.of_forall hC)
theorem hasSum_integral_inner_mul_inner {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ E) {u w : X → E} (h : IsBoundedMeasurable ν u) (h' : IsBoundedMeasurable ν w) :
    HasSum (fun i => ∫ z, ⟪b i, u z⟫_ℂ * ⟪w z, b i⟫_ℂ ∂ν) (∫ z, ⟪w z, u z⟫_ℂ ∂ν) := by
  have P : ∀ x : E, HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := fun x => by
    have := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
    convert this using 1
    · ext i
      rw [← inner_conj_symm x, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    · exact (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
  refine hasSum_integral_of_dominated_convergence (fun i z => ‖⟪b i, u z⟫_ℂ‖ ^ 2 + ‖⟪b i, w z⟫_ℂ‖ ^ 2)
    (fun i => ((h.inn (.const _)).smul ((IsBoundedMeasurable.const _).inn h')).1) (fun i => .of_forall fun z => ?_)
    (.of_forall fun z => ((P _).add (P _)).summable) ?_ (.of_forall fun z => ?_)
  · rw [norm_mul, norm_inner_symm (w z)]
    nlinarith [sq_nonneg (‖⟪b i, u z⟫_ℂ‖ - ‖⟪b i, w z⟫_ℂ‖), norm_nonneg ⟪b i, u z⟫_ℂ, norm_nonneg ⟪b i, w z⟫_ℂ]
  · simp only [fun z => ((P (u z)).add (P (w z))).tsum_eq]
    simp only [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (h.inn h).int.re.add (h'.inn h').int.re
  · simpa only [mul_comm] using b.hasSum_inner_mul_inner (w z) (u z)
def N {u w : X → E} (h : IsBoundedMeasurable ν u) (h' : IsBoundedMeasurable ν w) : E →L[ℂ] E :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun v => ∫ z, ⟪w z, v⟫_ℂ • u z ∂ν
      map_add' := fun v v' => by
        simp only [inner_add_right, add_smul]
        exact integral_add (((IsBoundedMeasurable.const _).inn h').smul h).int (((IsBoundedMeasurable.const _).inn h').smul h).int
      map_smul' := fun c v => by simp only [inner_smul_right, mul_smul, integral_smul, RingHom.id_apply] } (by
    obtain ⟨C, hC⟩ := h.2
    obtain ⟨C', hC'⟩ := h'.2
    refine ⟨C' * C * ν.real Set.univ, fun v => (norm_integral_le_of_norm_le_const (C := C' * ‖v‖ * C)
      (.of_forall fun z => ?_)).trans (le_of_eq (by ring))⟩
    have := (norm_nonneg _).trans (hC' z)
    exact (norm_smul_le _ _).trans (mul_le_mul ((norm_inner_le_norm _ _).trans (by gcongr; exact hC' z)) (hC z)
      (norm_nonneg _) (by positivity)))
theorem N_inner {u w : X → E} (h : IsBoundedMeasurable ν u) (h' : IsBoundedMeasurable ν w) (v v' : E) :
    ⟪v', N h h' v⟫_ℂ = ∫ z, ⟪v', u z⟫_ℂ * ⟪w z, v⟫_ℂ ∂ν := by
  refine (integral_inner (((IsBoundedMeasurable.const v).inn h').smul h).int v').symm.trans ?_
  simp only [inner_smul_right, mul_comm]
theorem abs_trace [SecondCountableTopology E] {r : ℕ} {u w : Fin r → X → E} (h : ∀ j, IsBoundedMeasurable ν (u j))
    (h' : ∀ j, IsBoundedMeasurable ν (w j)) (R : E →L[ℂ] E) {Y : Type} {j : Y → E} (hj : DenseRange j)
    (hR : ∀ v v', ⟪j v', R (j v)⟫_ℂ = ∑ k, ∫ z, ⟪j v', u k z⟫_ℂ * ⟪w k z, j v⟫_ℂ ∂ν) :
    ∃ τ : (E →L[ℂ] E) →ₗ[ℂ] ℂ, (∀ M Q, M * R = R * M → τ (Q * M) = τ (M * Q)) ∧
    (∀ Q Q', Q * R = Q' * R → τ Q = τ Q') ∧
    (∀ (Q : ℕ → E →L[ℂ] E) (Q' : E →L[ℂ] E) (c : ℝ), (∀ m, ‖Q m‖ ≤ c) →
      (∀ v, Tendsto (fun m => Q m v) atTop (𝓝 (Q' v))) → Tendsto (fun m => τ (Q m)) atTop (𝓝 (τ Q'))) ∧
    ∀ Q, τ Q = ∑ k, ∫ z, ⟪w k z, Q (u k z)⟫_ℂ ∂ν := by
  obtain ⟨ι, _, ⟨b⟩⟩ := ex_basis (E := E)
  have e : ∀ v v', ⟪v', R v⟫_ℂ = ∑ k, ∫ z, ⟪v', u k z⟫_ℂ * ⟪w k z, v⟫_ℂ ∂ν := fun v v' => by
    simp only [← N_inner (h _) (h' _)] at hR ⊢
    refine hj.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
    exact hj.induction_on v' (isClosed_eq (by fun_prop) (by fun_prop)) fun v' => hR v v'
  let τ : (E →L[ℂ] E) →ₗ[ℂ] ℂ :=
    { toFun := fun Q => ∑ k, ∫ z, ⟪w k z, Q (u k z)⟫_ℂ ∂ν
      map_add' := fun Q Q' => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [ContinuousLinearMap.add_apply, inner_add_right]
        exact integral_add (((h k).map Q).inn (h' k)).int (((h k).map Q').inn (h' k)).int
      map_smul' := fun c Q => by
        simp only [ContinuousLinearMap.smul_apply, inner_smul_right, integral_const_mul, RingHom.id_apply,
          smul_eq_mul, Finset.mul_sum] }
  have hs : ∀ M Q : E →L[ℂ] E, HasSum (fun i => ⟪b i, (Q * R * M) (b i)⟫_ℂ) (τ (M * Q)) := fun M Q => by
    have := hasSum_sum (s := Finset.univ) fun k _ =>
      hasSum_integral_inner_mul_inner b ((h k).map Q) ((h' k).map (ContinuousLinearMap.adjoint M))
    simp only [ContinuousLinearMap.adjoint_inner_left] at this
    convert this using 1
    · ext i
      simp only [ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left Q, e]
    · rfl
  refine ⟨τ, fun M Q hM => ?_, fun Q Q' hQ => ?_, fun Q Q' c hc hl => ?_, fun _ => rfl⟩
  · have := hs 1 (Q * M)
    rw [mul_one, one_mul, mul_assoc, hM, ← mul_assoc] at this
    exact this.unique (hs M Q)
  · have := hs 1 Q
    rw [hQ] at this
    simpa only [one_mul] using this.unique (hs 1 Q')
  · simp only [τ, LinearMap.coe_mk, AddHom.coe_mk]
    refine tendsto_finsetSum _ fun k _ => ?_
    obtain ⟨C, hC⟩ := (h k).2
    obtain ⟨C', hC'⟩ := (h' k).2
    refine tendsto_integral_of_dominated_convergence (fun _ => C' * (c * C)) (fun m => (((h k).map _).inn (h' k)).1)
      (integrable_const _) (fun m => .of_forall fun z => ?_) (.of_forall fun z => tendsto_const_nhds.inner (hl _))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hC' z) (((Q m).le_opNorm _).trans (mul_le_mul (hc m) (hC z)
      (norm_nonneg _) ((norm_nonneg _).trans (hc m)))) (norm_nonneg _) ((norm_nonneg _).trans (hC' z)))
end UnitaryTraceComparison.Tr
end
end
section

open scoped Topology
open MeasureTheory Filter
noncomputable section
namespace UnitaryTraceComparison
def TTr : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (Γ : Subgroup H) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (D : Set H)
  (hD : IsFundamentalDomain Γ D μ), MeasurableSet D → (∃ Q, IsCompact Q ∧ D ⊆ Q) →
  (∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) → ∀ φ : H → ℂ, Fac Γ μ φ →
  let hσ := LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := ∅) hD
  let π := LocalHarmonicAnalysis.lTwoClosureRep hσ hD
  ∃ (hφ : Integrable φ μ) (τ : (π.E →L[ℂ] π.E) →ₗ[ℂ] ℂ),
    (∀ M Q, M * π.op μ hφ = π.op μ hφ * M → τ (Q * M) = τ (M * Q)) ∧
    (∀ Q Q', Q * π.op μ hφ = Q' * π.op μ hφ → τ Q = τ Q') ∧
    (∀ (Q : ℕ → π.E →L[ℂ] π.E) (Q' : π.E →L[ℂ] π.E) (c : ℝ), (∀ m, ‖Q m‖ ≤ c) →
      (∀ v, Tendsto (fun m => Q m v) atTop (𝓝 (Q' v))) → Tendsto (fun m => τ (Q m)) atTop (𝓝 (τ Q'))) ∧
    ∀ θ : H ≃* H, Continuous θ → (∀ x, θ (θ x) = x) → μ.map θ = μ → (∀ γ ∈ Γ, θ γ ∈ Γ) →
      ∃ I : π.E →L[ℂ] π.E, I * I = 1 ∧ (∀ v, ‖I v‖ = ‖v‖) ∧ (∀ g, I * π.L g = π.L (θ g) * I) ∧
        ∀ g, Integrable (fun x => ∑' δ : Γ, φ (g⁻¹ * ((θ x)⁻¹ * δ * x))) (μ.restrict D) ∧
          τ (I * π.L g) = ∫ x in D, ∑' δ : Γ, φ (g⁻¹ * ((θ x)⁻¹ * δ * x)) ∂μ
end UnitaryTraceComparison
end
end
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceComparison.Tr
open SymplecticTransfer EisensteinContinuation.N LocalHarmonicAnalysis
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
structure Hyp (Γ : Subgroup H) (μ : Measure H) (D : Set H) : Prop where
  fd : IsFundamentalDomain Γ D μ
  ms : MeasurableSet D
  cpt : ∃ Q, IsCompact Q ∧ D ⊆ Q
  disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite
variable (h : Hyp Γ μ D)
include h
theorem Hyp.fin : IsFiniteMeasure (μ.restrict D) :=
  let ⟨Q, hQ, e⟩ := h.cpt; ⟨by simpa using (measure_mono e).trans_lt hQ.measure_lt_top⟩
theorem Hyp.cover : ∃ Q, IsCompact Q ∧ ∀ x, ∃ γ ∈ Γ, ∃ q ∈ Q, x = γ * q := by
  obtain ⟨Q, hQ, e⟩ := h.cpt
  have c : IsClosed (Γ : Set H) := isClosed_of_closure_subset fun x hx => by
    obtain ⟨K, hK, hx'⟩ := exists_compact_mem_nhds x
    have : x ∈ closure (K ∩ Γ) := mem_closure_iff_nhds.2 fun t ht => by
      simpa only [Set.inter_assoc] using mem_closure_iff_nhds.1 hx _ (inter_mem ht hx')
    rw [(h.disc K hK).isClosed.closure_eq] at this
    exact this.2
  have c2 : IsClosed ((Γ : Set H) * Q) := c.mul_right_of_isCompact hQ
  have : μ ((Γ : Set H) * Q)ᶜ = 0 := measure_mono_null (t := {x | ¬ ∃ g : Γ, g • x ∈ D}) (fun x hx ⟨g, hg⟩ =>
    hx ⟨_, inv_mem g.2, _, e hg, inv_mul_cancel_left _ _⟩) h.fd.ae_covers
  have := (c2.isOpen_compl.measure_eq_zero_iff μ).1 this
  refine ⟨Q, hQ, fun x => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ : x ∈ (Γ : Set H) * Q := by rw [Set.compl_empty_iff.1 this]; trivial
  exact ⟨a, ha, b, hb, rfl⟩
theorem Hyp.finite_mem_mul_inv_of_isCompact {S K : Set H} (hS : IsCompact S) (hK : IsCompact K) : {γ : Γ | γ.1 ∈ S * K⁻¹}.Finite :=
  ((h.disc _ (hS.mul hK.inv)).preimage Subtype.val_injective.injOn).subset fun γ hγ => ⟨hγ, γ.2⟩
theorem Hyp.memLp {φ : H → ℂ} (c : Continuous φ) : MemLp φ 2 (μ.restrict D) := by
  obtain ⟨Q, hQ, e⟩ := h.cpt
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn c.continuousOn
  have := h.fin
  exact .of_bound c.aestronglyMeasurable C ((ae_restrict_mem h.ms).mono fun x hx => hC x (e hx))
theorem Hyp.dense (f : Lp ℂ 2 (μ.restrict D)) :
    f ∈ (LinearMap.range (closedInvariantToLp (cuspidalL2Space_closed_invariant (𝒩 := ∅) h.fd))).topologicalClosure := by
  classical
  obtain ⟨Q, hQ, e⟩ := h.cpt
  obtain ⟨χ, χ1, -, χs, χr⟩ := exists_continuous_one_zero_of_isCompact hQ isClosed_empty (by simp)
  set F := (h.finite_mem_mul_inv_of_isCompact χs hQ).toFinset
  refine Metric.mem_closure_iff.2 fun δ hδ => ?_
  have f0 : MemLp (D.indicator f) 2 μ := (memLp_indicator_iff_restrict h.ms).2 (Lp.memLp f)
  set ε := δ / (F.card + 1)
  have ε0 : 0 < ε := by positivity
  obtain ⟨g, -, hg, gc, gm⟩ := f0.exists_hasCompactSupport_eLpNorm_sub_le (by simp) (ε := ENNReal.ofReal ε)
    (by simpa using ε0)
  have sup : ∀ {K : Set H} {x} (γ : Γ), x ∈ K → (χ (γ * x) : ℂ) * g (γ * x) ≠ 0 → γ.1 ∈ tsupport χ * K⁻¹ :=
    fun {K x} γ hx hγ => ⟨_, subset_tsupport _ fun z => hγ (by rw [z]; simp), _, Set.inv_mem_inv.2 hx,
      mul_inv_cancel_right _ _⟩
  let P : H → ℂ := fun x => ∑ᶠ γ : Γ, (χ (γ * x) : ℂ) * g (γ * x)
  have Pc : Continuous P := continuous_finsum (fun γ => by fun_prop) fun x => by
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    exact ⟨K, hx, (h.finite_mem_mul_inv_of_isCompact χs hK).subset fun γ ⟨y, a, b⟩ => sup γ b a⟩
  have Pm : P ∈ C2S Γ μ D ∅ := ⟨Pc, fun γ hγ x => by
    simp only [P, ← mul_assoc]
    exact finsum_comp_equiv (Equiv.mulRight (⟨γ, hγ⟩ : Γ)) (f := fun γ : Γ => (χ (γ * x) : ℂ) * g (γ * x)),
    h.memLp Pc, fun _ h => h.elim⟩
  refine ⟨_, ⟨⟨P, Pm⟩, rfl⟩, ?_⟩
  have dj : ∀ᵐ x ∂μ.restrict D, ∀ γ : Γ, γ ≠ 1 → γ.1 * x ∉ D := by
    refine ae_all_iff.2 fun γ => ?_
    by_cases h1 : γ = 1
    · simp [h1]
    have := h.fd.aedisjoint (inv_ne_one.2 h1)
    refine (ae_restrict_iff' h.ms).2 (measure_mono_null (fun x hx => ?_) this)
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_not] at hx
    obtain ⟨a, -, b⟩ := hx
    exact ⟨Set.mem_inv_smul_set_iff.2 b, by simpa using a⟩
  let k : H → ℂ := fun y => (χ y : ℂ) * (D.indicator f - g) y
  have km : AEStronglyMeasurable k μ := (by fun_prop : Continuous fun y => (χ y : ℂ)).aestronglyMeasurable.mul (f0.sub gm).aestronglyMeasurable
  have ke : eLpNorm k 2 μ ≤ ENNReal.ofReal ε := (eLpNorm_mono km fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (χr y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (χr y).2).trans hg
  have ae : (f - closedInvariantToLp (cuspidalL2Space_closed_invariant (𝒩 := ∅) h.fd) ⟨P, Pm⟩ : Lp ℂ 2 (μ.restrict D)) =ᵐ[μ.restrict D]
      ∑ γ ∈ F, fun x => k (γ * x) := by
    filter_upwards [Lp.coeFn_sub f (closedInvariantToLp (cuspidalL2Space_closed_invariant (𝒩 := ∅) h.fd) ⟨P, Pm⟩), jH_ae_eq_restrict (cuspidalL2Space_closed_invariant (𝒩 := ∅) h.fd) ⟨P, Pm⟩,
      dj, ae_restrict_mem h.ms] with x h1 h2 h3 hx
    rw [h1, Pi.sub_apply, Finset.sum_apply]
    refine (congrArg (f x - ·) h2).trans ?_
    simp only [k, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single 1 (fun γ _ h1 => by simp [Set.indicator_of_notMem (h3 γ h1)]) fun h1 => (h1 (by
        simp only [F, Set.Finite.mem_toFinset]
        exact ⟨x, subset_tsupport _ (by simp [χ1 (e hx)]), _, Set.inv_mem_inv.2 (e hx), mul_inv_cancel x⟩)).elim]
      simp [χ1 (e hx), hx]
    · exact finsum_eq_sum_of_support_subset _ fun γ hγ => by
        rw [Set.Finite.coe_toFinset]; exact sup γ (e hx) hγ
  have m : ∀ γ : Γ, MeasurePreserving (fun x => γ.1 * x) μ μ := fun γ => measurePreserving_mul_left μ _
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae ae]
  have : eLpNorm (∑ γ ∈ F, fun x => k (γ * x)) 2 (μ.restrict D) ≤ ENNReal.ofReal (F.card * ε) := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ((eLpNorm_sum_le one_le_two).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ε) fun γ _ => ?_).trans (by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), nsmul_eq_mul, ENNReal.ofReal_natCast])
    exact (eLpNorm_comp_measurePreserving km (m γ)).trans_le ke
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) this).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
end UnitaryTraceComparison.Tr
end
end
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceComparison.Tr
open SymplecticTransfer EisensteinContinuation.N LocalHarmonicAnalysis
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
variable (Γ) in
def K (a : H → ℂ) (x z : H) : ℂ := ∑' δ : Γ, a (x⁻¹ * δ * z)
variable (Γ) in
def HasBoundedKernel (a : H → ℂ) : Prop := Measurable a ∧ ∃ M : ℝ, ∀ x y,
  Summable (fun δ : Γ => ‖a (x * δ * y)‖) ∧ ∑' δ : Γ, ‖a (x * δ * y)‖ ≤ M
theorem K_meas {a : H → ℂ} (ha : Measurable a) {Y : Type} [MeasurableSpace Y] {p q : Y → H} (hp : Measurable p)
    (hq : Measurable q) : Measurable fun t => K Γ a (p t) (q t) :=
  Measurable.tsum fun δ => ha.comp (by fun_prop)
theorem HasBoundedKernel.bd {a : H → ℂ} (ha : HasBoundedKernel Γ a) : ∃ M, ∀ x z, ‖K Γ a x z‖ ≤ M :=
  let ⟨M, hM⟩ := ha.2; ⟨M, fun x z => (norm_tsum_le_tsum_norm (hM _ _).1).trans (hM _ _).2⟩
theorem HasBoundedKernel.bm {a : H → ℂ} (ha : HasBoundedKernel Γ a) {Y : Type} [MeasurableSpace Y] {p q : Y → H} (hp : Measurable p)
    (hq : Measurable q) (ν : Measure Y) : IsBoundedMeasurable ν fun t => K Γ a (p t) (q t) :=
  ⟨(K_meas ha.1 hp hq).aestronglyMeasurable, let ⟨M, hM⟩ := ha.bd; ⟨M, fun _ => hM _ _⟩⟩
theorem K_r (a : H → ℂ) {γ} (hγ : γ ∈ Γ) (x z) : K Γ a x (γ * z) = K Γ a x z := by
  rw [K, K, ← (Equiv.mulRight (⟨γ, hγ⟩ : Γ)).tsum_eq fun δ => a (x⁻¹ * δ * z)]
  simp [mul_assoc]
theorem K_l (a : H → ℂ) {γ} (hγ : γ ∈ Γ) (x z) : K Γ a (γ * x) z = K Γ a x z := by
  rw [K, K, ← (Equiv.mulLeft (⟨γ, hγ⟩ : Γ)⁻¹).tsum_eq fun δ => a (x⁻¹ * δ * z)]
  simp [mul_assoc]
variable (h : Hyp Γ μ D)
include h
theorem Hyp.gb {a : H → ℂ} (m : Measurable a) (b : Bd Γ a) : HasBoundedKernel Γ a := by
  obtain ⟨Q, hQ, c⟩ := h.cover
  obtain ⟨M, hM⟩ := b _ (hQ.union hQ.inv)
  refine ⟨m, M, fun x y => ?_⟩
  obtain ⟨γ, hγ, q, hq, e⟩ := c x⁻¹
  obtain ⟨γ', hγ', q', hq', rfl⟩ := c y
  obtain rfl : x = q⁻¹ * γ⁻¹ := by rw [← mul_inv_rev, ← e, inv_inv]
  obtain ⟨s, t⟩ := hM q⁻¹ (.inr (Set.inv_mem_inv.2 hq)) q' (.inl hq')
  let ε : Γ ≃ Γ := (Equiv.mulLeft (⟨γ, hγ⟩ : Γ)⁻¹).trans (Equiv.mulRight ⟨γ', hγ'⟩)
  have e : (fun δ : Γ => ‖a (q⁻¹ * γ⁻¹ * δ * (γ' * q'))‖) = fun δ => ‖a (q⁻¹ * (ε δ : Γ) * q')‖ := by
    simp [ε, mul_assoc]
  rw [e]
  exact ⟨ε.summable_iff.2 s, (ε.tsum_eq fun δ => ‖a (q⁻¹ * δ * q')‖).trans_le t⟩
theorem Hyp.gb' {κ : H → ℂ} (m : Measurable κ) (b : ∃ M : ℝ, ∀ x, ‖κ x‖ ≤ M)
    (s : ∃ Q, IsCompact Q ∧ ∀ x ∉ Q, κ x = 0) : HasBoundedKernel Γ κ := h.gb m fun Q hQ => by
  obtain ⟨M, hM⟩ := b
  obtain ⟨S, hS, s⟩ := s
  set F := (h.finite_mem_mul_inv_of_isCompact (hQ.inv.mul hS) hQ).toFinset
  refine ⟨F.card • M, fun x hx y hy => ?_⟩
  have z : ∀ δ ∉ F, ‖κ (x * δ * y)‖ = 0 := fun δ hδ => norm_eq_zero.2 (s _ fun e => hδ (by
    rw [Set.Finite.mem_toFinset]
    exact ⟨_, ⟨_, Set.inv_mem_inv.2 hx, _, e, rfl⟩, _, Set.inv_mem_inv.2 hy, by simp [mul_assoc]⟩))
  refine ⟨summable_of_ne_finset_zero z, ?_⟩
  rw [tsum_eq_sum z]
  exact Finset.sum_le_card_nsmul _ _ _ fun _ _ => hM _
theorem Hyp.int {a : H → ℂ} (ha : HasBoundedKernel Γ a) : Integrable a μ := by
  obtain ⟨m, M, hM⟩ := ha
  have := h.fin
  refine ⟨m.aestronglyMeasurable, ?_⟩
  refine ((h.fd.lintegral_eq_tsum'' fun x => ‖a x‖ₑ).trans (lintegral_tsum (f := fun (γ : Γ) x => ‖a (γ * x)‖ₑ)
    fun γ => (m.comp (measurable_const_mul γ.1)).enorm.aemeasurable).symm).trans_lt ?_
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal M) fun x => ?_).trans_lt (by
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  obtain ⟨s, t⟩ := hM 1 x
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal t)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) s]
  simp [ofReal_norm_eq_enorm]
theorem Hyp.integral_unfold_fundamentalDomain {F : H → ℂ} (m : Measurable F) (hF : Integrable F μ) :
    ∫ x, F x ∂μ = ∫ x in D, ∑' δ : Γ, F (δ * x) ∂μ := by
  rw [h.fd.integral_eq_tsum'' F hF, integral_tsum (f := fun (γ : Γ) x => F (γ * x)) (fun γ => (m.comp (measurable_const_mul γ.1)).aestronglyMeasurable)]
  · rfl
  · exact ((h.fd.lintegral_eq_tsum'' fun x => ‖F x‖ₑ).symm.trans_lt hF.2).ne
theorem Hyp.integral_unfold_kernel {a B : H → ℂ} (ha : HasBoundedKernel Γ a) (m : Measurable B) {C} (b : ∀ x, ‖B x‖ ≤ C)
    (i : ∀ γ ∈ Γ, ∀ x, B (γ * x) = B x) (y : H) :
    ∫ z, a (y⁻¹ * z) * B z ∂μ = ∫ z in D, K Γ a y z * B z ∂μ := by
  rw [h.integral_unfold_fundamentalDomain (F := fun z => a (y⁻¹ * z) * B z) ((ha.1.comp (measurable_const_mul _)).mul m)
    (((h.int ha).comp_mul_left _).mul_bdd m.aestronglyMeasurable (.of_forall b))]
  simp only [K, ← tsum_mul_right, i _ (Subtype.prop _), mul_assoc]
theorem Hyp.conv {a κ : H → ℂ} (ha : HasBoundedKernel Γ a) (hκ : HasBoundedKernel Γ κ) (y x : H) :
    HasSum (fun δ : Γ => ∫ t, κ t * a (y⁻¹ * δ * x * t) ∂μ) (∫ z in D, K Γ a y z * K Γ κ x z ∂μ) := by
  obtain ⟨C, hC⟩ := hκ.bd
  obtain ⟨M, hM⟩ := hκ.2
  rw [← h.integral_unfold_kernel ha (B := fun z => K Γ κ x z) (K_meas hκ.1 measurable_const measurable_id) (hC x) (fun γ hγ => K_r κ hγ x),
    ← (Equiv.inv Γ).hasSum_iff]
  have ai := (h.int ha).comp_mul_left y⁻¹
  have := hasSum_integral_of_dominated_convergence (μ := μ) (F := fun (δ : Γ) z => a (y⁻¹ * z) * κ (x⁻¹ * δ * z))
    (f := fun z => a (y⁻¹ * z) * K Γ κ x z) (fun δ z => ‖a (y⁻¹ * z)‖ * ‖κ (x⁻¹ * δ * z)‖)
    (fun δ => ai.1.mul (hκ.1.comp (measurable_const_mul _)).aestronglyMeasurable)
    (fun δ => .of_forall fun z => norm_mul_le _ _) (.of_forall fun z => (hM _ _).1.mul_left _) (by
      simp only [tsum_mul_left]
      exact ai.norm.mul_bdd (c := M) (Measurable.tsum fun δ : Γ =>
        (hκ.1.comp (measurable_const_mul (x⁻¹ * δ))).norm).aestronglyMeasurable (.of_forall fun z => by
          rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]; exact (hM _ _).2))
    (.of_forall fun z => (hM _ _).1.of_norm.hasSum.mul_left _)
  refine (congrArg (HasSum · _) (funext fun δ => ?_)).mp this
  rw [← integral_mul_left_eq_self _ (δ.1⁻¹ * x)]
  simp [mul_assoc, mul_comm (κ _)]
variable {r : ℕ} {a κ : Fin r → H → ℂ} {φ : H → ℂ} (ha : ∀ j, HasBoundedKernel Γ (a j)) (hκ : ∀ j, HasBoundedKernel Γ (κ j))
  (hφ : ∀ g, φ g = ∑ j, ∫ y, κ j y * a j (g * y) ∂μ)
include ha hκ hφ
theorem Hyp.Kφ (y x : H) : K Γ φ y x = ∑ j, ∫ z in D, K Γ (a j) y z * K Γ (κ j) x z ∂μ := by
  simp only [K, hφ]
  exact (hasSum_sum fun j _ => h.conv (ha j) (hκ j) y x).tsum_eq
theorem Hyp.swap {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {p q : Y → H}
    (hp : Measurable p) (hq : Measurable q) {c : Y → ℂ} (m : Measurable c) {C} (b : ∀ t, ‖c t‖ ≤ C) :
    ∑ j, ∫ z in D, ∫ t, c t * (K Γ (a j) (p t) z * K Γ (κ j) (q t) z) ∂ν ∂μ = ∫ t, c t * K Γ φ (p t) (q t) ∂ν := by
  have := h.fin
  have I : ∀ j, Integrable (fun w : H × Y => c w.2 * (K Γ (a j) (p w.2) w.1 * K Γ (κ j) (q w.2) w.1))
      ((μ.restrict D).prod ν) := fun j =>
    (IsBoundedMeasurable.smul ⟨(m.comp measurable_snd).aestronglyMeasurable, C, fun _ => b _⟩
      (((ha j).bm (hp.comp measurable_snd) measurable_fst _).smul
        ((hκ j).bm (hq.comp measurable_snd) measurable_fst _))).int
  simp only [h.Kφ ha hκ hφ, Finset.mul_sum, ← integral_const_mul]
  rw [integral_finsetSum _ fun j _ => (I j).integral_prod_right]
  exact Finset.sum_congr rfl fun j _ => integral_integral_swap (I j)
end UnitaryTraceComparison.Tr
end
end
