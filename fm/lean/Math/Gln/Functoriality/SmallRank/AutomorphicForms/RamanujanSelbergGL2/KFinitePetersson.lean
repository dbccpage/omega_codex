import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.SphericalCoefficientOneBlock
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GT.Spa
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath
theorem pack2 {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
    {μ : Measure H} [μ.IsHaarMeasure] {D : Set H} {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
    (h : CuspRep Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
    (hf : μ D < ⊤) (hs : Smoother Γ 𝒩 μ D) {A : H → ℂ} (cA : MemLp A 2 (μ.restrict D)) :
    ∃ (E : URep H) (i : σ →ₗ[ℂ] E.E), Function.Injective i ∧ DenseRange i ∧
    (∀ g (φ ψ : σ), ψ.1 = rt g φ.1 → i ψ = E.ρ g (i φ)) ∧ CompactApproximateIdentity (ur E) μ ∧
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasure ν] (p : X → H), Continuous p →
      ∀ α : X → ℂ, Continuous α → ∀ φ : σ, ∃ ψ : σ, (ψ.1 = fun g => ∫ x, α x * φ.1 (g * p x) ∂ν) ∧
        i ψ = ∫ x, α x • E.ρ (p x) (i φ) ∂ν) ∧
    ∃ ℓ : E.E → ℂ, Continuous ℓ ∧ ∀ ψ : σ, ℓ (i ψ) = conj (UnitaryTraceComparison.CuspidalHeckePairing.ip μ D A ψ.1) := by
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  refine ⟨hsURep h hD hΓ, EisensteinContinuation.N.jH h.1, EisensteinContinuation.N.hilbertEmbedding_injective h.1 hD, EisensteinContinuation.N.denseRange_jH h.1, fun g φ ψ e => ?_,
    compactApproximateIdentity_of_smoother h.1 hD hΓ hf hs, fun X _ _ _ _ _ ν _ p hp α hα φ => ?_,
    fun x : EisensteinContinuation.N.HS h.1 => inner ℂ (cA.toLp A) x.1, ?_, fun ψ => ?_⟩
  · exact (congrArg _ (Subtype.ext e)).trans (EisensteinContinuation.N.π0_j h.1 hD g φ).symm
  · obtain ⟨m, e⟩ := EisensteinContinuation.N.integral_smul_rep_jH_eq_jH_conv h.1 hD ν hp hα (.of_compactSpace _) φ
    exact ⟨_, rfl, e.symm⟩
  · exact (innerSL ℂ (cA.toLp A)).continuous.comp
      (continuous_subtype_val (p := (· ∈ (LinearMap.range (EisensteinContinuation.N.closedInvariantToLp h.1)).topologicalClosure)))
  · rw [UnitaryTraceComparison.CuspidalHeckePairing.ip, ← integral_conj]
    refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
    filter_upwards [EisensteinContinuation.N.jH_ae_eq_restrict h.1 ψ, MemLp.coeFn_toLp cA] with y h1 h2
    rw [h1, h2]; simp [mul_comm]
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem dat2 (π : Cusp K (Fin n)) {s : ℂ} (hs : Cen π.1 s) {μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))} {D}
    (hμ : μ.IsHaarMeasure) (hD : IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (h : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D (π.1.map res1))
    {A : AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ} (cA : MemLp A 2 (μ.restrict D)) :
    ∃ (Dt : Dat π) (ℓ : Dt.E.E → ℂ), Continuous ℓ ∧ ∀ ψ : π.1, ℓ (Dt.i ψ) = conj (UnitaryTraceComparison.CuspidalHeckePairing.ip μ D A (res1 ψ.1)) := by
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  obtain ⟨E, i, i1, i2, i3, i4, i5, ℓ, c, e⟩ := pack2 h hD Γ1_fin hf sm cA
  let r := (res1 (K := K) (ι := Fin n)).submoduleMap π.1
  have rs := (res1 (K := K) (ι := Fin n)).submoduleMap_surjective π.1
  have ri : Function.Injective r := fun a b e => Subtype.ext (funext fun g => by
    rw [hs.eq a.2, hs.eq b.2]; exact congrArg _ (congrFun (congrArg Subtype.val e) (AutomorphicRepresentationsGL.pj g)))
  have k : ∀ φ ∈ π.1, ∀ g x, φ (g * x) = Complex.exp (s * tG g) * (Complex.exp (s * tG x) * φ (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj x).1) :=
    fun φ hφ g x => by rw [hs.eq hφ, logNormDet_mul, AutomorphicRepresentationsGL.normOneProj_mul]; push_cast; rw [mul_add, Complex.exp_add, mul_assoc]
  refine ⟨⟨s, unitaryPullback E pjH AutomorphicRepresentationsGL.continuous_normOneProj fun g => ⟨g.1, AutomorphicRepresentationsGL.normOneProj_coe g⟩, i ∘ₗ r, i1.comp ri,
    (congrArg Dense (rs.range_comp i)).mpr i2, fun g φ => ?_,
    ⟨μ.map Subtype.val, ⟨fun C hC => ?_⟩, compactApproximateIdentity_ucomp_map_val E μ i4⟩, fun X _ _ _ _ _ ν _ p hp α hα φ => ?_⟩, ℓ, c, fun ψ => e (r ψ)⟩
  · refine .trans ?_ (congrArg _ (i3 (AutomorphicRepresentationsGL.pj g) (r φ) ⟨_, h.1.2.1 _ _ (r φ).2⟩ rfl))
    rw [← map_smul]
    refine congrArg i (Subtype.ext (funext fun x => ?_))
    have := k _ φ.2 x.1 g
    rw [tG_eq_zero_of_mem_G1, AutomorphicRepresentationsGL.normOneProj_coe] at this
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
    exact this
  · rw [me.map_apply]
    exact (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top
  · obtain ⟨ψ, e1, e2⟩ := i5 X ν _ (AutomorphicRepresentationsGL.continuous_normOneProj.comp hp) (fun x => α x * Complex.exp (s * tG (p x)))
      (by have := continuous_logNormDet (K := K) (ι := Fin n); fun_prop) (r φ)
    obtain ⟨ψ, rfl⟩ := rs ψ
    refine ⟨ψ, funext fun g => ?_, e2⟩
    rw [hs.eq ψ.2, show ψ.1 (AutomorphicRepresentationsGL.pj g).1 = _ from congrFun e1 (AutomorphicRepresentationsGL.pj g), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [k _ φ.2 g (p x)]
    show _ * (_ * φ.1 (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj (p x)).1) = _
    ring
theorem fin_ne (π : Cusp K (Fin n)) {s : ℂ} (hs : Cen π.1 s) {μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))} {D}
    (hμ : μ.IsHaarMeasure) (hD : IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (h : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D (π.1.map res1))
    {A : AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ} (cA : MemLp A 2 (μ.restrict D)) {ψ₀} (m : ψ₀ ∈ π.1)
    (ne : UnitaryTraceComparison.CuspidalHeckePairing.ip μ D A (res1 ψ₀) ≠ 0) : ∃ ψ ∈ π.fin, UnitaryTraceComparison.CuspidalHeckePairing.ip μ D A (res1 ψ) ≠ 0 := by
  obtain ⟨Dt, ℓ, c, e⟩ := dat2 π hs hμ hD h cA
  have T : Tp K n := ⟨locallyProfinite_GL_finiteAdeles, Kf_open⟩
  obtain ⟨x, x0, hx⟩ := (WhittakerFunctionals.dense_kFinite_vectors Dt.E (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄).inter_open_nonempty {x | ℓ x ≠ 0}
    (isOpen_ne_fun c continuous_const) ⟨Dt.i ⟨ψ₀, m⟩, by simpa [e] using ne⟩
  obtain ⟨ψ, rfl⟩ := Dt.range T hx
  exact ⟨ψ.1, (Dt.fin_iff ψ).2 hx, by simpa [e] using x0⟩
end GT.Spa
