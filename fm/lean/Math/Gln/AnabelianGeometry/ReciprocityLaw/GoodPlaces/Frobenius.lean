import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Generic
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.FrobeniusDensity
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Frobenius

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
open NumberField Filter Topology MeasureTheory Galois AlgEquiv
open scoped Pointwise

theorem measureReal_preimage {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsMulLeftInvariant]
    [IsProbabilityMeasure μ] [Group G] [Fintype G] {q : E →* G} (hq : Function.Surjective q)
    (hc : IsLocallyConstant q) (C : Set G) : μ.real (q ⁻¹' C) = C.ncard / Fintype.card G := by
  have fibre : ∀ g, μ.real (q ⁻¹' {g}) = μ.real q.ker := hq.forall.2 fun e => by
    rw [Measure.real, Measure.real, ← measure_preimage_mul μ e]
    congr 2
    ext
    simp
  have sum (C : Finset G) : μ.real (q ⁻¹' C) = C.card * μ.real q.ker := by
    simp only [← sum_measureReal_preimage_singleton (μ := μ) C fun _ _ => (hc _).measurableSet,
      fibre, Finset.sum_const, nsmul_eq_mul]
  lift C to Finset G using C.toFinite
  have total : Fintype.card G * μ.real q.ker = 1 := by simpa using (sum .univ).symm
  rw [sum, eq_inv_of_mul_eq_one_right total, Set.ncard_coe_finset, div_eq_mul_inv]

variable (h : IntegralRep.Main) {K : Type} [Field K] [NumberField K]
include h

theorem hasLogMean_one : HasLogMean (fun _ : Place K => 1) 1 := by
  choose φ hφ using exists_isFrobenius (K := K)
  simpa using hasLogMean_fixedPoints h (G := Unit) (p := 1) (fun _ => ⟨1, rfl⟩) (.const 1)
    (by simp) hφ Unit

variable {X : Extension K} {ℓ N : ℕ} [Fact ℓ.Prime] {ρ : X.E →ₜ* GL (Fin N) ℚ_[ℓ]}
  (hΔ : ∀ᶠ e in 𝓝 1, e ∈ X.Δ → ρ e = 1)
include hΔ

theorem exists_hasLogMean [MeasurableSpace X.E] [BorelSpace X.E] (μ : Measure X.E)
    [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] {W : Set X.E} (hW : IsOpen W)
    (hZ : ∀ e, ¬ IsGeneric ρ e → e ∈ W) : ∃ (B : Set (Place K)) (F : Set X.E), IsClosed F ∧ F ⊆ W ∧
    HasLogMean (B.indicator 1) (μ.real F) ∧
    ∀ v ∉ B, ∀ e, IsFrobenius v (X.proj e) → IsGeneric ρ e := by
  obtain ⟨U, hU, sub⟩ := compact_open_separated_mul_right
    ((isOpen_isGeneric ρ).isClosed_compl.isCompact.image X.continuous)
    (hW.isClosed_compl.isCompact.image X.continuous).isClosed.isOpen_compl <| by
    rintro _ ⟨e, he, rfl⟩ ⟨e', he', eq⟩
    refine he' (hZ _ ?_)
    rwa [IsGeneric, rootPart_eq_of_mem hΔ (g' := e) (by simp [eq])]
  obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois U).1 hU
  have : NumberField L := .of_module_finite K L
  have onto := restrictNormalHom_surjective (F := K) (K₁ := L) (AlgebraicClosure K)
  have const := (IsLocallyConstant.iff_continuous _).2 (InfiniteGalois.restrictNormalHom_continuous
    L.toIntermediateField)
  let q := (restrictNormalHom L).comp X.proj
  have hq : Function.Surjective q := onto.comp X.surjective
  have hc : IsLocallyConstant q := const.comp_continuous X.continuous
  let C := q '' {e | ¬ IsGeneric ρ e}
  have (v : Place K) : ∃ φ, IsFrobenius v φ ∧
      (restrictNormalHom L φ ∉ C → ∀ e, IsFrobenius v (X.proj e) → IsGeneric ρ e) := by
    by_cases! hv : ∀ e, IsFrobenius v (X.proj e) → IsGeneric ρ e
    · exact (exists_isFrobenius v).imp fun _ hφ => ⟨hφ, fun _ => hv⟩
    · obtain ⟨e, he, hg⟩ := hv
      exact ⟨_, he, fun h => (h ⟨e, hg, rfl⟩).elim⟩
  choose φ hφ hC using this
  refine ⟨{v | restrictNormalHom L (φ v) ∈ C}, q ⁻¹' C, ⟨hc Cᶜ⟩, ?_, ?_, hC⟩
  · rintro e ⟨z, hz, eq⟩
    have : X.proj (z⁻¹ * e) ∈ L.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker]
      exact (q.eq_iff.1 eq.symm : z⁻¹ * e ∈ q.ker)
    exact not_not.1 fun he => sub (Set.mul_mem_mul ⟨z, hz, rfl⟩ (hL this)) ⟨e, he, by simp⟩
  rw [measureReal_preimage μ hq hc]
  refine hasLogMean_indicator h onto const (FrobeniusDense.eventually_restrict_eq_one L) hφ ?_ ?_
  · rintro _ ⟨e, he, rfl⟩ y
    obtain ⟨a, rfl⟩ := hq y
    exact ⟨a * e * a⁻¹, (isGeneric_conj ρ).not.2 he, by simp⟩
  · rintro _ ⟨e, he, rfl⟩ n hn
    exact ⟨e ^ n, (isGeneric_pow ρ hn).not.2 he, map_pow ..⟩

theorem frequently_isGeneric :
    ∃ᶠ v : Place K in cofinite, ∀ e, IsFrobenius v (X.proj e) → IsGeneric ρ e := by
  borelize X.E
  let μ : Measure X.E := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  obtain ⟨g, hg⟩ := exists_isGeneric ρ
  obtain ⟨B, F, hF, sub, mean, hB⟩ := exists_hasLogMean h hΔ μ (isOpen_ne (x := g))
    fun e he eq => he (eq ▸ hg)
  intro hv
  have one : μ.real F = 1 := tendsto_nhds_unique (mean.of_eventuallyEq (b := fun _ => 1)
    (hv.mono fun v hv => Set.indicator_of_mem (not_not.1 (mt (hB v) hv)) _)) (hasLogMean_one h)
  exact hF.isOpen_compl.measure_ne_zero μ ⟨g, fun h => sub h rfl⟩
    ((prob_compl_eq_zero_iff hF.measurableSet).2 ((ENNReal.toReal_eq_one_iff _).1 one))

theorem IsExpanding.naturalDensityOne {ι : ℚ_[ℓ] →+* ℂ} {x : X.E} (hx : IsExpanding ρ ι x) :
    NaturalDensityOne {v : Place K | ∀ e, IsFrobenius v (X.proj e) → rootPart (ρ e).val = ⊥} := by
  borelize X.E
  let μ : Measure X.E := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have ae := hx.ae_rootPart_eq_bot μ
  obtain ⟨g, hg⟩ := ae.exists
  refine naturalDensityOne_of_hasLogMean h (hasLogMean_one h) fun ε hε => ?_
  obtain ⟨W, hZ, hW, lt⟩ := Set.exists_isOpen_lt_of_lt _ _
    ((ae_iff.1 ae).trans_lt (ENNReal.ofReal_pos.2 hε))
  obtain ⟨B, F, -, sub, mean, hB⟩ := exists_hasLogMean h hΔ μ hW fun e he =>
    hZ fun h0 => he fun _ => (Submodule.finrank_eq_zero.2 h0).trans_le (Nat.zero_le _)
  exact ⟨B, _, Set.compl_subset_comm.1 fun v hv e he => (hB v hv e he).eq_bot hg,
    ENNReal.toReal_lt_of_lt_ofReal ((measure_mono sub).trans_lt lt), mean⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
