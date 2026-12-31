import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.Top
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section Alg
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K') {R : ℕ}

def mapSeriesVector (v : Fin R → PowerSeries K) : Fin R → PowerSeries K' := fun r => PowerSeries.map φ (v r)

theorem Φ_comb {ι : Type} (s : Finset ι) (c : ι → K) (v : ι → Fin R → PowerSeries K) :
    mapSeriesVector φ (∑ i ∈ s, c i • v i) = ∑ i ∈ s, φ (c i) • mapSeriesVector φ (v i) := by
  funext r
  ext n
  simp [mapSeriesVector]

theorem linearIndependent_mapSeriesVector {ι : Type} [Fintype ι] {v : ι → Fin R → PowerSeries K} (hv : LinearIndependent K v) :
    LinearIndependent K' fun i => mapSeriesVector φ (v i) := by
  letI := φ.toAlgebra
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc i
  refine (Module.forall_dual_apply_eq_zero_iff K (c i)).mp fun l => hv (fun j => l (c j)) ?_ i
  funext r
  ext n
  have h := congrArg (fun w => l (PowerSeries.coeff n (w r))) hc
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, mapSeriesVector, PowerSeries.coeff_smul, PowerSeries.coeff_map,
    smul_eq_mul, Pi.zero_apply, map_zero] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (c j), mul_comm, ← smul_eq_mul, ← map_smul]
  rfl

theorem finrank_span_mapSeriesVector (P : Submodule K (Fin R → PowerSeries K)) [FiniteDimensional K P] :
    FiniteDimensional K' (Submodule.span K' (mapSeriesVector φ '' (P : Set (Fin R → PowerSeries K)))) ∧
    Module.finrank K' (Submodule.span K' (mapSeriesVector φ '' (P : Set (Fin R → PowerSeries K)))) = Module.finrank K P := by
  let b := Module.finBasis K P
  have h1 : Submodule.span K' (mapSeriesVector φ '' (P : Set (Fin R → PowerSeries K))) = Submodule.span K' (Set.range fun i => mapSeriesVector φ (b i)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨v, hv, rfl⟩
      have : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : Fin R → PowerSeries K) := by
        have := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
        rw [Submodule.coe_sum] at this
        exact this.symm
      rw [this, Φ_comb]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, (b i).2, rfl⟩
  rw [h1]
  refine ⟨FiniteDimensional.span_of_finite _ (Set.finite_range _), ?_⟩
  exact (finrank_span_eq_card (linearIndependent_mapSeriesVector φ (b.linearIndependent.map' P.subtype P.ker_subtype))).trans
    (Fintype.card_fin _)

theorem mem_span_mapSeriesVector_of_constantCoeff (P : Submodule K (Fin R → PowerSeries K)) (w : Fin R → PowerSeries K')
    (hw : w ∈ Submodule.span K' (mapSeriesVector φ '' (P : Set (Fin R → PowerSeries K)))) (h0 : ∀ r, PowerSeries.constantCoeff (w r) = 0) :
    w ∈ Submodule.span K' (mapSeriesVector φ '' {v | v ∈ P ∧ ∀ r, PowerSeries.constantCoeff (v r) = 0}) := by
  classical
  letI := φ.toAlgebra
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.mp hw
  choose v hv hv' using fun i => (g i).2
  let b := Module.Basis.ofVectorSpace K K'
  let S := Finset.univ.biUnion fun i => (b.repr (c i)).support
  have hc : ∀ i, c i = ∑ a ∈ S, φ (b.repr (c i) a) * b a := fun i => by
    conv_lhs => rw [← b.linearCombination_repr (c i)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (b.repr (c i)).support) (Finset.mem_univ i)) _ (by simp)]
    rfl
  have hs : ∑ i, c i • (g i : Fin R → PowerSeries K') = ∑ a ∈ S, b a • mapSeriesVector φ (∑ i, b.repr (c i) a • v i) := by
    simp only [Φ_comb, Finset.smul_sum, smul_smul, hv']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    conv_lhs => rw [hc i]
    simp only [mul_comm]
  rw [hs] at h0 ⊢
  refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,
    ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i), fun r => ?_⟩, rfl⟩)
  refine linearIndependent_iff'.mp b.linearIndependent S
    (fun a => PowerSeries.constantCoeff ((∑ i, b.repr (c i) a • v i) r)) ?_ a ha
  rw [← h0 r, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, mul_comm, mapSeriesVector,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map φ _), PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl
end Alg

theorem hol_map_of_isometry {p : ℕ} [Fact p.Prime] {K K' : Type} [NontriviallyNormedField K] [CharZero K]
    [NontriviallyNormedField K'] [CharZero K'] (φ : K →+* K') (hφ : ∀ a, ‖φ a‖ = ‖a‖) {h : ℕ}
    (β : (Fin h → ℤ_[p]) → K) {f : PowerSeries K} (hf : Hol β f) :
    Hol (fun a => φ (β a)) (PowerSeries.map φ f) := by
  intro r hr
  obtain ⟨T, g, h1, h2⟩ := hf r hr
  refine ⟨T, fun a => PowerSeries.map φ (g a), ?_, fun a ha => ?_⟩
  · rw [h1, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, es, es, ← PowerSeries.map_exp φ, PowerSeries.rescale_map]
  · simpa only [Conv, PowerSeries.coeff_map, hφ] using h2 a ha

end
end AbsoluteGrothendieck.ConstantClassPlane.Top
