import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.InvariantMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicAverages
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι]

abbrev DD (k : Type) [Field k] [NumberField k] (ι : Type) : Set (ι → Ad k) := Set.univ.pi fun _ : ι => D0 k

theorem existsUnique_rational_add_mem_fundamentalDomain_pi (hex : ∀ x : Ad k, ∃! ξ : k, algebraMap k _ ξ + x ∈ D0 k) (x : ι → Ad k) :
    ∃! ξ : ι → k, ra ξ + x ∈ DD k ι := by
  choose f hf hu using fun i => hex (x i)
  exact ⟨f, fun i _ => hf i, fun η hη => funext fun i => hu i (η i) (hη i (Set.mem_univ i))⟩

theorem isAddFundamentalDomain_of_existsUnique {μ : Measure (ι → Ad k)} {E : Set (ι → Ad k)} (hE : NullMeasurableSet E μ)
    (h : ∀ x, ∃! ξ : ι → k, ra ξ + x ∈ E) : IsAddFundamentalDomain (RationalPointsSubgroup₂ k ι) E μ := by
  refine IsAddFundamentalDomain.mk' hE fun x => ?_
  obtain ⟨ξ, hξ, hu⟩ := h x
  refine ⟨⟨ra ξ, (mem_Gm _).2 ⟨ξ, rfl⟩⟩, hξ, ?_⟩
  rintro ⟨g, hg⟩ hgx
  obtain ⟨η, rfl⟩ := (mem_Gm g).1 hg
  have := hu η hgx
  subst this; rfl

theorem mDD (hm : MeasurableSet (D0 k)) : MeasurableSet (DD k ι) := MeasurableSet.univ_pi fun _ => hm

theorem periodic_vadd_rationalPoints {F : (ι → Ad k) → ℂ} (hP : Per F) (g : RationalPointsSubgroup₂ k ι) (x : ι → Ad k) : F (g +ᵥ x) = F x := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨ξ, rfl⟩ := (mem_Gm g).1 hg
  exact hP ξ x

theorem measure_fundamentalDomain_pi_eq_one [(muA k).IsAddHaarMeasure] (h1 : muA k (D0 k) = 1) : muP k ι (DD k ι) = 1 := by
  unfold muP DD; rw [Measure.pi_pi]; simp [h1]

theorem iOn {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {f : X → ℂ} (hf : Continuous f) {s K : Set X} (hK : IsCompact K) (hs : s ⊆ K) :
    IntegrableOn f s μ := (hf.continuousOn.integrableOn_compact hK).mono_set hs

theorem isCompact_of_domain_subset_box (hb : ∃ R, D0 k ⊆ box R) (hc : ∀ R : ℝ, IsCompact (box (k := k) R)) :
    ∃ K : Set (ι → Ad k), IsCompact K ∧ DD k ι ⊆ K := by
  obtain ⟨R, hR⟩ := hb
  exact ⟨Set.univ.pi fun _ => box R, isCompact_univ_pi fun _ => hc R, Set.pi_mono fun _ _ => hR⟩

theorem le1 [(muA k).IsAddHaarMeasure] (h1 : muA k (D0 k) = 1) (F : (ι → Ad k) → ℂ) (C : ℝ) (hF : ∀ x, ‖F x‖ ≤ C) :
    ‖avg F‖ ≤ C := by
  unfold avg
  have h := norm_setIntegral_le_of_norm_le_const (μ := muP k ι) (s := DD k ι) (f := F) (by rw [measure_fundamentalDomain_pi_eq_one h1]; simp)
    (fun x _ => hF x)
  simpa [Measure.real, measure_fundamentalDomain_pi_eq_one h1] using h

theorem shift1 [(muA k).IsAddHaarMeasure] (hex : ∀ x : Ad k, ∃! ξ : k, algebraMap k _ ξ + x ∈ D0 k)
    (hm : MeasurableSet (D0 k)) (F : (ι → Ad k) → ℂ) (y : ι → Ad k) (hP : Per F) :
    avg (fun x => F (x + y)) = avg F := by
  have : (muP k ι).IsAddHaarMeasure := by unfold muP; infer_instance
  have := vaddInvariantMeasure_rational (k := k) (ι := ι)
  have := cG (k := k) (ι := ι)
  set s : Set (ι → Ad k) := (fun z => z + -y) ⁻¹' DD k ι
  have hs : IsAddFundamentalDomain (RationalPointsSubgroup₂ k ι) s (muP k ι) := by
    refine isAddFundamentalDomain_of_existsUnique ((mDD hm).preimage (measurable_add_const _)).nullMeasurableSet fun x => ?_
    simpa only [s, Set.mem_preimage, add_assoc] using existsUnique_rational_add_mem_fundamentalDomain_pi hex (x + -y)
  have hD : IsAddFundamentalDomain (RationalPointsSubgroup₂ k ι) (DD k ι) (muP k ι) := isAddFundamentalDomain_of_existsUnique (mDD hm).nullMeasurableSet (existsUnique_rational_add_mem_fundamentalDomain_pi hex)
  have hpre : (fun x => x + y) ⁻¹' s = DD k ι := by ext x; simp [s]
  show ∫ x in DD k ι, F (x + y) ∂muP k ι = ∫ x in DD k ι, F x ∂muP k ι
  calc ∫ x in DD k ι, F (x + y) ∂muP k ι = ∫ x in (fun x => x + y) ⁻¹' s, F (x + y) ∂muP k ι := by rw [hpre]
    _ = ∫ x in s, F x ∂muP k ι :=
      (measurePreserving_add_right (muP k ι) y).setIntegral_preimage_emb (measurableEmbedding_addRight y) F s
    _ = _ := hs.setIntegral_eq hD (periodic_vadd_rationalPoints hP)

end GeneralLinearForms.Proofs₂.AdelicAverages
