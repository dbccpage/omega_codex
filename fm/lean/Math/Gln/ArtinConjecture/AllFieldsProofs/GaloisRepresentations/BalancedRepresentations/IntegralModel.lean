import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.InteriorBoundaryClasses
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology
noncomputable section
namespace ArtinAllFieldsLemmas.CharacterPowerDeterminant
variable {p : ℕ} [Fact p.Prime] {K : Type} [Group K]

theorem mem_padicIntegers_iff_norm_le_one₅ (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

theorem isOpen_padicIntegers : IsOpen ((Ol p : Set (Ql p))) := by
  have : (Ol p : Set (Ql p)) = Metric.closedBall 0 1 := by
    ext x
    rw [SetLike.mem_coe, mem_padicIntegers_iff_norm_le_one₅, Metric.mem_closedBall, dist_zero_right]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall 0 one_ne_zero

theorem mul_entry_mem_padicIntegers {n : ℕ} {A B : Matrix (Fin n) (Fin n) (Ql p)} (hA : ∀ s t, A s t ∈ Ol p)
    (hB : ∀ s t, B s t ∈ Ol p) : ∀ s t, (A * B) s t ∈ Ol p := fun s t => by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hA s k) (hB k t)

theorem one_entry_mem_padicIntegers {n : ℕ} : ∀ s t : Fin n, (1 : Matrix (Fin n) (Fin n) (Ql p)) s t ∈ Ol p := fun s t => by
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

def IntegralMatrixSubgroup {n : ℕ} (σ : K →* Matrix (Fin n) (Fin n) (Ql p)) : Subgroup K where
  carrier := {x | ∀ s t, σ x s t ∈ Ol p ∧ σ x⁻¹ s t ∈ Ol p}
  one_mem' := by
    simp only [Set.mem_setOf_eq, inv_one, map_one]
    exact fun s t => ⟨one_entry_mem_padicIntegers s t, one_entry_mem_padicIntegers s t⟩
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    intro s t
    refine ⟨?_, ?_⟩
    · rw [map_mul]
      exact mul_entry_mem_padicIntegers (fun s t => (hx s t).1) (fun s t => (hy s t).1) s t
    · rw [mul_inv_rev, map_mul]
      exact mul_entry_mem_padicIntegers (fun s t => (hy s t).2) (fun s t => (hx s t).2) s t
  inv_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq, inv_inv] at hx ⊢
    exact fun s t => ⟨(hx s t).2, (hx s t).1⟩

theorem isOpen_NS [TopologicalSpace K] [IsTopologicalGroup K] {n : ℕ} (σ : K →* Matrix (Fin n) (Fin n) (Ql p))
    (hc : Continuous σ) : IsOpen (IntegralMatrixSubgroup σ : Set K) := by
  have : (IntegralMatrixSubgroup σ : Set K) = ⋂ s, ⋂ t, ((fun x => σ x s t) ⁻¹' (Ol p : Set (Ql p)) ∩
      (fun x => σ x⁻¹ s t) ⁻¹' (Ol p : Set (Ql p))) := by
    ext x
    simp [IntegralMatrixSubgroup]
  rw [this]
  exact isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite fun t =>
    (isOpen_padicIntegers.preimage (hc.matrix_elem s t)).inter
      (isOpen_padicIntegers.preimage ((hc.comp continuous_inv).matrix_elem s t))

theorem cover [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] (N : Subgroup K)
    (hN : IsOpen (N : Set K)) : ∃ T : Finset K, ∀ h, ∃ t ∈ T, t⁻¹ * h ∈ N := by
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x : K => (fun g => x⁻¹ * g) ⁻¹' (N : Set K))
    (fun x => hN.preimage (by fun_prop)) (fun g _ => Set.mem_iUnion.2 ⟨g, by simp⟩)
  refine ⟨T, fun h => ?_⟩
  obtain ⟨t, ht, hh⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ h))
  exact ⟨t, ht, hh⟩

theorem integ [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] {n : ℕ}
    (σ : K →* Matrix (Fin n) (Fin n) (Ql p)) (hc : Continuous σ) (E : Cf p) (hE : FiniteDimensional ℚ_[p] E)
    (hm : ∀ g s t, σ g s t ∈ E) :
    ∃ (E' : Cf p) (G G' : Matrix (Fin n) (Fin n) (Ql p)), FiniteDimensional ℚ_[p] E' ∧ E ≤ E' ∧
      G * G' = 1 ∧ G' * G = 1 ∧ ∀ g s t, (G' * σ g * G) s t ∈ OE E' := by
  obtain ⟨T, hT⟩ := cover (IntegralMatrixSubgroup σ) (isOpen_NS σ hc)
  obtain ⟨G, G', W, h1, h2, hW⟩ := NonPolarizableAndCovers.J.StableLatticeIntegralConjugate.lattice σ (IntegralMatrixSubgroup σ) T hT (fun x hx i j => (hx i j).1)
  let S : Set (Ql p) := Set.range (fun st : Fin n × Fin n => G st.1 st.2) ∪
    Set.range (fun st : Fin n × Fin n => G' st.1 st.2)
  haveI hfin : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI := hE
  refine ⟨E ⊔ IntermediateField.adjoin ℚ_[p] S, G, G', inferInstance, le_sup_left, h1, h2, fun g s t => ?_⟩
  have hS : ∀ x ∈ S, x ∈ E ⊔ IntermediateField.adjoin ℚ_[p] S := fun x hx =>
    (le_sup_right : IntermediateField.adjoin ℚ_[p] S ≤ _) (IntermediateField.subset_adjoin ℚ_[p] S hx)
  have hEE : ∀ x ∈ E, x ∈ E ⊔ IntermediateField.adjoin ℚ_[p] S := fun x hx =>
    (le_sup_left : E ≤ _) hx
  have hmem : (G' * σ g * G) s t ∈ E ⊔ IntermediateField.adjoin ℚ_[p] S := by
    rw [Matrix.mul_apply]
    refine sum_mem fun k _ => mul_mem ?_ (hS _ (Set.mem_union_left _ ⟨(k, t), rfl⟩))
    rw [Matrix.mul_apply]
    exact sum_mem fun j _ => mul_mem (hS _ (Set.mem_union_right _ ⟨(s, j), rfl⟩)) (hEE _ (hm g j k))
  have hOl : (G' * σ g * G) s t ∈ Ol p := by
    rw [← hW g, Matrix.map_apply]
    exact (W g s t).2
  rw [LocalLiftingRing.OE, Subring.mem_inf]
  exact ⟨hmem, hOl⟩

end ArtinAllFieldsLemmas.CharacterPowerDeterminant
