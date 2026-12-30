import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalStatements
open Set Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
namespace SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

theorem baire (A B : Subgroup G) (hA : IsClosed (A : Set G)) (hB : IsClosed (B : Set G)) (w : G)
    (Z : Set G) (hZ : ∀ g, g ∈ Z ↔ ∃ a ∈ A, ∃ b ∈ B, g = a * w * b) (hc : IsLocallyClosed Z)
    (C : Set G) (hC : IsCompact C) (hCZ : C ⊆ Z) :
    ∃ D, IsCompact D ∧ D ⊆ B ∧ ∀ g ∈ C, ∃ a ∈ A, ∃ d ∈ D, g = a * w * d := by
  have : LocallyCompactSpace Z := hc.locallyCompactSpace
  have : Nonempty Z := ⟨⟨w, (hZ w).2 ⟨1, A.one_mem, 1, B.one_mem, by simp⟩⟩⟩
  let K := compactCovering G
  let S : ℕ → Set G := fun n => (K n ∩ A) * {w} * (K n ∩ B)
  have hK : ∀ n, IsCompact (K n) := isCompact_compactCovering G
  have hS : ∀ n, IsCompact (S n) := fun n =>
    (((hK n).inter_right hA).mul isCompact_singleton).mul ((hK n).inter_right hB)
  obtain ⟨n, z0, hz0⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun n => (Subtype.val ⁻¹' S n : Set Z))
    (fun n => (hS n).isClosed.preimage continuous_subtype_val) (by
      refine eq_univ_of_forall fun z => ?_
      obtain ⟨a, ha, b, hb, e⟩ := (hZ z.1).1 z.2
      obtain ⟨i, hi⟩ := exists_mem_compactCovering a
      obtain ⟨j, hj⟩ := exists_mem_compactCovering b
      refine mem_iUnion.2 ⟨max i j, ?_⟩
      show z.1 ∈ S _
      rw [e]
      exact mul_mem_mul (mul_mem_mul ⟨compactCovering_subset G (le_max_left _ _) hi, ha⟩ rfl)
        ⟨compactCovering_subset G (le_max_right _ _) hj, hb⟩)
  rw [mem_interior_iff_mem_nhds, nhds_subtype_eq_comap, mem_comap] at hz0
  obtain ⟨U, hU, hUS⟩ := hz0
  obtain ⟨a0, ha0, b0, hb0, e0⟩ := (hZ z0.1).1 z0.2
  refine hC.induction_on (p := fun s => ∃ D, IsCompact D ∧ D ⊆ B ∧
      ∀ g ∈ s, ∃ a ∈ A, ∃ d ∈ D, g = a * w * d) ⟨∅, isCompact_empty, empty_subset _, by simp⟩
    ?_ ?_ ?_
  · rintro s t hst ⟨D, h1, h2, h3⟩
    exact ⟨D, h1, h2, fun g hg => h3 g (hst hg)⟩
  · rintro s t ⟨D, h1, h2, h3⟩ ⟨D', h1', h2', h3'⟩
    refine ⟨D ∪ D', h1.union h1', union_subset h2 h2', ?_⟩
    rintro g (hg | hg)
    · obtain ⟨a, ha, d, hd, e⟩ := h3 g hg; exact ⟨a, ha, d, Or.inl hd, e⟩
    · obtain ⟨a, ha, d, hd, e⟩ := h3' g hg; exact ⟨a, ha, d, Or.inr hd, e⟩
  · intro z hz
    obtain ⟨a1, ha1, b1, hb1, e1⟩ := (hZ z).1 (hCZ hz)
    let φ : G → G := fun g => a0 * a1⁻¹ * g * (b1⁻¹ * b0)
    have hφ : Continuous φ := by fun_prop
    have hφz : φ z = z0.1 := by simp only [φ]; rw [e0, e1]; group
    refine ⟨φ ⁻¹' U ∩ C, inter_mem (mem_nhdsWithin_of_mem_nhds
      (hφ.continuousAt.preimage_mem_nhds (hφz ▸ hU))) self_mem_nhdsWithin,
      (K n ∩ B) * {b0⁻¹ * b1}, ((hK n).inter_right hB).mul isCompact_singleton, ?_, ?_⟩
    · rintro _ ⟨x, hx, y, rfl, rfl⟩
      exact B.mul_mem hx.2 (B.mul_mem (B.inv_mem hb0) hb1)
    · rintro g ⟨hg, hgC⟩
      obtain ⟨a, ha, b, hb, e⟩ := (hZ g).1 (hCZ hgC)
      have : φ g ∈ Z := (hZ _).2 ⟨a0 * a1⁻¹ * a, A.mul_mem (A.mul_mem ha0 (A.inv_mem ha1)) ha,
        b * (b1⁻¹ * b0), B.mul_mem hb (B.mul_mem (B.inv_mem hb1) hb0), by simp only [φ]; rw [e]; group⟩
      obtain ⟨_, ⟨a', ha', w', hw', rfl⟩, d, hd, e'⟩ := hUS (show (⟨φ g, this⟩ : Z) ∈ _ from hg)
      rw [show w' = w from hw'] at e'
      refine ⟨a1 * a0⁻¹ * a', A.mul_mem (A.mul_mem ha1 (A.inv_mem ha0)) ha'.2, d * (b0⁻¹ * b1),
        mul_mem_mul hd rfl, ?_⟩
      have e2 : a' * w * d = a0 * a1⁻¹ * g * (b1⁻¹ * b0) := e'
      calc g = a1 * a0⁻¹ * (a0 * a1⁻¹ * g * (b1⁻¹ * b0)) * (b0⁻¹ * b1) := by group
        _ = _ := by rw [← e2]; group

theorem supp_V (P Q V : Subgroup G) (hP : IsClosed (P : Set G)) (hQ : IsClosed (Q : Set G))
    (hV : IsClosed (V : Set G)) (hVQ : V ≤ Q)
    (hHV : IsClosed (((Q ⊓ P : Subgroup G) : Set G) * (V : Set G)))
    (D D' : Set G) (hD : IsCompact D) (hD' : IsCompact D') (hDQ : D ⊆ Q) (hDQ' : D' ⊆ Q) :
    ∃ C, IsCompact C ∧ C ⊆ V ∧ ∀ x ∈ V, ∀ q ∈ D', ∀ p ∈ P, ∀ d ∈ D, x * q = p * d →
      ∃ r ∈ V ⊓ P, ∃ c ∈ C, x = r * c := by
  obtain ⟨C, h1, h2, h3⟩ := baire (Q ⊓ P) V (hQ.inter hP) hV 1 _ (fun g => by
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, by simp⟩
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, by simp⟩) hHV.isLocallyClosed
    ((D * D'⁻¹) ∩ _) ((hD.mul hD'.inv).inter_right hHV) inter_subset_right
  refine ⟨C, h1, h2, fun x hx q hq p hp d hd e => ?_⟩
  have e1 : d * q⁻¹ = p⁻¹ * x := by
    calc d * q⁻¹ = p⁻¹ * (p * d) * q⁻¹ := by group
      _ = _ := by rw [← e]; group
  have hpQ : p ∈ Q := by
    have : p = x * q * d⁻¹ := by rw [e]; group
    rw [this]; exact Q.mul_mem (Q.mul_mem (hVQ hx) (hDQ' hq)) (Q.inv_mem (hDQ hd))
  obtain ⟨a, ha, c, hc, e2⟩ := h3 (d * q⁻¹) ⟨mul_mem_mul hd (by simpa using hq), by
    rw [e1]; exact mul_mem_mul (show p⁻¹ ∈ Q ⊓ P from ⟨Q.inv_mem hpQ, P.inv_mem hp⟩) hx⟩
  have e3 : x = p * a * c := by
    calc x = p * (p⁻¹ * x) := by group
      _ = _ := by rw [← e1, e2]; group
  refine ⟨p * a, ⟨?_, P.mul_mem hp ha.2⟩, c, hc, e3⟩
  have : p * a = x * c⁻¹ := by rw [e3]; group
  show p * a ∈ V
  rw [this]; exact V.mul_mem hx (V.inv_mem (h2 hc))
end SymplecticTransfer.GeometricLemmaDoubleCoset
