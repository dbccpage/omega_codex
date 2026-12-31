import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.CuspElementsDoubleCosets

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (procyclic_le_of_isClosed₄ self_mem_procyclic)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n}

theorem covering_flags_over_edges_and_legs (hR : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1)
    (N : Subgroup F) [Finite (F ⧸ N)] : ∃ (k' n' : ℕ) (pb : GraphFlag k' n' → GraphFlag k n) (g : GraphFlag k' n' → F),
      (∀ (b : GraphFlag k n) (f : F), ∃! b' : GraphFlag k' n', pb b' = b ∧ ∃ u ∈ N, ∃ z ∈ Cyc (G.y b), f = u * g b' * z) ∧
      (∀ e' : Fin k', ∃ e : Fin k, pb (Sum.inl (e', true)) = Sum.inl (e, true) ∧
        pb (Sum.inl (e', false)) = Sum.inl (e, false) ∧ g (Sum.inl (e', false)) = g (Sum.inl (e', true)) * G.t e) ∧
      ∀ j' : Fin n', ∃ j : Fin n, pb (Sum.inr j') = Sum.inr j := by
  obtain ⟨k', pe, fe, he⟩ := exists_double_coset_representatives (fun e : Fin k => Cyc (G.y (Sum.inl (e, true)))) N
  obtain ⟨n', pl, fl, hl⟩ := exists_double_coset_representatives (fun j : Fin n => Cyc (G.y (Sum.inr j))) N
  have ci : ∀ y : F, Cyc y⁻¹ = Cyc y := fun y =>
    cyc_eq_of_mem_of_mem (by simpa using inv_mem (self_mem_procyclic y⁻¹)) (inv_mem (self_mem_procyclic y))
  refine ⟨k', n', Sum.map (fun a => (pe a.1, a.2)) pl,
    Sum.elim (fun a => bif a.2 then fe a.1 else fe a.1 * G.t (pe a.1)) fl, ?_,
    fun e' => ⟨pe e', rfl, rfl, rfl⟩, fun j' => ⟨pl j', rfl⟩⟩
  rintro (⟨e, _ | _⟩ | j) f
  · obtain ⟨e', ⟨rfl, u, hu, z, hz, h⟩, hq⟩ := he e (f * (G.t e)⁻¹)
    refine ⟨Sum.inl (e', false), ⟨rfl, u, hu, (G.t (pe e'))⁻¹ * z * (G.t (pe e'))⁻¹⁻¹, ?_, ?_⟩, ?_⟩
    · have := conj_mem_cyc_conj₃ (G.t (pe e'))⁻¹ hz
      rwa [← inv_eq_of_mul_eq_one_right (hR (pe e')), show ∀ t y : F, t⁻¹ * (t * y * t⁻¹)⁻¹ * t⁻¹⁻¹ = y⁻¹ from
        fun t y => by group, ci] at this
    · rw [eq_mul_of_mul_inv_eq h]
      simp [mul_assoc]
    · rintro (⟨e2, _ | _⟩ | j2) ⟨h1, u2, hu2, z2, hz2, h2⟩
      · have h3 : pe e2 = pe e' := by simpa using h1
        have := conj_mem_cyc_conj₃ (G.t (pe e')) hz2
        rw [eq_inv_of_mul_eq_one_left (hR (pe e')), ci] at this
        rw [hq e2 ⟨h3, u2, hu2, _, this, by rw [h2]; simp [h3, mul_assoc]⟩]
      · simp at h1
      · simp at h1
  · obtain ⟨e', ⟨rfl, h⟩, hq⟩ := he e f
    refine ⟨Sum.inl (e', true), ⟨rfl, h⟩, ?_⟩
    rintro (⟨e2, _ | _⟩ | j2) ⟨h1, h2⟩
    · simp at h1
    · rw [hq e2 ⟨by simpa using h1, h2⟩]
    · simp at h1
  · obtain ⟨j', ⟨rfl, h⟩, hq⟩ := hl j f
    refine ⟨Sum.inr j', ⟨rfl, h⟩, ?_⟩
    rintro (a | j2) ⟨h1, h2⟩
    · simp at h1
    · rw [hq j2 ⟨by simpa using h1, h2⟩]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
