import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover

theorem exists_compatible_seq_of_compactSpace {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    (Q : ∀ i, Set (X i)) (Q' : ∀ i, Set (X i × X (i + 1))) (hQ : ∀ i, IsClosed (Q i))
    (hQ' : ∀ i, IsClosed (Q' i))
    (hne : ∀ j, ∃ c : ∀ i, X i, (∀ i ≤ j, c i ∈ Q i) ∧ ∀ i < j, (c i, c (i + 1)) ∈ Q' i) :
    ∃ c : ∀ i, X i, ∀ i, c i ∈ Q i ∧ (c i, c (i + 1)) ∈ Q' i := by
  let K : ℕ → Set (∀ i, X i) := fun j => {c | (∀ i ≤ j, c i ∈ Q i) ∧ ∀ i < j, (c i, c (i + 1)) ∈ Q' i}
  have hK : ∀ j, IsClosed (K j) := fun j => by
    have e : K j = (⋂ i, ⋂ _ : i ≤ j, (fun c : ∀ i, X i => c i) ⁻¹' Q i) ∩
        ⋂ i, ⋂ _ : i < j, (fun c : ∀ i, X i => (c i, c (i + 1))) ⁻¹' Q' i := by
      ext c; simp [K]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_iInter fun _ => (hQ i).preimage (continuous_apply i)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        (hQ' i).preimage ((continuous_apply i).prodMk (continuous_apply (i + 1))))
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun j c hc => ⟨fun i hi => hc.1 i (by omega), fun i hi => hc.2 i (by omega)⟩) hne (hK 0).isCompact hK
  rw [Set.mem_iInter] at hc
  exact ⟨c, fun i => ⟨(hc i).1 i le_rfl, (hc (i + 1)).2 i (Nat.lt_succ_self i)⟩⟩

end AbsoluteGrothendieck.SurfaceGroupFreeCover
