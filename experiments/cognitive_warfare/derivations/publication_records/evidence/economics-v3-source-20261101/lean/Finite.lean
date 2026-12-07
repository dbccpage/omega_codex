/- Dependency-free metatheory: no empirical or engine-integration claims. -/
theorem policy_iff_fibers {P D Act : Type} [Nonempty Act]
    (Q : P → D) (allowed : P → Act → Prop) :
    (∃ policy : D → Act, ∀ p, allowed p (policy (Q p))) ↔
    (∀ d, (∃ p, Q p = d) → ∃ a, ∀ p, Q p = d → allowed p a) := by
  constructor
  · intro ⟨policy, h⟩ d _
    exact ⟨policy d, fun p hp => hp ▸ h p⟩
  · intro h
    classical
    have all : ∀ d, ∃ a, ∀ p, Q p = d → allowed p a := by
      intro d
      by_cases hd : ∃ p, Q p = d
      · exact h d hd
      · exact ⟨Classical.choice inferInstance, fun p hp => False.elim (hd ⟨p, hp⟩)⟩
    exact ⟨fun d => Classical.choose (all d),
      fun p => Classical.choose_spec (all (Q p)) p rfl⟩

theorem query_iff_fibers {P D Y : Type} [Nonempty Y]
    (Q : P → D) (q : P → Y) :
    (∃ readout : D → Y, ∀ p, readout (Q p) = q p) ↔
    (∀ p p', Q p = Q p' → q p = q p') := by
  constructor
  · intro ⟨readout, h⟩ p p' hp
    rw [← h p, ← h p', hp]
  · intro h
    have fibers : ∀ d, (∃ p, Q p = d) → ∃ y, ∀ p, Q p = d → y = q p := by
      intro d ⟨p, hp⟩
      exact ⟨q p, fun p' hp' => h p p' (hp.trans hp'.symm)⟩
    exact (policy_iff_fibers Q (fun p y => y = q p)).mpr fibers

#print axioms policy_iff_fibers
#print axioms query_iff_fibers
