import Aleph.«1.1.0.0.199.QuantumFork»

namespace Aleph.Unpointed.QuantumFork

/-- Four places suffice for any supplied single pair, even when
its own equality is undecidable. The extra bit is the cycle position. -/
theorem half_exchange_on_four (p : Unpointed) :
    ∃ (j : p.H → p.H × Bool) (r : p.H × Bool → p.H × Bool),
      (∀ x y, j x = j y → x = y) ∧
      (∀ x, r (r (j x)) = j (p.ends.swap x)) ∧
      ∃ a b c d : p.H × Bool, ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d := by
  let j (x : p.H) := (x, false)
  let r (x : p.H × Bool) := if x.2 then (p.ends.swap x.1, false) else (x.1, true)
  refine ⟨j, r, fun _ _ eq => congrArg Prod.fst eq, fun _ => rfl, ?_⟩
  obtain ⟨a, cover⟩ := p.ends.oneOrbit
  refine ⟨(a, false), (a, true), (p.ends.swap a, false), (p.ends.swap a, true), ?_⟩
  rintro ⟨x, bit⟩
  rcases cover x with eq | eq <;> cases bit
  · exact Or.inl (congrArg (fun v => (v, false)) eq)
  · exact Or.inr (Or.inl (congrArg (fun v => (v, true)) eq))
  · exact Or.inr (Or.inr (Or.inl (congrArg (fun v => (v, false)) eq)))
  · exact Or.inr (Or.inr (Or.inr (congrArg (fun v => (v, true)) eq)))

/-- For every retraction onto the specified diagonal inclusion, an input with
imaginary coherence and the diagonal representative of its image collide. -/
theorem retraction_loses_imaginary_coherence (r : HermitianMass → MassPair)
    (retract : ∀ c, r (embed c) = c) :
    ∃ p q : HermitianMass, r p = r q ∧ p.coherence.im ≠ q.coherence.im :=
  ⟨phasePlus, embed (r phasePlus), (retract _).symm, by change (1 : Int) ≠ 0; decide⟩

end Aleph.Unpointed.QuantumFork

#print axioms Aleph.Unpointed.QuantumFork.half_exchange_on_four
#print axioms Aleph.Unpointed.QuantumFork.retraction_loses_imaginary_coherence
