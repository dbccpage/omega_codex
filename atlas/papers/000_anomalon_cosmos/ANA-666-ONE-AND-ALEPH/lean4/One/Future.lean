import One.AlephIR

/-! Joint protected observations for ONE's partial-action interface.
The finite rational-cost decision procedure remains in PFP016FutureFaithfulness. -/
namespace AlephIR.SymbolGame

variable {X Act P Q : Type}

theorem joint_future (step : X → Act → Option X) (p : X → P) (q : X → Q)
    (x y : Option X) :
    (partialAutomaton step (fun z => (p z, q z))).Equiv x y ↔
      (partialAutomaton step p).Equiv x y ∧ (partialAutomaton step q).Equiv x y := by
  unfold IR3Automaton.Equiv Aleph.Dynamics.Future partialAutomaton
  constructor
  · intro h
    constructor <;> intro w
    · have e := h w
      cases hx : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) x w <;>
        cases hy : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) y w <;>
        simp_all
    · have e := h w
      cases hx : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) x w <;>
        cases hy : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) y w <;>
        simp_all
  · rintro ⟨hp,hq⟩ w
    have a := hp w
    have b := hq w
    cases hx : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) x w <;>
      cases hy : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) y w <;>
      simp_all

#print axioms joint_future
end AlephIR.SymbolGame
