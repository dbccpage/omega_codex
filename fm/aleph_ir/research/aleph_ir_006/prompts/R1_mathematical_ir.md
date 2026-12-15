# R1 — Mathematical intermediate representations

Central question: what should an intermediate representation for mathematical discovery represent, below or beside Lean?

Distinguish expressions, types, proof terms, laws, operations, carriers, invariants, transformations, equivalence relations, witnesses, obstructions, and theories.

Consider dependent-type IRs, algebraic signatures, typed expression DAGs, and a representation that keeps operations and laws separate from the proof-assistant presentation. Say what cannot be recovered from an elaborated Lean expression alone.

Compare every proposal with the Aleph objects in the packet: `DeclRecord`, `canon_module`, `pack_records`, and the six research views. Those views are not an authorized redesign.

Required experiment, on paper, using the packet's examples: take a bounded group of the named Aleph declarations (`Factors`, `Descends`, `Adequate`, `SameProfile`). Describe two materially different representations. For each, say what is kept, what is erased, whether types survive, what reconstruction would require, which operations are supported, and the representation cost. Do not assume one IR is best for every task.

Do not invent measurements. The only measured corpus figures are the preserved PR 1390 baseline in the packet, and they include 0 verified mathematical equivalences.
