# R3 — Equivalence and normalization

Central question: how should equivalence be represented without collapsing objects that a protected question still distinguishes?

Discuss equality saturation, e-graphs, typed rewriting, congruence closure, and proof-producing transformations only as they meet dependent types, binders, universes, definitional versus propositional equality, and proof irrelevance. Give an example where merging an equivalence class is mathematically invalid.

The catalogue in the packet is `omega_engine_normal_forms/`, not a second Aleph IR. Use Primitive Difference Normal Form, Integer Ray Normal Form, and Boundary-Quotient Normal Form. Their theory status, contract status, and verification status differ. A detected pattern does not satisfy a contract.

Say how a proposal would use, or would fail to use, protected skeleton, erased structure, reconstruction, and obstruction class. Do not create a competing catalogue.

Required experiment, on paper: for those three contracts, say whether the existing elaborated records could even present a candidate, and name the proof obligation that is still missing. `WeightProfile.lean` is not an IRNF instance, according to the packet.
