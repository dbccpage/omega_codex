# Catalogue header prose assumed as row invariant fails host JSON check

Before claiming fixture invariants from JSON headers: scan every row against SHA-256, check member totals against ledger snapshots rather than assuming equality, and test negative asymmetry rows.

Seats: begemot, koroviev, master. Admitted by host replay of recorded runs; guidance only, not a gate.
