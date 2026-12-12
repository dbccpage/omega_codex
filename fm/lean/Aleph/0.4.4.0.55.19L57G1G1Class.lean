import Aleph.«0.4.4.0.73.LocalStrategy»

/-!
# Aleph.«0.4.4.0.55.19L57G1G1Class»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/G1Class.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
`fm/lean/AnomalonCosmos/U1/19L57G1/Derivation/G1Class.lean` states the same signatures for the declarations it shares with this file. One declaration here carries both sources. The extra declarations in this file are not claims of that other source.
-/

/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 3b5e2a5dd75f51e91b715cc47598ea23311e59a284ebb22eb748238fa2be1d06 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.GenesisDerivation.Derivation.G1Class
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   Renamed        : 2026-10-27, directory and namespace names only (lean4/RENAMES.json).
   AuthorityEffect: None. -/

/-!
# G1 inside the declared local finite-alphabet class

This module names the class-relative exclusion separately from the class
definition.  The proof uses `finite_local_not_clears`, whose collision is
obtained from `CapacityBound.capacity_bound` at the derived threshold
`k ^ (2 * d + 1) + 2 * d + 2`.

The conclusion is not unrestricted G1 and does not change the inherited
closure-policy obligation.
-/

namespace G1Class

open LocalFiniteAlphabet

/-- The strongest target form supported by the definitions.  The
identity-grade premise from the draft is unnecessary: finite locality
already prevents clearing every inherited obstruction. -/
theorem local_strategy_cycle_impossible {d : Nat} (S : LocalStrategy d)
    (k : Nat) (hfinite : FiniteDeclaration k S) :
    ¬ (Fires S ∧ Clears S ∧ ¬ RecurringImport S) := by
  intro hcycle
  exact (finite_local_not_clears S k hfinite) hcycle.2.1

/-- Named G1 class terminal: the inherited challenge fires, while every
fixed finite-alphabet local response fails to clear all chain lengths. -/
theorem g1_class_exclusion {d : Nat} (S : LocalStrategy d) (k : Nat)
    (hfinite : FiniteDeclaration k S) :
    Fires S ∧ ¬ Clears S ∧
      ¬ (Fires S ∧ Clears S ∧ ¬ RecurringImport S) :=
  g1_local_finite_alphabet_class S k hfinite

/-- G3 does not follow from the post-repair `Clears` predicate: the
one-time valued rule clears every inherited pair while the pre-repair
reflective family still fires.  A theorem relating repair power to the
absence of future challenges needs an additional state-transition
hypothesis not present in this class. -/
theorem clears_does_not_imply_not_fires :
    ∃ S : LocalStrategy 0, Clears S ∧ Fires S :=
  ⟨valued, valued_clears, fires_every_strategy valued⟩

end G1Class
