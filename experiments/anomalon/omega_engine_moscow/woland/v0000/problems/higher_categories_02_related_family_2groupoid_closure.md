FAMILY: higher_categories
# Stage 4 Problem 2 (DER-14401 / OWE-31, OWE-32): Heterogeneous family path 2-groupoids, related-walk closure via WPath2, and frustrated xorObs arrow-relation witness

Freeze this text as `claim_v1` for Stage 4 Problem 2 (`DER-14401`, retiring `family_arrow_relations_terms` on `OWE-31` and `heterogeneous_family_closure_terms` on `OWE-32` as `DISCHARGED_BY DER-14401`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and comparison classes

In `DER-360` (`FamilyRelations`), a heterogeneous family `D : HFamily` has free walk closure `freeClosure D` (`Hom := Walk D`, `iso := walkIso`) and congruence quotient `relatedClosure D E sound` (`Hom := RelatedWalk E`) for walk equations `E : Equations D` satisfying `RespectsEquations E` (`forall u v, E u v -> walkIso u = walkIso v`). Stage 4 connects `OWE-31` and `OWE-32` directly to the Stage 3 witnessed 2-path calculus (`WPath`, `WPath2`):

1. **Path 2-groupoid over `D : HFamily` and `E : Equations D`:** View `Walk D a b` as 1-cells and `Congruence E u v` (and witnessed `WPath2 (walkIso u) (walkIso v)`) as 2-cells, defining left/right walk whiskering `congruence_whiskerL`, `congruence_whiskerR` and horizontal composition `congruence_hcomp := Congruence.append`, together with induced groupoid operations on `RelatedWalk E`.
2. **Bundled presentation interpretation:** Map each object `a : D.Obj` to `objPres D a := ⟨D.car a, D.res a, D.obs a⟩ : Pres` so `walkIso w : WPath (objPres D a) (objPres D b)`.

## Claim HC2

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Syntactic 2-cell coherence and `WPath2` soundness (`OWE-31`, `OWE-32`):** Establish whiskering and horizontal-vertical interchange laws for `Congruence E` and `RelatedWalk E`, construct `walkIso_append2 : WPath2 (walkIso (u.append v)) (compPath (walkIso u) (walkIso v))` and `walkIso_reverse2 : WPath2 (walkIso w.reverse) (invPath (walkIso w))`, and show:
   `RespectsEquations E <-> forall a b (u v : Walk D a b), E u v -> Nonempty (WPath2 (walkIso u) (walkIso v))`
   and that under `RespectsEquations E`, every `Congruence E u v` yields an explicit `WPath2 (walkIso u) (walkIso v)`.
2. **Naturality and closed-walk loop-action invariance across `freeClosure` and `relatedClosure` (`OWE-31`, `OWE-32`):** Show that both `freeClosure D` and `relatedClosure D E sound` preserve `HIsNatural` on every section `s : HSec D` and preserve the full set of realizable closed-walk `NonZeroPair` actions at every object `a : D.Obj` (`exists w : Walk D a a, forall p, w.transport p = f p <-> exists q : (relatedClosure D E sound).Hom a a, forall p, ((relatedClosure D E sound).iso a a q).mapPair p = f p`).
3. **Frustrated `xorObs` parallel-arrow relation witness:** Construct the explicit one-object two-arrow heterogeneous family `xorParallelFamily` on `xorObs` whose two arrows `false` and `true` carry `PresIso.refl xorObs` and `negIso`, with equation `xorCollapseEq` relating the two single-step walks. Show `not (RespectsEquations xorCollapseEq)` (and empty `WPath2` between the two `walkIso` interpretations), so no `PresIso`-valued quotient interpretation factors `walkIso` through `RelatedWalk xorCollapseEq`, whereas the sound double-flip loop equation `negIso ∘ negIso ~ refl` satisfies `RespectsEquations` and descends cleanly to `relatedClosure`.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), enumerate bounded two-object and one-object heterogeneous families with parallel `xorObs` and `boolToFin2` arrows, compute `Walk` closures up to length `4`, partition candidate walk-equation sets into `WPath2`-sound (`RespectsEquations`) vs frustrated (`not RespectsEquations`), and verify natural-section and closed-walk pair-action parity across `D`, `freeClosure D`, and `relatedClosure D E`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit retirement confirmation for `OWE-31` and `OWE-32`; a `statement500` summary; and one required JSON record block.
