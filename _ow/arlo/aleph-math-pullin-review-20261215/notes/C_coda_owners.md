# Task C — CODA / primitive-axiomatics and ONE/ALEPH theme owner recovery

Date: 2026-12-15. Local estate only: `local-2026-12-13-aggregate/discovery_cogops/agg1282/fm/lean/{Aleph,Math}`
(stale 2026-12-13 aggregate, NOT current main `d97c6593…`). No GitHub calls (429 hard stop).
The three paper directories `ANA-110-CODA-PRIM-AXIOMATICS/`, `ANA-666-ONE/`, `ANA-668-ALEPH/`
are **UNFETCHED** (directory listings/sizes only, per CONTEXT.md); no claim below attributes
any statement to them. This note is the cross-reference target map an ANA-110 update would
point at, plus gaps and one staged Lean module.

## 1. Theme references found locally

- `ANA-110`, `ANA-666`, `ANA-668`: **zero** hits in local Aleph+Math; in `local-workspace/**/*.md`
  (bounded grep, excluding `discovery_cogops`) only this review's own `CONTEXT.md`.
- `CODA` in Aleph+Math: exactly one hit, and it is the key doctrine statement —
  `Math/Imported/CoordinateWiseAdditivity/PrimitiveDifference.lean:31` (namespace
  `ObstructionCore`, imported 2026-10-22, sha256 recorded in header):
  "Under the CODA two-root doctrine, Root W designates witnessed irreflexive relations
  K = (X, R, Irr R), whereas Root P designates evaluation difference kernels δ and
  quotient defects Q^1 = C^1 / im(d_0). DifferenceKernel is the canonical Root P name."
  Its `PrimitiveDifference α β` structure is field-identical to Aleph's
  `OmegaCodex.ZeroEquivalence.Kernel` (δ, Zero, zero_refl/symm/trans) — see §2.6.
- `codimension` in Aleph: one hit, `1.2.0.0.27.GeneralBoundaryCancellation` ("codimension-two
  list/slot", simplicial boundary combinatorics). No codimension/coda owner in the
  primitive-difference estate.
- **Name-collision fence:** `CODA` elsewhere in `local-workspace` mostly denotes a different
  discipline — CODA-A/CODA-CS continuum-shadow closure (e.g. `user/files/qm_032_…md`),
  CODA-FDA/GTLA authority typing (atlas PO/PFP manuscripts), Woland `CodaEvaluationPort`.
  None of these is evidence about ANA-110's "CODA-PRIM-AXIOMATICS" contents. Do not merge
  the senses in the paper update without the paper text.
- The One/unit theme locally is: `Unit` as one-point carrier (PrimDiff/PrimitiveCore
  countermodels), `loop` one-point pointed relation (PointedInitiality, fixture only),
  `factors_through_point_iff` (non-factorization through the point = PrimitiveCore `D`),
  `unit_no_ends` (PointedRelations). No terminal-object theorem existed — now staged (§4).

## 2. Owner map (statement level)

Axiom footprints: sampled by `#print axioms` probe compiled against agg1282 sources,
Lean v4.33.0, assembled closure (8 dep modules). Files themselves contain no
`#print axioms` except the `Research*` files (not owners here). No `sorry` in any file below.

### 2.1 `0.0.2.3.0.PrimDiff` (ns `PrimDiff`, no imports, 564 lines) — Root W base
Restates `AnomalonCosmos/U1/PrimDiff.lean`. Definitions: `Irrefl`, `Sym`, `Transpose`,
`D2/D2rev/S2` on Bool, `Push`, `CollapseCollision`, `FidelityObstruction`, `Clos`, `Irred`.
Establishes: `irrefl_witness_ne`; degenerate consistency (`selfdiff_consistent`,
`symm_selfdiff_consistent` on Unit; `meta_diff_without_assertion`);
`factors_through_point_iff : (∃ p : Unit → α, p () = a ∧ p () = b) ↔ a = b`;
`no_witness_on_subsingleton`; `D2_initial_pointed` (existence+uniqueness of pointed map
Bool→α, axiom-free); collapse theory (`collision_not_irrefl`, `obstruction_under_irrefl`,
`bare_collapse_admissible`, orientation invisible to collapse);
Bool classifications `bool_irrefl_witness_classification` (r=D2∨S2 given r false true,
Decidable instance) and `bool_irrefl_nonempty_classification` (r=D2∨D2rev∨S2;
footprint [propext, Quot.sound]); rigidity (`oriented_rigid`, `swap_auto_of_S2_not_of_D2`);
multiplicity/repetition invisibility; `Irred`/`Clos` basics (`irred_empty_iff_ne`,
`merger_erases`). This is the weakest-object axiomatics: one relation symbol, irrefl is
the only law ever priced, and it is shown *not* forced by a bare witness.

### 2.2 `0.0.2.3.1.PrimitiveCore` (ns `PrimitiveCore`, imports PrimDiff, 980 lines) — the axiomatics matrix
One signature `Setting` (X, r, a, b, ret, prot, Ops), nine candidate readings
W (bare witness), A (witness+irrefl), Bs (+symm), Bc (+cotrans), Bl (+located),
C (witness+prot, no irrefl), D (non-factorization through Unit; `D_iff_ne : D S ↔ a ≠ b`),
E (`Irred Ops a b`), F (A+ret+prot). **Full 72-cell ordered implication matrix**
(`matrixCells`, `matrixCells_length = 72`, axiom-free): 17 choice-free implications,
51 countermodels (`nimp_*`, 13 finite models on Unit/Bool/Fin 3), 4 implications into Bl
that are classical-only (`imp_a_bl_classical` etc., footprint
[propext, Classical.choice, Quot.sound]) with the price exact:
`em_of_uniform_a_bl : (∀ S, A S → Bl S) → ∀ p, p ∨ ¬p` ([propext]).
`cotrans_auto_on_two` (irrefl⇒cotrans on Bool) + `no_witness_on_subsingleton` give
carrier-minimality of the Fin 3 cotrans countermodels. This module already *is* a
primitive-axiomatics independence result at the level of readings; ANA-110 should cite
the matrix, not re-derive it. It does not state field-independence of `IsApart` (§4 fills).

### 2.3 `0.0.2.1.0.PrimitiveDifference` (ns `OmegaCodex.PrimitiveDifference`, imports BooleanDifference+Collision)
Symmetric (S2) reading: `irrefl_iff_soundness`, `universal_soundness_iff_entails_irrefl`
(any predicate forcing soundness for all r forces irrefl), `local_pair_does_not_force_irrefl`;
counterpart = Bool.not with `counterpart_unique`, `counterpart_equivariant`,
`no_invariant_unary_separator`; xor classifier `difference_correct`;
`identified_witness_violates_irrefl` (Push form); refusal `Register` — explicitly an
added transition specification, `static_relation_does_not_force_refusal` fences it.
Note: name `PrimitiveDifference` here ≠ `ObstructionCore.PrimitiveDifference` (Math, Root P
kernel) ≠ module `0.0.2.1.0`'s own content (Root W symmetric). Three-way name collision;
cite with namespace.

### 2.4 Pointed initiality: `0.0.1.0.0.PointedRelations` + `0.0.2.0.0.PointedInitiality` (ns `Aleph.PointedRelations`)
`PtdRel` (X, r, a, b, w : r a b), `Hom` (point- and edge-preserving), `Initial`.
`d2_initial` ([Quot.sound] via hom_ext/funext), `d2_map_injective` under irrefl,
`s2_no_hom_to_d2`; `initial_carrier_bool` (any initial carrier ≅ Bool, points matched,
no choice), `initial_a_ne_b`, `initial_edge_iff` (r x y ↔ x=a∧y=b),
`initial_toBool_unique`, `pointed_rigid`, `wideObj_initial_iff : Initial (wideObj n) ↔ n=0`
(corrects legacy sentence at n=0), `loop` defined as fixture only.
Also mark-frame/`Ends`/`unit_no_ends`/`inscription_underdetermines_floor`.
**Duplicate owner:** `1.2.0.0.9.PrimitiveCats` (ns `PrimitiveCats`, imports PrimDiff only)
redefines field-identical `PtdRel/Hom/Initial` and owns `initials_iso`,
`d2_initial_irrefl`, `s2_initial_sym`, `d2Swap_initial`, `two_initials_not_identical`,
plus faithful-presentation categories with `no_terminal_pres/no_terminal_pres2`
(observer-terminality failures — different signature, not PtdRel terminality).
No bridge between the two PtdRel signatures was found. Any ANA-666/668 citation of
"initial" must say which signature; dedupe/bridge is an open obligation (§3).

### 2.5 Apartness family
- `0.0.1.2.0.Apartness`: `Aleph.Apartness.IsApart` structure (irrefl/symm/cotrans),
  `bool_ne_isApart`. Canonical interface; also redefined in `1.2.0.0.47.TorsorAndOperations`
  (duplicate, check before citing) and wrapped by `0.0.2.2.1.PrimitiveVocabulary.Apartness`
  with `apartness_iff_isApart`.
- `0.0.2.1.3.PositiveApartness` (ns `Apartness`): `Indist := ¬r`; `indist_equivalence`
  under IsApart (axiom-free; cotrans is exactly transitivity's price);
  insufficiency countermodels `bare_breaks_refl` (Unit), `irrefl_alone_breaks_symm` (D2),
  `symm_without_cotrans_breaks_trans` (triSymRel Fin 3), `two_point_indist_trans`;
  `s2_isApart` (axiom-free); orientation retained vs apartness
  (`orientations_same_apartness`, `apart_preserver_pair : f = id ∨ f = Bool.not`,
  `oriented_preserver_unique : f = id`, `collapse_preserves_neither`).
- `0.0.2.1.2.ApartnessSchemaPrices`: logical prices of schemas over all observers —
  `cotrans_schema_iff_wlem`, `stability_schema_iff_dne`, `located_schema_implies_wlem`;
  `DiffObs` ≅ `ZeroEquivalence.Kernel` (`DiffObs.toKernel/ofKernel` round-trips).
  Header fences: schema non-implications are not independence results.
- `0.0.2.4.0.RelationFoundations`: restatement hub re-exporting PrimDiff/PrimitiveCore/
  DiffInterface pieces (`edge3Sym` bystander, `kernel_separation_cotrans`); cite originals.
- `ResearchApartFirst/ResearchApartnessFibres`: apartness-first signature with swap/one-orbit,
  `cotransitive_pair_can_fail_tightness`; imports non-Aleph `WitnessedDifference.TwonessSupply`
  (Math side) — not core-estate owners.

### 2.6 Zero/kernel (Root P): `0.0.2.1.1.ZeroEquivalence` (ns `OmegaCodex.ZeroEquivalence`)
`Kernel` (δ, Zero, zero_refl/symm/trans) = Math `ObstructionCore.PrimitiveDifference`/
`DifferenceKernel` shape. `zeroRel_equivalence`, quotient `ResidualQuotient`,
`classOf_eq_iff_zeroRel`, `Nonzero` irrefl/symm, descent characterizations
(`unary_descends_iff`, `binary_descends_iff`, `zero_status_descends_iff_refines`,
`deltaFactor_exists_iff_deltaCongruent`, each with uniqueness + witness-obstruction forms),
fixtures incl. `emptyKernel/singletonKernel`, `empty_quotient/singleton_quotient`,
`same_zeroRel_different_descent`, relabel quotient iso, `quotient_obstruction_iff`.
`0.0.2.3.2.DiffInterface` (ns `DiffInterface`, no imports) is a parallel native interface:
`DiffObs/ZeroRel/obsSetoid`, Stage/active-obstruction/closure-step pipeline, tower and
countermodel fixtures — third copy of the observer-kernel shape (cf. ApartnessSchemaPrices
DiffObs, which bridges to Kernel; DiffInterface does not import that bridge).

### 2.7 Vocabulary `0.0.2.2.0/2.1`
`Difference X R := X → X → R`, `ZeroRelation`, `Sameness/NoSameness` (via
`Aleph.Relation.ofComparison`), `Somethingness/Nothingness` with diagonal-law pricing
(`noSameness_ne` needs diagonal; `nothingness_iff_no_somethingness_of_stable` needs
stability+offered point); degenerate controls `empty_range_yields_neither`,
`singleton_nonzero_self` (singleton can have nonzero self-difference absent diagonal law);
`Witness` (view-fibre) characterization. `0.0.2.1.4.RelationLabels` duplicates the
Difference/Sameness vocabulary in ns `Anomalon.Ground` with `diagonal_law_is_needed`.

## 3. Gaps, ranked

Core-checkable now (finite/definitional, no analytic Terms):
1. **Terminal One** — DONE staged (§4): `loop_terminal`, `terminal_iff_subsingleton`.
2. **IsApart field independence** — DONE staged (§4), minimal carriers Unit/Bool/Fin 3.
3. **PtdRel signature dedupe/bridge** (PointedRelations vs PrimitiveCats; also IsApart in
   TorsorAndOperations; DiffObs ×3; Sameness vocabulary ×2). Exact residual: a bridge module
   with `toCats : Aleph.PointedRelations.PtdRel → PrimitiveCats.PtdRel`, inverse, and
   `Initial`/`Hom` transport iff's — or a canonical-owner decision deleting one. Owner
   decision is Jeremy's; bridge is mechanical. Until then every citation is signature-relative.
4. **Bool apartness classification**: `∀ r : Bool → Bool → Prop, IsApart r → r false true → r = PrimDiff.S2`
   (from `bool_irrefl_witness_classification` + symm excluding D2; Decidable instance or
   propext/Quot.sound price as in PrimDiff). Not found stated. Small.
5. **Kernel axiom independence**: countermodels for dropping each of zero_refl/zero_symm/
   zero_trans in `ZeroEquivalence.Kernel` (finite δ tables on Bool/Fin 3, Zero = (· = true)
   style). Not found stated; the descent iff's assume all three. Small-medium.
6. **Bl cells choice-free status**: already exactly priced (`em_of_uniform_a_bl`); no gap —
   do not list as open in ANA-110, list as EM-equivalent.

Analytic-Term-priced (cannot state in core estate without new Terms; do not fake):
7. Codimension/coda in any continuum sense, quotient defect `Q^1 = C^1/im(d_0)` (Root P
   doctrine line), continuum limit of finite shadows: needs declared topology/norm/
   completion/cochain Terms and a finite-shadow admission rule. No owner; the simplicial
   "codimension-two" in GeneralBoundaryCancellation is not this.
8. "The One" as analytic unit (terminal in a category of spaces/algebras, unit of a
   monoidal structure): signature itself is the missing Term; §4's terminal is only
   inside pointed witnessed relations.
9. Minimality/uniqueness of the nine-reading signature itself (is `Setting` minimal?
   are ret/prot/Ops eliminable?): metatheoretic, no finite countermodel settles it;
   PrimitiveCore matrix is pairwise-reading independence only.

Degenerate-case checks performed: empty carrier admits no PtdRel (designated point) and
vacuous apartness with no pair; singleton admits apartness only with empty relation,
hosts bare/self-difference without irrefl, and is exactly the terminal case; Bool is
where irrefl⇒cotrans collapses two IsApart fields (so Fin 3 minimal for cotrans
independence); subsingleton kills every witnessed irrefl pair.

## 4. Staged Lean (proved, receipts)

`staged/fm/lean/Aleph/Discovery/CodaPrimitiveAxiomatics.lean`
(ns `Aleph.Discovery.CodaPrimitiveAxiomatics`; imports PointedInitiality + PositiveApartness only;
core-only, no sorry/admit/axiom/native_decide/Float, no Mathlib).
Contents: `Terminal` def; `loop_terminal`; `terminal_subsingleton` (free-third-point probe
`Bool × Bool`); `terminal_of_subsingleton`; `terminal_iff_subsingleton`;
`no_empty_carrier`; `d2_not_terminal`; `loop_not_initial`;
`symm_cotrans_not_irrefl` (Unit, universal r); `irrefl_cotrans_not_symm` (Bool, PrimDiff.D2);
`irrefl_symm_not_cotrans` (Fin 3, triSymRel); `empty_isApart_no_pair`;
`singleton_isApart_no_pair`. Two-initials iso deliberately NOT reproved (PrimitiveCats owns it).

Compiled in assembled closure vs agg1282 sources (8 dep modules copied to /tmp closure,
`lean -R root -o …olean`, LEAN_PATH=root), **both** toolchains, exit 0:
- v4.33.0 and v4.35.0, identical `#print axioms`:
  `loop_terminal [Quot.sound]`, `terminal_iff_subsingleton [Quot.sound]`,
  `symm_cotrans_not_irrefl []`, `irrefl_cotrans_not_symm []`,
  `irrefl_symm_not_cotrans [propext]`, `d2_not_terminal []`, `loop_not_initial [Quot.sound]`.
  (Quot.sound enters via `hom_ext`/funext in the owner signature, as with `d2_initial`.)
- Fence: assembled-closure compile only; full Aleph aggregate build not run; agg1282 is
  stale vs pinned main, so re-verify imports/names at current main before landing.
  Suggested landing home if accepted: beside `0.0.2.0.0.PointedInitiality` (terminal half)
  and `0.0.2.1.3.PositiveApartness` (independence half), or keep as Discovery module.

## 5. What this does not establish
Nothing about ANA-110/666/668 contents (unfetched); no equivalence between the CODA senses
in §1; no continuum/codimension claim; terminality only inside the pointed-relation
signature; IsApart independence only field-vs-other-two, not minimality of the apartness
axiomatization as a whole; owner map is agg1282-local and may miss post-2026-12-13 modules.
