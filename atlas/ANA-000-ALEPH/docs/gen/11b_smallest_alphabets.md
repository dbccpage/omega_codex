# The Smallest Alphabet That Can Still Say It

> After this page you can picture a "minimal symbol system" as a game: pick the fewest marks and rules that can still say a given thing, and notice when adding a mark does or does not buy you anything. You will also know what the imported MSS-N folder is, how it is laid out, and how far it has been recovered.

## The toy

Take a pencil and a piece of paper. You are going to invent a tiny writing system, and you will be allowed to use as few different marks as you can manage. You will also use a few coins or buttons for counting things. The paper has no ready-made letters or numbers on it. Every mark is yours to choose, and every meaning is yours to declare.

## Play with it

1. Invent the smallest alphabet that can say "how many sheep". Try one mark only, a stroke: | . Write three sheep as ||| and twelve as ||||||||||||. (One mark is enough to count. This is the tally.)
2. Now say "three sheep and five goats" with the same single mark. Try ||| and ||||| side by side. (It fails: with one mark you cannot tell where one number ends and the next begins. ||||||||| could be nine sheep, or three and six.)
3. Fix it by adding a second mark, a gap or a dot: ||| . ||||| . Now you have two marks. Notice that the order now matters: ||| . ||||| and ||||| . ||| are different messages. (With one mark, the order of strokes never mattered.)
4. Compare writing one thousand. A tally needs a thousand strokes. Digits 0 to 9 need four marks, but you now need ten marks and a rule that the place of a digit matters. (More marks and rules buy shorter messages.)
5. Try to save marks the other way. Suppose you only have the marks 0 and 00, and you decide a means 0 and b means 00. Write "aa" and write "b". (Both come out as 00. The code has lost information, so you cannot read the message back.)
6. Find another collision for that code. (The messages "ab" and "ba" both come out as 000.)
7. Try a code that keeps everything: write the k-th word as k ones followed by a zero (10, 110, 1110, and so on). Try reading a long string back into words. (It works, because every word ends at its own zero.)

## What you just noticed

- One mark, used many times, is already enough to count. This is the **tally**. Two marks make order matter: "ab" differs from "ba".
- More marks do not automatically give more meaning. A mark only means something once you declare a rule for reading it. Writing a digit does not make a number until you say how digits combine.
- A **code** that sends two different messages to the same marks cannot be read back. A code is **invertible** only when no two messages collide.
- A rule that tells you to refuse a message the old system could not say is a **refusal rule**. In step 7's code, reading a string that does not fit gives you "this is not one of my words", not a wrong answer.
- A **minimal** system is only minimal for a task. Here the task was "say how many" and then "say two numbers together". The answer changed when the task changed.
- Ten marks and two marks give writing systems that really are different in structure, even though you can translate between them by hand. A **fixed-width** binary code fits one into the other but does not cover all of it.

Where the toy stops matching: your marks are drawn on paper and have shapes. In the folder, marks are just labels. And the folder's alphabet has 38 marks (26 letters, 10 digits and two angle marks), which is not "minimal" in your sense. It is a chosen working alphabet.

## What the project actually establishes

| Statement | Status | Where it lives |
| --- | --- | --- |
| MSS-N is an externally designed atlas of 101 capability specifications. A row number does not identify a stage in the Genesis derivation ("MSS-2 is not S(2)"). | ARGUED (the folder's own text; not re-run here) | `README.md` (historical path, retired/not in current tree), `levels/README.md` (historical path, retired/not in current tree) |
| No sequence of licensed lifts from MSS-0 up to MSS-100 has been shown. Licensed depth is 0, and the atlas counts coverage (rows specified), not depth. | ARGUED (the folder's curriculum) | `curriculum.md` (historical path, retired/not in current tree) |
| Free monoids on 2 and on 10 generators are not isomorphic, by an indecomposable-elements argument. | ARGUED (proof by hand in the folder; its codec tests are finite checks, not an all-input proof) | alphabet note (`../../../003_mssn/levels/level_insert_38_symbol_ladder_and_transfinite_forms.md`, historical path, not in current tree) |
| The code x_k to 1^k 0 is prefix-free, so it decodes, which shows a fixed alphabet can carry unlimited distinctions in longer words with a declared decoder. | ARGUED (the alphabet note, as summarised in the review) | alphabet note (`../../../003_mssn/levels/level_insert_38_symbol_ladder_and_transfinite_forms.md`, historical path, not in current tree), [review](../../../../dag/derivations/integration/source_reviews/2026-11-06-sn-mss-recovery-target.md) |
| The folder's 22 grammar start rules and 39 conformance cases were replayed by its own checker. | ARGUED (the folder's own words; the checker was not re-run here) | `README.md` (historical path, retired/not in current tree), `grammar/README.md` (historical path, retired/not in current tree) |
| The original obstruction-driven tower, as the author recalls it: fix a vocabulary and grammar, meet an obstruction the resources cannot resolve, extend the symbols or grammar by the least amount needed. | OWED (a recovery target, stated as recollection, not newly proved) | [recovery target review](../../../../dag/derivations/integration/source_reviews/2026-11-06-sn-mss-recovery-target.md) |
| The May 2026 tower document's table (counts 2,3,4,5,7,9,10,12,13,15,16 for n = 0 to 10) agrees with its own printed increments. Its proposed closed formula does not: at n = 5 it gives 10 where the table gives 9. | ARGUED (counter-check recorded in a review; data in a JSON file) | [tower findings](../../../../dag/derivations/integration/source_reviews/2026-11-06-original-mss-tower-findings.md), [arithmetic_checks.json](../../../../dag/derivations/integration/recovered_sources/2026-11-06-original-mss-tower/arithmetic_checks.json) |
| The rewriting rules and the exhaustive minimum search that would force each row of that table. | OWED (the findings note says the table "does not provide" them and names recovering them as the next search task) | [tower findings](../../../../dag/derivations/integration/source_reviews/2026-11-06-original-mss-tower-findings.md) |
| The negative or imaginary growth sweep, the 1024-step consensus cutoff and results for levels 12 to 14. | NOT YET IN THE REPOSITORY (not found in the three recovered documents; a targeted search of the non-domain source did not locate the sweep, the cutoff or a Dirichlet survivor experiment, and that search was not exhaustive) | [recovery target review](../../../../dag/derivations/integration/source_reviews/2026-11-06-sn-mss-recovery-target.md) |

## What this does not say

- The folder is a reference import. Its old status labels (for example per-row "evidence flags") are source text, were not re-run here, and are catalog metadata, as its own README says. Nothing was built or executed for the import (`education/README.md` (historical path, retired/not in current tree)).
- A level's "evaluator" and "error" names are proposed interface labels, not running software, unless a concrete code path is linked.
- A level number is not a derivation step. The atlas does not show that level 0 produced level 100, and the folder says so.
- "Minimal" here must always be read with its task, the comparison class and the cost measure. The review says a recovered minimum claim must keep grammar, operations, interpretation and cost explicit.
- The domain packages (physics, mathematics, computation and so on) are teaching examples. The folder says its physics cleanup removed claims, and that retained finite examples do not establish a physical theory.
- Recovered documents are preserved evidence, not new results. The reviews say no new reconstruction was labelled as recovered experimental evidence.

## Try this next

- Make a code where a means 1, b means 10 and c means 11. Write "ac" and "ca". What do you get, and can you read it back? (Try it. The hint: one word may be the start of another.)
- Invent the smallest alphabet that can say a drawing of a triangle: three corners and three sides. Decide whether you need marks for directions, and what a loop of three sides should mean. The hint: the MSS folder treats "a>b>c>a" as a three-step loop and says a drawn loop and a filled-in triangle are different things.

## Words used here

- **Alphabet**: the set of marks you allow yourself.
- **Grammar**: the rules for which strings of marks count as well formed.
- **Code**: a rule that turns messages in one alphabet into marks in another.
- **Invertible**: a code with no two messages coming out the same.
- **Refusal rule**: a rule that answers "not one of mine" when a message does not fit.
- **MSS-N level**: one numbered row of the folder's atlas, a proposed capability with a stated check, not a proved stage.
- **Lift**: a proposed move from one system to a richer one that keeps stated questions answerable. The folder separates declared, candidate and licensed lifts.
- **Coverage and depth**: coverage counts rows specified; depth counts licensed lifts in an unbroken chain.

## Guided tour of the MSS-N folder

The folder holds 346 imported files, according to `education/README.md` (historical path, retired/not in current tree). The levels folder has files for rows 00 to 100 plus an alphabet note. Reading order: the README, the curriculum, the reading guide, then the alphabet note, then any levels that catch your eye.

How it is organised, from the folder README: a reading guide with worked questions; the levels catalogue; an alphabet and encoding note; a grammar folder (one grammar file, 22 named public starts); a code folder (grammar checker, codecs, tests); domain packages (six: physics, mathematics, computation, cosmology and astrophysics, ANSI SQL, LLMs); a publication review; and a dated physics cleanup.

| Part | What it is | Link |
| --- | --- | --- |
| README | What MSS-N is and is not, and the three kinds of index (Genesis source, S(n) presentation, MSS atlas). | `README.md` (historical path, retired/not in current tree) |
| Curriculum | Eight short lessons: atlas versus derivation, the 38-mark alphabet, one string read many ways, syntax versus decoding, free monoids, retraction, cycles and holes, packet languages. | `curriculum.md` (historical path, retired/not in current tree) |
| Reading guide | Worked questions about grammar, evaluation, preservation and permission. | `reading_guide.md` (historical path, retired/not in current tree) |
| Alphabet note | The 38-mark alphabet, how adding a mark extends old words, the free-monoid result and the decodable code. Closest to the toy above. | alphabet note (`../../../003_mssn/levels/level_insert_38_symbol_ladder_and_transfinite_forms.md`, historical path, not in current tree) |
| Levels 00 to 06 | The ground and the first extensions: the empty ground, a binary cut, directed pairings, simplices, context checks, deficit obstructions, and routing between towers. | level_00 (`../../../003_mssn/levels/level_00_ground.md`, historical path, not in current tree), level_06 (`../../../003_mssn/levels/level_06_tower_extension_retraction.md`, historical path, not in current tree) |
| Levels 07 to 21 | Finite structures with the same titles as the S(n) examples E07 to E21 (orbits, cochains, reversal, confluence, authority, hodge, reflection and more). | `levels/README.md` (historical path, retired/not in current tree) |
| Levels 22 to 46 | Structure and logic: dependent contexts, sheaves, topos, operads, homotopy, spectral pages, Markov kernels, causal and game ideas, linear resources, session protocols, proof kernel, self-description. | level_22 (`../../../003_mssn/levels/level_22_fibred_dependent_contexts.md`, historical path, not in current tree), level_46 (`../../../003_mssn/levels/level_46_self_host_and_termination.md`, historical path, not in current tree) |
| Levels 47 to 65 | Finite quantum-style and discrete-geometry specifications: exact complex scalars, finite state spaces, observables, tensor products, error correction, gauge, discrete gravity. Read with the physics cleanup note. | level_47 (`../../../003_mssn/levels/level_47_exact_complex_scalars.md`, historical path, not in current tree), level_65 (`../../../003_mssn/levels/level_65_quantum_gravity_interface.md`, historical path, not in current tree) |
| Levels 66 to 73 | Numbers and limits: signed sums, interval arithmetic, algebraic reals, finite spectra, limit fences, mesh approximation. | level_66 (`../../../003_mssn/levels/level_66_signed_sum_models.md`, historical path, not in current tree), level_73 (`../../../003_mssn/levels/level_73_continuum_approximation.md`, historical path, not in current tree) |
| Levels 74 to 83 | Data: queries, views, receipts, event logs, replicated data, authorisation, privacy, provenance, lineage. | level_74 (`../../../003_mssn/levels/level_74_relational_query_mapping.md`, historical path, not in current tree), level_83 (`../../../003_mssn/levels/level_83_data_lineage.md`, historical path, not in current tree) |
| Levels 84 to 93 | Agents and translation: tool calls, task routing, traces, audit, sandboxes, error accounting, language fidelity, typed translation, proof extraction, compilers. | level_84 (`../../../003_mssn/levels/level_84_llm_tool_calls.md`, historical path, not in current tree), level_93 (`../../../003_mssn/levels/level_93_compiler_preservation.md`, historical path, not in current tree) |
| Levels 94 to 100 | Testing and release: protocol composition, performance receipts, benchmarks, mutation suites, differential checks, property tests, release. | level_94 (`../../../003_mssn/levels/level_94_protocol_composition.md`, historical path, not in current tree), level_100 (`../../../003_mssn/levels/level_100_open_horizon_and_release.md`, historical path, not in current tree) |
| Grammar | The grammar file and its conformance cases. | `grammar/README.md` (historical path, retired/not in current tree) |
| Code | Grammar checker, codecs and test commands. Commands use the old upstream layout; see the import limits. | `code/README.md` (historical path, retired/not in current tree) |
| Domains | Index of six example packages. | `domains/README.md` (historical path, retired/not in current tree) |
| Publication review | Corrections, scope of the review, remaining obligations. | `publication_review.md` (historical path, retired/not in current tree) |
| Physics cleanup | A dated review that removed physics claims. | [physics_claim_cleanup.md](../physics_claim_cleanup.md) |

This page was written from the index, the curriculum, one level and part of the alphabet note. The one-line descriptions of the other levels come from the catalogue titles, so what is inside them was not checked.

## Where this lives

- `education/README.md` (historical path, retired/not in current tree) (import limits and counts)
- MSS-N README (`../../../003_mssn/README.md`, historical path, not in current tree)
- MSS-N curriculum (`../../../003_mssn/curriculum.md`, historical path, not in current tree)
- MSS-N levels catalogue (`../../../003_mssn/levels/README.md`, historical path, not in current tree)
- Alphabet note (`../../../003_mssn/levels/level_insert_38_symbol_ladder_and_transfinite_forms.md`, historical path, not in current tree)
- Domains index (`../../../003_mssn/domains/README.md`, historical path, not in current tree)
- [Review: S(n) and MSS-N recovery target](../../../../dag/derivations/integration/source_reviews/2026-11-06-sn-mss-recovery-target.md)
- [Review: three recovered MSS tower sources](../../../../dag/derivations/integration/source_reviews/2026-11-06-original-mss-tower-findings.md)
- [Recovered tower sources and arithmetic checks](../../../../dag/derivations/integration/recovered_sources/2026-11-06-original-mss-tower/manifest.json)
