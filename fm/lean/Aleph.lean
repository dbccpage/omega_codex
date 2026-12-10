import Aleph.«000_000_Mark»
import Aleph.«000_010_Relation»
import Aleph.«000_020_Reports»
import Aleph.«000_030_Obstruction»
import Aleph.«000_040_Refinement»
import Aleph.ANA000.«000.PreGen»
import Aleph.ANA000.«001.Mark»
import Aleph.Issue1.Carrier
import Aleph.ANA001.«000.TwoRules»
import Aleph.ANA004.Collision
import Aleph.ANA004.Decoder
import Aleph.ANA001.«001.LadderApartness»
import Aleph.ANA001.«002.LadderTally»
import Aleph.ANA001.«003.LadderSigned»
import Aleph.ANA001.«004.LadderRatio»
import Aleph.ANA001.«005.Apartness»
import Aleph.ANA001.«006.EmptyReport»
import Aleph.ANA001.«007.FourTerms»
import Aleph.ANA001.«008.EarlyReport»
import Aleph.ANA001.«009.EarlyRetain»
import Aleph.ANA001.«010.EarlyDistinct»
import Aleph.ANA001.«011.EarlyRenew»
import Aleph.ANA001.«012.EarlyReportOnly»
import Aleph.ANA001.«013.Counting»
import Aleph.ANA001.«014.CarrierCut»
import Aleph.ANA002.Features
import Aleph.ANA002.Learner.Terms
import Aleph.ANA002.Learner.Listing
import Aleph.ANA002.Learner.Acting
import Aleph.ANA002.Learner.ReceiptWorld
import Aleph.ANA002.Memory.Recall
import Aleph.ANA002.Memory.ClassLedger
import Aleph.ANA002.DemandCover
import Aleph.ANA002.Pool.LengthBound
import Aleph.ANA002.Memory.SectionReceipts
import Aleph.ANA006.Liar
import Aleph.ANA006.Mind
import Aleph.ANA006.Nash
import Aleph.ANA006.Crowd
import Aleph.ANA006.DemandVacuum
import Aleph.ANA005.Gluing
import Aleph.ANA007.Kernel
import Aleph.AxiomReport

/-!
# Aleph — the Lean library of the Anomalon/Omega Cosmos

AuthorityEffect: None.

Root index only. Each module is small and restates one section of the cosmos
DAG (`AnomalonCosmos/TheLibraryOfBabel/cosmos_dag/anomalon_cosmos_dag.json`,
`aleph_sections`), in DAG order, over Lean core with no Mathlib.

Folder names under `ANA*` are the paper ids with the hyphen removed. A Lean path has no `-`.
The active core uses reading addresses `000_000` through `000_040`. Those numbers are not parents, not values of S(n), and not dimensions. Paper citations ANA-000 Pre-Genesis and ANA-001 S(n) stay the historical names.

- `000_000_Mark` through `000_040_Refinement` are the active core: mark presentation, relation, report, obstruction, and joint report.
- `ANA000` is ANA-000 Pre-Genesis. `000.PreGen` remains that paper's floor and pointed-relation module. `001.Mark` is a redirect to the active core and is not a declaration site.
- `ANA001` is ANA-001 S(n). A file stem there is an ordinal, a dot, and a name, and the folder has no subfolder. `000.TwoRules` is the transition pair on this rung, and it is not a counting theorem. `001.LadderApartness` through `004.LadderRatio` are apartness, tally, signed difference, and ratio.
- `ANA002` is ANA-002 MSS-N.
- `ANA003` is ANA-003 Genesis. This library has no module for it.
- `ANA004` is ANA-004 WDP. Collision and Decoder are filed here, off the S(n) rung.
- `ANA005` is ANA-005 LGGR.
- `ANA006` is ANA-006 CogOps.
- `ANA007` is ANA-007 cosmos ladder.

A stem with no prefix states terms that hold on that paper. `Early` marks a term taken on before that carrier supports it. `Demand` marks a requirement the file shows is not supplied. One file is one boundary.

| Module | DAG section |
| --- | --- |
| `Aleph.«000_000_Mark»` | inhabited one-token presentation `Aleph.Mark.Presentation` = `Unit`; empty carrier `Aleph.EmptyCarrier.Presentation` = `Empty` |
| `Aleph.«000_010_Relation»` | `ofComparison`, trivial relation on the mark, `Irrefl`, `Witnessed` |
| `Aleph.«000_020_Reports»` | `Report`, `Demand`, one-valued occasion report |
| `Aleph.«000_030_Obstruction»` | `O`, `Factors`, `Cert`, empty-source counterexample |
| `Aleph.«000_040_Refinement»` | `Joint` pairs the report with the demanded answer |
| `Aleph.ANA000.«000.PreGen»` | `aleph:sec_0A` Pre-Genesis core |
| `Aleph.Issue1.Carrier` | PreGen carrier; inner product, completeness, bounded operators, ℓ², and closed subspaces are not supplied |
| `Aleph.ANA001.«000.TwoRules»` | `aleph:sec_1` transition pair on the S(n) rung, not a counting theorem |
| `Aleph.ANA004.Collision` | `aleph:sec_2` the witnessed irreflexive difference |
| `Aleph.ANA004.Decoder` | `aleph:sec_2` finite decoder criterion |
| `Aleph.ANA001.«001.LadderApartness»` | `aleph:sec_3` apartness, distinctness, identity |
| `Aleph.ANA001.«002.LadderTally»` | `aleph:sec_3` zero, next, count, order, add, multiply |
| `Aleph.ANA001.«003.LadderSigned»` | `aleph:sec_3` signed difference |
| `Aleph.ANA001.«004.LadderRatio»` | `aleph:sec_3` ratio and modulus |
| `Aleph.ANA001.«005.Apartness»` | `aleph:sec_3A` apartness interface |
| `Aleph.ANA001.«006.EmptyReport»` | `aleph:sec_3A` empty expression carries no report |
| `Aleph.ANA001.«007.FourTerms»` | `aleph:sec_3A` four terms on a report system |
| `Aleph.ANA001.«008.EarlyReport»` | `aleph:sec_3A` report term taken on before the empty carrier supports it |
| `Aleph.ANA001.«009.EarlyRetain»` | `aleph:sec_3A` retain term taken on before the counted list supports it |
| `Aleph.ANA001.«010.EarlyDistinct»` | `aleph:sec_3A` distinct term taken on before the rebinding supports it |
| `Aleph.ANA001.«011.EarlyRenew»` | `aleph:sec_3A` renew term taken on before the one-shot carrier supports it |
| `Aleph.ANA001.«012.EarlyReportOnly»` | `aleph:sec_3A` initial report taken on before the one-point carrier supports it |
| `Aleph.ANA001.«013.Counting»` | `aleph:sec_3A` generated counting and addition |
| `Aleph.ANA001.«014.CarrierCut»` | `aleph:sec_3A` directed cut and symmetric link |
| `Aleph.ANA002.Features` | `aleph:sec_4` reports as lists of added features |
| `Aleph.ANA002.Learner.Terms` | `aleph:sec_5` terms and the learner |
| `Aleph.ANA002.Learner.Listing` | `aleph:sec_6` finite listing and mistake budget |
| `Aleph.ANA002.Learner.Acting` | `aleph:sec_7` witness extraction; the sheet is returned unchanged |
| `Aleph.ANA002.Learner.ReceiptWorld` | `aleph:sec_8` receipts on a four-occasion world |
| `Aleph.ANA002.Memory.Recall` | `aleph:sec_9` replies from memory |
| `Aleph.ANA002.Memory.ClassLedger` | `aleph:sec_10` ledger bound by need classes |
| `Aleph.ANA002.DemandCover` | `aleph:sec_11` cover row demanded and not supplied |
| `Aleph.ANA002.Pool.LengthBound` | `aleph:sec_11A` pool-length bound |
| `Aleph.ANA002.Memory.SectionReceipts` | `aleph:sec_12` receipts for sections 9 to 11 |
| `Aleph.ANA006.Liar` | `aleph:sec_13` memory conflict and stratified liar |
| `Aleph.ANA006.Mind` | `aleph:sec_14` belief shift on a carrier |
| `Aleph.ANA006.Nash` | `aleph:sec_15` two-actor Nash profiles |
| `Aleph.ANA006.Crowd` | `aleph:sec_16` joint report of a crowd |
| `Aleph.ANA006.DemandVacuum` | `aleph:sec_17` superluminal proper time demanded and refused |
| `Aleph.ANA005.Gluing` | `aleph:sec_18` edge difference `d0` and loop sum `period` |
| `Aleph.ANA007.Kernel` | `aleph:sec_19` checker of supplied record fields |
| `Aleph.AxiomReport` | `aleph:sec_20` axiom report |
-/

