import Aleph.Mark
import Aleph.PreGenesis
import Aleph.TwoRules
import Aleph.Collision
import Aleph.Decoder
import Aleph.Ladder.Apartness
import Aleph.Ladder.Tally
import Aleph.Ladder.Signed
import Aleph.Ladder.Ratio
import Aleph.SN.Apartness
import Aleph.SN.EmptyReport
import Aleph.SN.FourTerms
import Aleph.SN.DropReportEmpty
import Aleph.SN.DropRetain
import Aleph.SN.DropDistinct
import Aleph.SN.DropRenew
import Aleph.SN.DropReportOnly
import Aleph.SN.Counting
import Aleph.SN.CarrierCut
import Aleph.Features
import Aleph.Learner.Terms
import Aleph.Learner.Listing
import Aleph.Learner.Acting
import Aleph.Learner.ReceiptWorld
import Aleph.Memory.Recall
import Aleph.Memory.ClassLedger
import Aleph.Pool.Residual
import Aleph.Pool.LengthBound
import Aleph.Memory.SectionReceipts
import Aleph.CogOps.Liar
import Aleph.CogOps.Mind
import Aleph.CogOps.Nash
import Aleph.CogOps.Crowd
import Aleph.CogOps.Encounter
import Aleph.LGGR.Gluing
import Aleph.AlephZero.Kernel
import Aleph.AxiomReport

/-!
# Aleph — the Lean library of the Anomalon/Omega Cosmos

AuthorityEffect: None.

Root index only. Each module is small and restates one section of the cosmos
DAG (`AnomalonCosmos/TheLibraryOfBabel/cosmos_dag/anomalon_cosmos_dag.json`,
`aleph_sections`), in DAG order, over Lean core with no Mathlib:

| Module | DAG section |
| --- | --- |
| `Aleph.Mark` | `aleph:sec_0` the bare mark `<>` |
| `Aleph.PreGenesis` | `aleph:sec_0A` Pre-Genesis core |
| `Aleph.TwoRules` | `aleph:sec_1` the two rules |
| `Aleph.Collision` | `aleph:sec_2` the witnessed irreflexive difference |
| `Aleph.Decoder` | `aleph:sec_2` finite decoder criterion |
| `Aleph.Ladder.Apartness` | `aleph:sec_3` apartness, distinctness, identity |
| `Aleph.Ladder.Tally` | `aleph:sec_3` zero, next, count, order, add, multiply |
| `Aleph.Ladder.Signed` | `aleph:sec_3` signed difference |
| `Aleph.Ladder.Ratio` | `aleph:sec_3` ratio and modulus |
| `Aleph.SN.Apartness` | `aleph:sec_3A` apartness interface |
| `Aleph.SN.EmptyReport` | `aleph:sec_3A` empty expression carries no report |
| `Aleph.SN.FourTerms` | `aleph:sec_3A` four terms on a report system |
| `Aleph.SN.DropReportEmpty` | `aleph:sec_3A` empty carrier drops the report term |
| `Aleph.SN.DropRetain` | `aleph:sec_3A` counted list drops the retain term |
| `Aleph.SN.DropDistinct` | `aleph:sec_3A` rebinding drops the distinct term |
| `Aleph.SN.DropRenew` | `aleph:sec_3A` one-shot carrier drops the renew term |
| `Aleph.SN.DropReportOnly` | `aleph:sec_3A` missing initial report on a one-point carrier |
| `Aleph.SN.Counting` | `aleph:sec_3A` generated counting and addition |
| `Aleph.SN.CarrierCut` | `aleph:sec_3A` directed cut and symmetric link |
| `Aleph.Features` | `aleph:sec_4` reports as lists of added features |
| `Aleph.Learner.Terms` | `aleph:sec_5` terms and the learner |
| `Aleph.Learner.Listing` | `aleph:sec_6` finite listing and mistake budget |
| `Aleph.Learner.Acting` | `aleph:sec_7` acting learner |
| `Aleph.Learner.ReceiptWorld` | `aleph:sec_8` receipts on a four-occasion world |
| `Aleph.Memory.Recall` | `aleph:sec_9` replies from memory |
| `Aleph.Memory.ClassLedger` | `aleph:sec_10` ledger bound by need classes |
| `Aleph.Pool.Residual` | `aleph:sec_11` pool learner without a cover row |
| `Aleph.Pool.LengthBound` | `aleph:sec_11A` pool-length bound |
| `Aleph.Memory.SectionReceipts` | `aleph:sec_12` receipts for sections 9 to 11 |
| `Aleph.CogOps.Liar` | `aleph:sec_13` memory conflict and stratified liar |
| `Aleph.CogOps.Mind` | `aleph:sec_14` belief shift on a carrier |
| `Aleph.CogOps.Nash` | `aleph:sec_15` two-actor Nash profiles |
| `Aleph.CogOps.Crowd` | `aleph:sec_16` joint report of a crowd |
| `Aleph.CogOps.Encounter` | `aleph:sec_17` vacuum step bound |
| `Aleph.LGGR.Gluing` | `aleph:sec_18` cochain gluing |
| `Aleph.AlephZero.Kernel` | `aleph:sec_19` bilateral kernel |
| `Aleph.AxiomReport` | `aleph:sec_20` axiom report |
-/

