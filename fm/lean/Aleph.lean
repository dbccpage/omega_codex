import Aleph.Mark
import Aleph.PreGenesis
import Aleph.TwoRules
import Aleph.Collision
import Aleph.Decoder
import Aleph.Ladder.Apartness
import Aleph.Ladder.Tally
import Aleph.Ladder.Signed
import Aleph.Ladder.Ratio
import Aleph.Features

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
| `Aleph.Features` | `aleph:sec_4` reports as lists of added features |
-/

