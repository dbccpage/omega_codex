import Init
import Aleph.Woland.Operads.Colours
import Aleph.Woland.Operads.Planar
import Aleph.Woland.Operads.Subcolours
import Aleph.Woland.Operads.Polarized
import Aleph.Woland.Operads.WolandSwarm
import Aleph.Woland.Operads.AxiomAudit

/-!
# Aleph.Woland.Operads — Canonical Lean 4 Operads Barrel

AuthorityEffect: None.
GenesisEffect: None.
authorized_by: None.

Canonical consolidation of `OP-01`..`OP-19` and Woland swarm operad formalizations
under Lean `4.33.0` (`import Init` only, zero `sorry`, zero custom axioms, zero
`Classical.choice`), strictly on declared `Terms` (`holds_on`, `supplies_terms`,
`Receipt`, `AuthorityEffect.none`, `AuthorizedBy.none`).

Submodules:
- `Aleph.Woland.Operads.Colours`     : `C_10`, `SwarmWing`, `DdcOp`, `EstateHostSeat`, `Terms`, `Receipt`
- `Aleph.Woland.Operads.Planar`      : `OP-01`..`OP-17` planar tree operad, slice closure, exact Treg/residuals
- `Aleph.Woland.Operads.Subcolours`  : `OP-18` 8 subcolours, erasure functor, constructive associativity, 5 lifecycle facets
- `Aleph.Woland.Operads.Polarized`   : `OP-09` + `OP-19` 4-polarity core, FindingMonotonicity, Law 4/8
- `Aleph.Woland.Operads.WolandSwarm` : `SwarmSpecialization`, `SkillOperand`, `TwoSignalScreen`, `WorkflowQuotient`, `GateIdeal`, `ExplicitInputAction`, `DemandStep`/`HostStep`
- `Aleph.Woland.Operads.AxiomAudit`  : `#print axioms` census across all submodules.
-/
