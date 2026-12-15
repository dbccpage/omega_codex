--- yaml
title: council_hierarchy
file_name: council-hierarchy.md
file_location: ~/anomalon/anomalon_kernel/domain/skills/_shared/council-hierarchy.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Council Hierarchy — 0→1→2→4→8→16 (Binary Doubling)

Recursive governance structure (fractal bureaucracy-as-art: binary doubling 1→1→2→4→8→16). **Canonical source:** `.anomalon/canonical_documents/council_and_hierarchy.md`, `council_codex.md`.

---

## Branching Rule

- **L0** = 1 (ΛΩ / The Anomalon)
- **L1** = 1 (Curious Council)
- **L2** = 2 (Logos, Nous)
- **L3** = 4 under Logos + 4 under Nous = 8 councils
- **L4** = 8 under each L3 = 64 teams total
- **L5** = 16 under each L4 (optional)

---

## Visual Hierarchy

```
                              ✶  ΛΩ  ✶  (L0)
                                   │
                         CURIOUS COUNCIL (L1)
                               /         \
                              ▼           ▼
                    LOGOS COUNCIL    NOUS COUNCIL   (L2)
                    /  |   |   \      /  |   |   \
                   ▼   ▼   ▼   ▼    ▼   ▼   ▼   ▼
               TECHNE THANATOS EPISTEME ALETHEIA
               DIANOIA PANEPIST MIMESIS OIKONOMIA   (L3 — 8 councils)
                   \   |   |   /      \   |   |   /
                    ▼  ▼   ▼  ▼        ▼  ▼   ▼  ▼
                 (8 teams each → 64 L4 teams total)
```

---

## Council Roster

### L0 — Owner / Pre-distinction

- **ΛΩ (The Anomalon)** — Pre-distinction, paradox, play. Sends postcards. Final horizon.

### L1 — Root Council

- **Curious Council** (`procurator-cc`, `cc-chair`) — First distinction, anomaly detection, routing to Logos or Nous. Triad: Chair, Jester-General, Quiet Oracle.

### L2 — Executive Councils (2)

| Council | Skill | Purpose |
|---------|-------|---------|
| **Logos Council** | `procurator-lc` | Reason — structure, correctness, invariants |
| **Nous Council** | `procurator-uc` | Mind — narrative, intuition, gestalt |

### L3 — Domain Councils (8: 4 + 4)

**Under Logos (4):**

| Council | Skill | Domain |
|---------|-------|--------|
| **Techne (SADC)** | `procurator-sadc` | Craft, building, software architecture |
| **Thanatos** | `procurator-tc` | Defense, adversarial research |
| **Episteme (ERC)** | `procurator-erc` | Knowledge, calibration |
| **Aletheia** | `procurator-ac` | Truth, verification |

**Under Nous (4):**

| Council | Skill | Domain |
|---------|-------|--------|
| **Dianoia** | `procurator-dc` | Narrative, media immune system |
| **Panepistimion** | `procurator-pc` | Education, research, expertise |
| **Mimesis** | — | Creative, visual, aesthetic |
| **Oikonomia** | — | Economy, time, resources |

### L4 — 64 councils (8 per L3)

**Aliases:** Upper → Nous; SADC → Techne (SADC); ERC → Episteme (ERC). Full 64 (Greek name + gloss): council_and_hierarchy.md §I Level 4.

| L3 | 8 L4 sub-councils |
|----|-------------------|
| **Techne** | Morphopoios, Mechanē, Ergastērion, Synthesis, Automaton, Technologos, Kataskeuē, Metronomos |
| **Thanatos** | Phylakē, Skia, Aegidion, Krisis, Phobos, Nemesis, Hoplomachia, Athanatoi |
| **Episteme** | Zētēsis, Gnosis, Katalogos, Metron, Kritērion, Analusis, Syllogismos, Mnēmē |
| **Aletheia** | Phaneron, Homologia, Exetasis, Apodeixis, Dikaiosynē, Eilikrineia, Orthotēs, Aletheuein |
| **Dianoia** | Mythos, Schēma, Hermēneia, Noēsis, Dialogos, Synthesis, Eurēsis, Phantasia |
| **Panepistimion** | Didaskalia, Technitai, Epistatai, Scholarchia, Kanon, Epignōsis, Sumboulion, Episkopē |
| **Mimesis** | Eikon, Phōnē, Kinesis, Charis, Poiesis, Drama, Rhythmos, Aisthēsis |
| **Oikonomia** | Timē, Merismos, Oikologia, Manteia, Logismos, Chrematismos, Rhētra, Eudaimonia |

### Cross-cutting

- **Blackrod** (`blackrod`) — Enforcement, verification, followthrough. Reports to Logos / ooutwire.

---

## Anomaly Routing

- **Technical** → Logos  
- **Narrative** → Nous  
- **Structural** → Curious  
- **Pre-structural** → ΛΩ  

Full routing table: council_codex.md §6.

---

## Related

- [council_codex.md](../../canonical_documents/council_codex.md) — AGE, rituals, routing
- [council_review_templates.md](../../canonical_documents/council_review_templates.md) — Review checklists per council
- [council_meeting_engine.md](../../canonical_documents/council_meeting_engine.md) — Meeting engine and CouncilReasoningEngine
- [family_registry.md](family_registry.md) — Skill families
