# Documents kept from the retired wiki

The published wiki pages were emptied on 2026-11-15. The wiki Git history records both
the last populated revision and the empty tree. Six curriculum pages and five RSI
and Bell notes were moved into the archive with their navigation adapted to the repository.

| Wiki snapshot | Commit | Files |
| --- | --- | ---: |
| Last populated snapshot | `f563faaed2d54ba907d01801aa4dd74bbfa673ff` | 41 |
| Empty snapshot | `13ae356ada4c034ce3e1303e9c1a99bc1f9338eb` | 0 |

From a clone of `https://github.com/dbccpage/cognitive_warfare.wiki.git`, list
the original pages with `git ls-tree -r --name-only f563faaed2d54ba907d01801aa4dd74bbfa673ff`.
Use `git show f563faaed2d54ba907d01801aa4dd74bbfa673ff:<page-path>` to recover an individual page.

## Kept

- [Cognition, evidence, and institutional decisions](../TEMP/cognition_evidence_curriculum/Textbook-00-Index-and-Curriculum.md): the revised 2026-10-31 curriculum. It withdraws earlier teaching claims about a universal drive triad, a guaranteed extraction ratio, direct neurochemical explanations, and unverified personal intent.
- [RSI and Bell reading guides](../TEMP/rsi_and_bell_reading.md): agentic-AI notes for papers 000–003, with a `reading_guide.md` inside each package. The monographs in those packages remain the manuscripts. LGGR monitor names in the guides are carried from the wiki and are not rechecked by this move.

## Deleted as duplicates

- Basis 00–10 and Corpus 00–03. Those pages rendered `documentation/basis_*.jsonl` and the related catalogues. The source text remains in the JSONL `content` fields and in [documentation](../../../documentation/README.md).
- Governance 01–04. Those pages concatenated designs that already live in [documentation/intelligence_community](../../../documentation/intelligence_community/README.md), including the directorate and bureau YAML.
- Research 01–03. Those pages were navigation to [paper 004](../004_institutional_knowledge_and_witnessed_difference/README.md), the [research core](../../../documentation/programme/research_core.md), and the [institution record](../../../documentation/programme/institution.md).
- Home, sidebar, and footer provided wiki navigation. The earlier local import manifest is documented in the [research guide](../../../documentation/cognitive_warfare_research_guide.md).

Historical publication receipts under `dag/derivations/publication_records/evidence/` still name the old wiki URL. They record the 2026-10-31 push. They are not live links.
