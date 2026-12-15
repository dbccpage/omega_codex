# Match of the v0.0.0 file review to these notes

The file review lives at
`_ow/omega_engine_archive-main/v0.0.0_review/`.
These notes reviewed the flattened tree at
`_ow/omega_epistemic/omega_engine_v0/`.
This note matches the two by bytes.
It does not re-rate files.

The hash is SHA-256 after turning CR LF and bare CR into LF.
A match is the same text.
It is not a new reading.

## Shared text

Of the 1,204 Python and Rust paths in `inventory.json`:

- 721 are in the flattened tree and match.
- 0 are in both trees and differ.
- 483 are only in the archive.
- 0 inventory paths are missing from the archive.

The 721 use this path map:

- `omega_core/src/...` in the archive is `src/...` in the flatten.
- `application/...` and `omega_py/...` keep the same relative path.

Counts on that shared text:

| Tree | Files | Same |
| --- | ---: | ---: |
| `application` | 484 | 484 |
| `src` (archive `omega_core/src`) | 180 | 180 |
| `omega_py` | 57 | 57 |

Ratings on those 721, unchanged:
40 at 1, 395 at 2, 191 at 3, 93 at 4, 2 at 5.

The two keeps on the shared text are
`application/services/scheme_detector.py` and
`omega_core/src/ascent/orbit_reduction.rs`.
`domain/invariants/temporal_monitor.py` is the third keep.
It is not in the flattened tree.

Report 10 hashed three of 181 `src` paths and left 178 unhashed.
The 180 `.rs` files are now all matched.
The extra flattened file is
`src/catkit/single_obstruction/lawvere_semantics.rs.archive`.
It is not in the Python and Rust inventory.

Reports 04 through 09 read this shared text.
Their line citations apply to the archive copies of those files.
Reports 02 and 03 read `ascent_tower` and `lambda-engine`.
Those folders are not in the 1,204.

## Archive only

The 483 paths are outside the flattened tree.
Ratings there:
39 at 1, 257 at 2, 142 at 3, 44 at 4, 1 at 5.

Tops: `domain` 261, `infrastructure` 86, `.sprints` 52,
`frontend` 38, `.compost` 20, `.cognition` 10, `scripts` 10,
and five files under `.agents`, `.codex`, `.prompts`, and `.skills`.

Reports 08 and 09 do not cover `domain` or `infrastructure`.
Report 10 names those trees and does not rate the 1,204.

The v0.0.0 ratings still do not extend to v0.0.1, v0.0.2,
or v0.1.0.
That limit is `11-consolidated-disposition.md`.
