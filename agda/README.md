# Cubical Agda

[`XorPresentation.agda`](XorPresentation.agda) checks a concrete part of
OWE-350. The Boolean XOR presentation fixes the readout to `Bool`, with
`false` as zero. Negating both carrier inputs leaves the readout unchanged.
Cubical univalence and `ua→2` extend this observation to a path from the
bundled presentation to itself. Transport of `false` along the carrier
projection of that path produces `true`. Transport along reflexivity
produces `false`. The module proves that the two paths are distinct.

The [full comparison](../dag/derivations/08_finite_to_continuum/cubical_agda_track.md)
still calls for both carrier and readout to vary, the complete observer record,
the groupoid laws, and the path-to-`PresIso` equivalence.

## Check

Use [Agda 2.8.0.1](https://github.com/agda/agda/releases/tag/v2.8.0.1)
and [Cubical v0.9](https://github.com/agda/cubical/tree/b150186d2544e7efeddd31e5d14a8b9ecbb100f7).
The Windows check used the matching `zlib1.dll` from Git for Windows
alongside the portable Agda executable.
Register the pinned checkout's `cubical.agda-lib` in the Agda libraries
file and check the module from the repository root.

```text
agda --no-default-libraries -l cubical-0.9 -i agda agda/XorPresentation.agda
```

The module checked on native Windows with Agda `2.8.0.1-001a4ed` and the
pinned Cubical library. The checked source SHA-256 is
`ac923535023583feabbf68df89a007b5da7786994bb3f748af675534776c601f`.
The module uses `--safe --cubical --guardedness`. The library supplies `ua`
through Cubical Glue, `uaβ` for transport, and `ua→2` for the dependent path
of the binary readout function.
