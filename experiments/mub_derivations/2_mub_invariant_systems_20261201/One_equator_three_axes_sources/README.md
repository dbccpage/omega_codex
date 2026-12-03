# One equator, three axes

Editable manuscript and figures, 30 November 2026. This 12 pt manuscript extends the earlier v1.4 preprint. [One equator, three axes, v1.4](https://doi.org/10.5281/zenodo.24640236)

To rebuild, extract this archive, set SOURCE_DATE_EPOCH to 1795996800 and run `tectonic -X compile manuscript.tex` from the extracted directory. The compiled bibliography and both vector figures are included. A populated Tectonic cache supports `--only-cached`.

The accompanying verification archive contains ten mathematical checks. After extracting it, run `python -B verify.py center` to verify the center floor and its 36 equality rays. To run all ten jobs, place the original v1.3 verification ZIP beside `verify.py` and run `python -B verify.py full --receipt full.json`. [Original v1.3 verification kit](https://doi.org/10.5281/zenodo.24637309)

Noah Erlwein licenses the manuscript text under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) and the new verification programs under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0). Earlier and third-party materials retain their respective notices.

The Methods table maps each theorem to its checker or analytic proof. It gives the exact acceptance threshold for regenerated quaternionic witnesses. The supplement README explains how to reproduce the checks and save a fresh receipt.
