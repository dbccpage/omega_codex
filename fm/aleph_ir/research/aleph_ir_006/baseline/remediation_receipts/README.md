# Remediation receipts

AuthorityEffect: None.

The ten production repairs are commit `e4afcfd7cca6c6d459a4a60961d7b9e7e8027dfb`, parent `804d56c035de4c1c3e1dfc3f700e7ed5dacf9fde`.

The regressions that call the shipped functions are `fm/aleph_ir/tests/test_production_defects.py`. They were run twice from `fm/aleph_ir` with `py -3.12 -m unittest tests.test_production_defects`. Each run reported `Ran 10 tests` and `OK`.

`python ballc.py` was run twice on a one-declaration fixture. The archives matched. A missing input and a digest-only verification exited 2. That fixture does not replace the preserved estate figures in `existing_measurements.md`.

Historical files under `fm/aleph_ir/receipts/` were not edited. No estate extraction was run for this package.
