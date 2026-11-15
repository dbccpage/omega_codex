# Firmware selection

Use **[review/atpu-c5.uf2](review/atpu-c5.uf2)** together with its
[identity](review/firmware-identity.json) and [manifest](review/manifest.json).

The files directly in this directory are the original S4 delivery. They are
preserved historical evidence, superseded by PR #119 review. The original
initialization changed pin function after disabling output; pinned HAL 0.4.0
clears that override and could drive before arming. Do not flash that image.

The corrected firmware keeps drive pins in SIO input mode and explicitly
controls output value/enable overrides. Compilation and bundle consistency
checks have software scope; physical verification remains pending.
