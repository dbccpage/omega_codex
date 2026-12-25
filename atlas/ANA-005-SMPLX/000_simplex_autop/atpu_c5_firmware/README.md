# Pico 2 C5 firmware

The software is prepared for the non-wireless Raspberry Pi Pico 2 at 3.3 V.
It has not been flashed or physically tested in S4's software delivery.
See the [S4 instructions](../../../dag/derivations/integration/omega_products_2026-11-13/s4/README.md)
and [parts list](../../../dag/derivations/integration/omega_products_2026-11-13/s4/PARTS.md).

Build from the repository root, after installing the Arm target and filling
the pinned Cargo cache:

```powershell
cargo build --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5_firmware --features device --target thumbv8m.main-none-eabihf --release
```

The binary is `code/rust/target/thumbv8m.main-none-eabihf/release/atpu-c5-firmware`.
`build.rs` supplies the linker script and writes `firmware-identity.json`
under Cargo's target-specific build output directory. This identity hashes
the firmware/protocol sources, manifests, lockfile, compiler version, target,
profile and flags. It is a build fingerprint, not an image hash or attestation.
The S4 artifact manifest separately hashes the ELF and UF2 bytes.

Use the corrected [review bundle](../../../dag/derivations/integration/omega_products_2026-11-13/s4/firmware/review/manifest.json).
PR #119 review found that pinned HAL function changes reset IO_CTRL overrides:
disabling OE before converting to an output did not keep startup high impedance.
Drivers now remain `FunctionSioInput`; OUTOVER sets their value and OEOVER
explicitly enables only the allowed pins after arming. Release forces OE off.
The original bundle is preserved as history and must not be used for testing.
Host tests check bundle consistency; they do not measure electrical behavior.

Clock/USB setup adapts the rp-rs HAL's
[USB example](https://github.com/rp-rs/rp-hal/blob/main/rp235x-hal-examples/src/bin/usb.rs),
inspected Git blob `c1a243f77f9f66831e2b996ff17603de22a1e62d` on 2026-11-14.
The Arm linking layout follows the
[RP235x template](https://github.com/rp-rs/rp235x-project-template/blob/main/memory.x),
inspected blob `c803896f644b4d23b2799c4f9b6dae2a25a6d7e7`.
The applicable rp-rs [MIT notice](LICENSE-rp-rs-MIT) is retained.
The resolved HAL is **rp235x-hal 0.4.0**; the example on main has API differences
from this version, so the compiled source uses the pinned HAL's actual API.

The example USB VID/PID `16c0:27dd` is for local prototype development. It does
not represent an allocated Omega product identifier. Firmware identity is
checked at the application layer; a matching string still cannot authenticate
physical hardware. No secure-boot keys or OTP are programmed. Picotool's
"ARM Secure" describes the execution mode of the normal RP2350 image, not
authenticated measurement or a secure-boot deployment.
