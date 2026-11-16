#!/usr/bin/env bash
# regenerate lakefile.toml from the module list
cd "$(dirname "$0")"
libs="$*"
{ printf 'name = "booked_phase"\ndefaultTargets = ['; first=1; for l in $libs; do [ $first = 1 ] || printf ', '; printf '"%s"' "$l"; first=0; done; printf ']\n'; for l in $libs; do printf '\n[[lean_lib]]\nname = "%s"\n' "$l"; done; } > lakefile.toml
