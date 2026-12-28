#!/usr/bin/env bash
# Mutation check: each mutant is a one-line bug in the RTL. The testbench must
# FAIL on every one of them. Exit 0 only if every mutant applied, compiled and
# was killed; exit 1 if any survived, did not apply or did not compile.
# Run from hdl/: `make mutants` (needs make vectors first).
set -u
cd "$(dirname "$0")/.."
OUT=build/mutants
mkdir -p "$OUT"
RTL_CORE=rtl/atpu_rank_check.v
RTL_UART=rtl/atpu_uart_top.v

# name # file # sed expression # testbench  ('#' separates: the expressions use '|')
MUTANTS=$(cat <<'EOF'
skip_kernel_rows#core#s/if (md_r != 16'd0)$/if (1'b0)/#rank
skip_pivot_order#core#s/S_C5: if (piv_bad || (npiv != 32'd0 \&\& piv_last >= nn))/S_C5: if (1'b0)/#rank
skip_left_entry_range#core#0,/entry_bad <= 1'b1;/s/if (w >= cert_p) entry_bad <= 1'b1;/if (1'b0) entry_bad <= 1'b1;/#rank
identity_diagonal_wrong#core#s/((ii == jj) ? 16'd1 : 16'd0)/((ii == jj) ? 16'd1 : 16'd1)/#rank
accept_without_last#core#s/if (s_last) state <= S_C3;/if (1'b1) state <= S_C3;/#rank
negative_unreduced#core#s/(a_neg \&\& md_r != 16'd0) ? (p16 - md_r) : md_r/md_r/#rank
skip_primality#core#s/if (md_r == 16'd0) verdict(C_NOT_PRIME/if (1'b0) verdict(C_NOT_PRIME/#rank
no_frame_word_budget#core#s/wcount == MAX_FRAME_WORDS)/1'b0)/#rank
no_receive_watchdog#uart#s/end else if (open_req \&\& timed_out) begin/end else if (1'b0) begin/#uart
sticky_overrun#uart#s/if (nbyte == 2'd0) overrun <= 1'b0;/if (1'b0) overrun <= 1'b0;/#uart
no_size_check#uart#s/else if (remaining > MAX_FRAME_WORDS)/else if (1'b0)/#uart
tag_not_echoed#uart#s/out <= {~c, t, b, a, code, 8'h56};/out <= {~c, 32'd0, b, a, code, 8'h56};/#uart
crc_skips_length#uart#s/crc   <= crc_byte((nbyte == 2'd0) ? 32'hFFFF_FFFF : crc, rx_data);/crc   <= 32'hFFFF_FFFF;/#uart
EOF
)

run_one() {
    local name=$1 which=$2 expr=$3 tb=$4 src core uart
    core=$RTL_CORE; uart=$RTL_UART
    if [ "$which" = core ]; then src=$RTL_CORE; core=$OUT/$name.v; else src=$RTL_UART; uart=$OUT/$name.v; fi
    sed "$expr" "$src" > "$OUT/$name.v"
    # Exactly one line must change.
    if [ "$(diff "$src" "$OUT/$name.v" | grep -c '^[<>]')" != 2 ]; then
        echo "$name: DID NOT APPLY AS ONE LINE" > "$OUT/$name.result"; return
    fi
    rm -f "$OUT/$name.vvp"
    if [ "$tb" = rank ]; then
        iverilog -g2005 -Ivectors -o "$OUT/$name.vvp" rtl/atpu_modred.v "$core" tb/tb_rank_check.v \
            2> "$OUT/$name.compile" || { echo "$name: DID NOT COMPILE" > "$OUT/$name.result"; return; }
    else
        iverilog -g2005 -Ivectors -o "$OUT/$name.vvp" rtl/atpu_modred.v "$core" rtl/atpu_uart.v "$uart" \
            tb/tb_uart_top.v 2> "$OUT/$name.compile" || { echo "$name: DID NOT COMPILE" > "$OUT/$name.result"; return; }
    fi
    (cd vectors && vvp -n "../$OUT/$name.vvp" > "../$OUT/$name.log" 2>&1)
    if grep -q '^PASS' "$OUT/$name.log"; then
        echo "$name: SURVIVED" > "$OUT/$name.result"
    else
        echo "$name: killed ($(grep -m1 -E 'MISMATCH|FAIL' "$OUT/$name.log" | cut -c1-90))" > "$OUT/$name.result"
    fi
}

while IFS='#' read -r name which expr tb; do
    [ -n "$name" ] || continue
    run_one "$name" "$which" "$expr" "$tb" &
done <<< "$MUTANTS"
wait

bad=0; total=0
while IFS='#' read -r name _ _ _; do
    [ -n "$name" ] || continue
    total=$((total + 1))
    cat "$OUT/$name.result"
    grep -q ': killed' "$OUT/$name.result" || bad=$((bad + 1))
done <<< "$MUTANTS"
echo "mutants=$total not_killed=$bad"
[ "$bad" -eq 0 ]
