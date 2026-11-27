// atpu_rank_check: hardware host-checker for a mod-p rank certificate.
//
// It is the hardware twin of omega_atpu::modp::check_rank_certificate_for.
// Given A (m x n, integers), a requested prime p and a certificate
// (rank r, pivot columns c_1 < .. < c_r, left factor X (r x m), kernel
// vectors v_t (n - r of them)), it accepts rank(A mod p) = r only if
//   (X A)[i][c_j] = [i = j] mod p      (so r <= rank)  and
//   A v_t = 0 mod p, v_t unit on the free columns   (so rank <= r).
// It never eliminates; it only multiplies and compares. The checks run in the
// Rust checker's order, so the first failure and its indices match Rust's.
//
// Declared envelope (anything outside answers BUDGET_HW_LIMIT, no evidence):
//   m, n <= 16; p < 2^16; A entries are i32; certificate entries are u32.
// Frame: 32-bit words on a valid/ready stream, s_last on the final word.
//   MAGIC, req_p, cert_p, m, n, A[m*n] (row-major, i32), cert_rows, cert_cols,
//   rank, npiv, piv[npiv], nleft, {len, x[len]}*nleft, nker, {len, v[len]}*nker
// An ACCEPT needs the whole frame parsed with s_last on exactly the final word.
// Early stops (modulus, budget) are non-accepting and report at s_last.
// Frame-word budget: npiv, nleft, nker and len are untrusted 32-bit counts,
// so a frame longer than MAX_FRAME_WORDS (the longest an in-envelope
// certificate needs) stops with BUDGET_HW_LIMIT at word MAX_FRAME_WORDS + 1.
// The device then drains to s_last; the transport bounds that (see the
// UART top's watchdog).
//
// Exact integer arithmetic only. AuthorityEffect: None: an ACCEPT is a checker
// result for this frame, not an admission.
`timescale 1ns/1ps
`default_nettype none
module atpu_rank_check (
    input  wire        clk,
    input  wire        rst,
    input  wire        s_valid,
    input  wire [31:0] s_data,
    input  wire        s_last,
    output wire        s_ready,
    output reg         v_valid,
    output reg  [7:0]  v_code,
    output reg  [15:0] v_a,
    output reg  [15:0] v_b
);
    localparam [31:0] MAGIC = 32'hA7B0_0001;
    // 5 header words + 16*16 entries + 3 shape words + (1 + 16) pivots
    // + 2 * (1 + 16 * (1 + 16)) vector-list words.
    localparam [9:0]  MAX_FRAME_WORDS = 10'd827;

    localparam [7:0] C_ACCEPT        = 8'h01,
                     C_MOD_MISMATCH  = 8'h10,
                     C_MOD_TOO_LARGE = 8'h11,
                     C_NOT_PRIME     = 8'h12,
                     C_SHAPE_MATRIX  = 8'h20,
                     C_SHAPE_RANK    = 8'h21,
                     C_PIVOTS        = 8'h22,
                     C_SHAPE_VECTORS = 8'h23,
                     C_ENTRY         = 8'h24,
                     C_LEFT_INVERSE  = 8'h25,
                     C_KER_NORM      = 8'h26,
                     C_KER_NOT_KER   = 8'h27,
                     C_BUDGET        = 8'h30,
                     C_MALFORMED     = 8'h31;

    // Receive states (s_ready = 1) come first.
    localparam [5:0] S_MAGIC = 6'd0,  S_REQP  = 6'd1,  S_CERTP = 6'd2,
                     S_M     = 6'd3,  S_N     = 6'd4,  S_A     = 6'd5,
                     S_CROWS = 6'd6,  S_CCOLS = 6'd7,  S_RANK  = 6'd8,
                     S_NPIV  = 6'd9,  S_PIV   = 6'd10, S_NLEFT = 6'd11,
                     S_LLEN  = 6'd12, S_LENT  = 6'd13, S_NKER  = 6'd14,
                     S_KLEN  = 6'd15, S_KENT  = 6'd16, S_DRAIN = 6'd17,
                     S_LAST_RX = 6'd17,
                     // Compute states.
                     S_PRIME = 6'd20, S_PRIME_D = 6'd21, S_PRIME_W = 6'd22,
                     S_ARED  = 6'd23,
                     S_C3 = 6'd24, S_C4 = 6'd25, S_C5 = 6'd26, S_C6 = 6'd27,
                     S_C7 = 6'd28, S_LINIT = 6'd29,
                     S_D_RD = 6'd30, S_D_MAC = 6'd31, S_D_RED = 6'd32,
                     S_KINIT = 6'd33, S_KN_RD = 6'd34, S_KN_CHK = 6'd35,
                     S_EMIT = 6'd36;

    reg [5:0] state;
    assign s_ready = (state <= S_LAST_RX);
    wire take = s_valid && s_ready;

    // Frame fields.
    reg [31:0] req_p, cert_p, mm, nn, crow, ccol, rank, npiv, nleft, nker;
    reg [31:0] cnt, vec, vlen, piv_last;
    reg [9:0]  wcount;          // words of this frame consumed so far
    reg        piv_seen, piv_bad, left_len_bad, ker_len_bad, entry_bad;
    reg [4:0]  arow, acol;
    reg [3:0]  pivv [0:15];
    reg        a_neg;

    wire [15:0] p16  = cert_p[15:0];
    wire [4:0]  m5   = mm[4:0];
    wire [4:0]  n5   = nn[4:0];
    wire [4:0]  r5   = rank[4:0];

    // Modular reducer, shared.
    reg         md_start;
    reg  [39:0] md_x;
    reg  [15:0] md_m;
    /* verilator lint_off UNUSEDSIGNAL */
    wire        md_busy;
    /* verilator lint_on UNUSEDSIGNAL */
    wire        md_done;
    wire [15:0] md_r;
    atpu_modred u_red (.clk(clk), .rst(rst), .start(md_start), .x(md_x),
                       .m(md_m), .busy(md_busy), .done(md_done), .r(md_r));

    // Check loop registers.
    reg        dmode;          // 0: left inverse (i, j); 1: kernel row (t, row)
    reg [4:0]  ii, jj, tt, row, kk, ss;
    reg [39:0] acc;
    reg [8:0]  dd;             // trial divisor, odd, <= 257

    // Block memories: 16 x 16 entries of 16 bits each. Synchronous read.
    reg [15:0] amem [0:255];
    reg [15:0] xmem [0:255];
    reg [15:0] kmem [0:255];
    reg        a_we, x_we, k_we;
    reg [7:0]  a_wa, x_wa, k_wa;
    reg [15:0] a_wd, x_wd, k_wd;
    reg [15:0] aq, xq, kq;
    wire [3:0] cj = pivv[jj[3:0]];
    wire [7:0] a_ra = dmode ? {row[3:0], kk[3:0]} : {kk[3:0], cj};
    wire [7:0] x_ra = {ii[3:0], kk[3:0]};
    wire [7:0] k_ra = {tt[3:0], kk[3:0]};
    always @(posedge clk) begin
        if (a_we) amem[a_wa] <= a_wd;
        aq <= amem[a_ra];
    end
    always @(posedge clk) begin
        if (x_we) xmem[x_wa] <= x_wd;
        xq <= xmem[x_ra];
    end
    always @(posedge clk) begin
        if (k_we) kmem[k_wa] <= k_wd;
        kq <= kmem[k_ra];
    end

    wire [31:0] prod = dmode ? ({16'd0, aq} * {16'd0, kq}) : ({16'd0, xq} * {16'd0, aq});

    // Pivot indicator over columns, valid once C5 has passed.
    reg [15:0] is_pivot;
    integer q, c;
    always @* begin
        is_pivot = 16'd0;
        for (c = 0; c < 16; c = c + 1)
            for (q = 0; q < 16; q = q + 1)
                if (q < r5 && pivv[q] == c[3:0]) is_pivot[c] = 1'b1;
    end

    wire [4:0]  mn_min = (m5 < n5) ? m5 : n5;
    wire [31:0] w      = s_data;
    wire [31:0] w_mag  = w[31] ? (~w + 32'd1) : w;
    wire [16:0] dd_sq  = dd * dd;

    // Set the verdict; go to EMIT if the frame has ended, else drain to s_last.
    task verdict;
        input [7:0]  code;
        input [15:0] a;
        input [15:0] b;
        input        frame_over;
        begin
            v_code <= code;
            v_a    <= a;
            v_b    <= b;
            state  <= frame_over ? S_EMIT : S_DRAIN;
        end
    endtask

    // A word that does not end the parse must not carry s_last.
    task advance;
        input [5:0] nxt;
        begin
            if (s_last) verdict(C_MALFORMED, 16'd0, 16'd0, 1'b1);
            else state <= nxt;
        end
    endtask

    // The word that ends the parse must carry s_last.
    task finish_parse;
        begin
            if (s_last) state <= S_C3;
            else verdict(C_MALFORMED, 16'd0, 16'd0, 1'b0);
        end
    endtask

    always @(posedge clk) begin
        v_valid  <= 1'b0;
        md_start <= 1'b0;
        a_we     <= 1'b0;
        x_we     <= 1'b0;
        k_we     <= 1'b0;
        if (rst) begin
            state  <= S_MAGIC;
            v_code <= 8'd0;
            v_a    <= 16'd0;
            v_b    <= 16'd0;
            dmode  <= 1'b0;
        end else begin
            if (take && state != S_MAGIC && state != S_DRAIN)
                wcount <= wcount + 10'd1;
            if (take && state != S_MAGIC && state != S_DRAIN && wcount == MAX_FRAME_WORDS)
                verdict(C_BUDGET, 16'd0, 16'd0, s_last);
            else case (state)
            // ---------------------------------------------------------- receive
            S_MAGIC: if (take) begin
                wcount <= 10'd1;
                piv_seen <= 1'b0; piv_bad <= 1'b0;
                left_len_bad <= 1'b0; ker_len_bad <= 1'b0; entry_bad <= 1'b0;
                if (w != MAGIC) verdict(C_MALFORMED, 16'd0, 16'd0, s_last);
                else advance(S_REQP);
            end
            S_REQP: if (take) begin req_p <= w; advance(S_CERTP); end
            S_CERTP: if (take) begin
                cert_p <= w;
                if (w != req_p)            verdict(C_MOD_MISMATCH, 16'd0, 16'd0, s_last);
                else if (w[31])            verdict(C_MOD_TOO_LARGE, 16'd0, 16'd0, s_last);
                else if (w[31:16] != 16'd0) verdict(C_BUDGET, 16'd0, 16'd0, s_last);
                else advance(S_PRIME);
            end
            S_M: if (take) begin mm <= w; advance(S_N); end
            S_N: if (take) begin
                nn <= w;
                arow <= 5'd0; acol <= 5'd0;
                if (mm > 32'd16 || w > 32'd16) verdict(C_BUDGET, 16'd0, 16'd0, s_last);
                else if (mm == 32'd0 || w == 32'd0) advance(S_CROWS);
                else advance(S_A);
            end
            S_A: if (take) begin
                if (s_last) verdict(C_MALFORMED, 16'd0, 16'd0, 1'b1);
                else begin
                    a_neg    <= w[31];
                    md_x     <= {8'd0, w_mag};
                    md_m     <= p16;
                    md_start <= 1'b1;
                    state    <= S_ARED;
                end
            end
            S_CROWS: if (take) begin crow <= w; advance(S_CCOLS); end
            S_CCOLS: if (take) begin ccol <= w; advance(S_RANK); end
            S_RANK:  if (take) begin rank <= w; advance(S_NPIV); end
            S_NPIV: if (take) begin
                npiv <= w; cnt <= 32'd0;
                advance(w == 32'd0 ? S_NLEFT : S_PIV);
            end
            S_PIV: if (take) begin
                if (cnt < 32'd16) pivv[cnt[3:0]] <= w[3:0];
                if (piv_seen && w <= piv_last) piv_bad <= 1'b1;
                piv_seen <= 1'b1;
                piv_last <= w;
                cnt <= cnt + 32'd1;
                advance(cnt + 32'd1 == npiv ? S_NLEFT : S_PIV);
            end
            S_NLEFT: if (take) begin
                nleft <= w; vec <= 32'd0;
                advance(w == 32'd0 ? S_NKER : S_LLEN);
            end
            S_LLEN: if (take) begin
                vlen <= w; cnt <= 32'd0;
                if (w != mm) left_len_bad <= 1'b1;
                if (w != 32'd0) advance(S_LENT);
                else begin
                    vec <= vec + 32'd1;
                    advance(vec + 32'd1 == nleft ? S_NKER : S_LLEN);
                end
            end
            S_LENT: if (take) begin
                if (vec < 32'd16 && cnt < 32'd16) begin
                    x_we <= 1'b1; x_wa <= {vec[3:0], cnt[3:0]}; x_wd <= w[15:0];
                end
                if (w >= cert_p) entry_bad <= 1'b1;
                cnt <= cnt + 32'd1;
                if (cnt + 32'd1 == vlen) begin
                    vec <= vec + 32'd1;
                    advance(vec + 32'd1 == nleft ? S_NKER : S_LLEN);
                end else advance(S_LENT);
            end
            S_NKER: if (take) begin
                nker <= w; vec <= 32'd0;
                if (w == 32'd0) finish_parse;
                else advance(S_KLEN);
            end
            S_KLEN: if (take) begin
                vlen <= w; cnt <= 32'd0;
                if (w != nn) ker_len_bad <= 1'b1;
                if (w != 32'd0) advance(S_KENT);
                else begin
                    vec <= vec + 32'd1;
                    if (vec + 32'd1 == nker) finish_parse;
                    else advance(S_KLEN);
                end
            end
            S_KENT: if (take) begin
                if (vec < 32'd16 && cnt < 32'd16) begin
                    k_we <= 1'b1; k_wa <= {vec[3:0], cnt[3:0]}; k_wd <= w[15:0];
                end
                if (w >= cert_p) entry_bad <= 1'b1;
                cnt <= cnt + 32'd1;
                if (cnt + 32'd1 == vlen) begin
                    vec <= vec + 32'd1;
                    if (vec + 32'd1 == nker) finish_parse;
                    else advance(S_KLEN);
                end else advance(S_KENT);
            end
            S_DRAIN: if (take && s_last) state <= S_EMIT;

            // ------------------------------------------- modulus admission
            // Trial division up to sqrt(p): a proof of primality, as in Rust.
            S_PRIME: begin
                if (p16 < 16'd2) verdict(C_NOT_PRIME, 16'd0, 16'd0, 1'b0);
                else if (!p16[0]) begin
                    if (p16 == 16'd2) state <= S_M;
                    else verdict(C_NOT_PRIME, 16'd0, 16'd0, 1'b0);
                end else begin
                    dd <= 9'd3;
                    state <= S_PRIME_D;
                end
            end
            S_PRIME_D: begin
                if (dd_sq > {1'b0, p16}) state <= S_M;
                else begin
                    md_x <= {24'd0, p16};
                    md_m <= {7'd0, dd};
                    md_start <= 1'b1;
                    state <= S_PRIME_W;
                end
            end
            S_PRIME_W: if (md_done) begin
                if (md_r == 16'd0) verdict(C_NOT_PRIME, 16'd0, 16'd0, 1'b0);
                else begin dd <= dd + 9'd2; state <= S_PRIME_D; end
            end

            // ------------------------------------------- A entry reduction
            S_ARED: if (md_done) begin
                a_we <= 1'b1;
                a_wa <= {arow[3:0], acol[3:0]};
                a_wd <= (a_neg && md_r != 16'd0) ? (p16 - md_r) : md_r;
                if (acol + 5'd1 == n5) begin
                    acol <= 5'd0;
                    arow <= arow + 5'd1;
                    state <= (arow + 5'd1 == m5) ? S_CROWS : S_A;
                end else begin
                    acol <= acol + 5'd1;
                    state <= S_A;
                end
            end

            // ------------------------------------------- structural checks
            S_C3: if (crow != mm || ccol != nn) verdict(C_SHAPE_MATRIX, 16'd0, 16'd0, 1'b1);
                  else state <= S_C4;
            S_C4: if (rank > {27'd0, mn_min} || npiv != rank || nleft != rank
                      || nker != nn - rank)
                      verdict(C_SHAPE_RANK, 16'd0, 16'd0, 1'b1);
                  else state <= S_C5;
            S_C5: if (piv_bad || (npiv != 32'd0 && piv_last >= nn))
                      verdict(C_PIVOTS, 16'd0, 16'd0, 1'b1);
                  else state <= S_C6;
            S_C6: if (left_len_bad || ker_len_bad) verdict(C_SHAPE_VECTORS, 16'd0, 16'd0, 1'b1);
                  else state <= S_C7;
            S_C7: if (entry_bad) verdict(C_ENTRY, 16'd0, 16'd0, 1'b1);
                  else state <= S_LINIT;

            // ------------------------------------------- (X A)[i][c_j] = [i = j]
            S_LINIT: begin
                ii <= 5'd0; jj <= 5'd0; kk <= 5'd0; acc <= 40'd0; dmode <= 1'b0;
                state <= (r5 == 5'd0) ? S_KINIT : S_D_RD;
            end
            S_D_RD: begin
                if (kk == (dmode ? n5 : m5)) begin
                    md_x <= acc; md_m <= p16; md_start <= 1'b1;
                    state <= S_D_RED;
                end else state <= S_D_MAC;
            end
            S_D_MAC: begin
                acc <= acc + {8'd0, prod};
                kk <= kk + 5'd1;
                state <= S_D_RD;
            end
            S_D_RED: if (md_done) begin
                kk <= 5'd0; acc <= 40'd0;
                if (!dmode) begin
                    if (md_r != ((ii == jj) ? 16'd1 : 16'd0))
                        verdict(C_LEFT_INVERSE, {11'd0, ii}, {11'd0, jj}, 1'b1);
                    else if (jj + 5'd1 != r5) begin jj <= jj + 5'd1; state <= S_D_RD; end
                    else if (ii + 5'd1 != r5) begin jj <= 5'd0; ii <= ii + 5'd1; state <= S_D_RD; end
                    else state <= S_KINIT;
                end else begin
                    if (md_r != 16'd0)
                        verdict(C_KER_NOT_KER, {11'd0, tt}, {11'd0, row}, 1'b1);
                    else if (row + 5'd1 != m5) begin row <= row + 5'd1; state <= S_D_RD; end
                    else if (tt + 5'd1 != nker[4:0]) begin
                        tt <= tt + 5'd1; kk <= 5'd0; ss <= 5'd0; dmode <= 1'b0;
                        state <= S_KN_RD;
                    end else verdict(C_ACCEPT, {11'd0, r5}, 16'd0, 1'b1);
                end
            end

            // ------------------------------------------- kernel vectors
            S_KINIT: begin
                tt <= 5'd0; kk <= 5'd0; ss <= 5'd0; dmode <= 1'b0;
                if (nker == 32'd0) verdict(C_ACCEPT, {11'd0, r5}, 16'd0, 1'b1);
                else state <= S_KN_RD;
            end
            S_KN_RD: begin
                if (kk == n5) begin
                    // Normalisation passed; now A v_t = 0, row by row.
                    kk <= 5'd0; acc <= 40'd0; row <= 5'd0; dmode <= 1'b1;
                    if (m5 != 5'd0) state <= S_D_RD;
                    else if (tt + 5'd1 != nker[4:0]) begin
                        tt <= tt + 5'd1; ss <= 5'd0; dmode <= 1'b0; state <= S_KN_RD;
                    end else verdict(C_ACCEPT, {11'd0, r5}, 16'd0, 1'b1);
                end else state <= S_KN_CHK;
            end
            S_KN_CHK: begin
                if (!is_pivot[kk[3:0]]) begin
                    if (kq != ((ss == tt) ? 16'd1 : 16'd0)) verdict(C_KER_NORM, {11'd0, tt}, 16'd0, 1'b1);
                    else begin ss <= ss + 5'd1; kk <= kk + 5'd1; state <= S_KN_RD; end
                end else begin
                    kk <= kk + 5'd1; state <= S_KN_RD;
                end
            end

            S_EMIT: begin
                v_valid <= 1'b1;
                state   <= S_MAGIC;
            end
            default: state <= S_MAGIC;
            endcase
        end
    end
endmodule
`default_nettype wire
