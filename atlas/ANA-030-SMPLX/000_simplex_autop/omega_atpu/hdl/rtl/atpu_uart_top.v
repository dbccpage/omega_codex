// atpu_uart_top: the rank-certificate checker behind a serial port.
//
// Request, host -> board (all little-endian):
//   N (32 bits, frame words), TAG (32 bits, chosen by the host), N words.
// Reply, board -> host, 14 bytes:
//   'V', code, a[7:0], a[15:8], b[7:0], b[15:8], TAG (4 bytes), CRC (4 bytes)
// CRC is CRC-32 (IEEE 802.3, the one zlib.crc32 computes) over every request
// byte: N, TAG and the frame. The host compares TAG and CRC with what it sent,
// so a reply is bound to the request it answers. This binding is against
// mix-ups and line errors, not against an adversary: CRC-32 is not a MAC, and
// a durable, unforgeable receipt needs a device key (not in this design).
//
// One request at a time: the host waits for the reply. Bytes that arrive while
// a frame is being checked or answered are dropped, and the receiver then
// discards until the line has been idle for TIMEOUT_CLKS, so it resynchronises
// on the next request.
//
// Bounded recovery, with no power cycle:
//   * N = 0 is answered 0x31 (malformed); N > MAX_FRAME_WORDS is answered 0x30
//     (budget) at once, then the rest of that request is discarded.
//   * Receive watchdog: once a request has started, if no byte arrives for
//     TIMEOUT_CLKS (truncated or abandoned transfer, a line held low, or a
//     checker still waiting for a dropped word), the checker is reset, the
//     FIFO is cleared and the reply is 0x33 (timeout), or 0x32 if a word was
//     lost to overrun. TIMEOUT_CLKS must exceed the checker's longest compute
//     (under 60,000 clocks for an in-envelope frame); the default is 100 ms at
//     12 MHz.
//   * Overrun is scoped to one request: it is cleared when the next request
//     starts. If the FIFO ever overflows, that request's reply is 0x32.
// At 12 MHz and 115200 baud a word takes about 4,170 clocks to arrive and the
// longest stall between two words (the primality test) is about 5,600 clocks,
// so the 16-word FIFO holds at most two words. Overrun is expected only at
// much higher baud rates, which the simulation uses on purpose.
//
// LEDs latch the last reply: accept, reject (certificate rejected or modulus
// refused), stop (budget, malformed, overrun, timeout: no mathematical verdict).
`timescale 1ns/1ps
`default_nettype none
module atpu_uart_top #(
    parameter integer CLKS_PER_BIT = 104,
    parameter integer TIMEOUT_CLKS = 1_200_000
) (
    input  wire clk,
    input  wire rx,
    output wire tx,
    output reg  led_accept,
    output reg  led_reject,
    output reg  led_stop,
    output wire led_busy
);
    localparam [31:0] MAX_FRAME_WORDS = 32'd827;
    localparam [7:0]  C_BUDGET = 8'h30, C_MALFORMED = 8'h31,
                      C_OVERRUN = 8'h32, C_TIMEOUT = 8'h33;
    localparam [2:0]  M_HDR = 3'd0, M_TAG = 3'd1, M_BODY = 3'd2,
                      M_WAIT = 3'd3, M_REPLY = 3'd4, M_DISCARD = 3'd5;

    // Power-on reset.
    reg [7:0] por = 8'd0;
    wire rst = ~por[7];
    always @(posedge clk) if (!por[7]) por <= por + 8'd1;

    wire       rx_valid;
    wire [7:0] rx_data;
    atpu_uart_rx #(.CLKS_PER_BIT(CLKS_PER_BIT)) u_rx (
        .clk(clk), .rst(rst), .rx(rx), .valid(rx_valid), .data(rx_data));

    // CRC-32, reflected polynomial 0xEDB88320, one byte per clock.
    /* verilator lint_off BLKSEQ */
    function [31:0] crc_byte;
        input [31:0] c;
        input [7:0]  b;
        integer k;
        reg [31:0] x;
        begin
            x = c ^ {24'd0, b};
            for (k = 0; k < 8; k = k + 1)
                x = x[0] ? ((x >> 1) ^ 32'hEDB8_8320) : (x >> 1);
            crc_byte = x;
        end
    endfunction
    /* verilator lint_on BLKSEQ */

    reg  [2:0]  mode, after_reply;
    reg  [1:0]  nbyte;
    reg  [31:0] word, remaining, tag, crc;
    reg         overrun;
    reg  [23:0] idle;
    wire        timed_out = (idle == TIMEOUT_CLKS[23:0]);
    wire [31:0] wnext = {rx_data, word[31:8]};
    wire [31:0] cnext = crc_byte(crc, rx_data);
    wire        open_req = (mode == M_HDR && nbyte != 2'd0) || mode == M_TAG
                        || mode == M_BODY || mode == M_WAIT;

    // FIFO, 16 x 33 bits. Cleared on a watchdog abort.
    reg  [32:0] fifo [0:15];
    reg  [4:0]  wr, rd;
    reg         w_push, fifo_clear, core_rst;
    reg  [32:0] w_in;
    wire        empty = (wr == rd);
    wire        full  = (wr[3:0] == rd[3:0]) && (wr[4] != rd[4]);
    wire        s_ready;
    wire        pop = !empty && s_ready;
    wire [32:0] head = fifo[rd[3:0]];

    wire        v_valid;
    wire [7:0]  v_code;
    wire [15:0] v_a, v_b;
    atpu_rank_check u_chk (
        .clk(clk), .rst(rst | core_rst), .s_valid(!empty), .s_data(head[31:0]),
        .s_last(head[32]), .s_ready(s_ready), .v_valid(v_valid),
        .v_code(v_code), .v_a(v_a), .v_b(v_b));
    assign led_busy = (mode == M_WAIT) || !s_ready;

    // Reply shifter: 14 bytes, low byte first.
    reg  [111:0] out;
    reg  [3:0]   out_left;
    reg          tx_start;
    wire         tx_busy;
    atpu_uart_tx #(.CLKS_PER_BIT(CLKS_PER_BIT)) u_tx (
        .clk(clk), .rst(rst), .start(tx_start), .data(out[7:0]), .tx(tx), .busy(tx_busy));

    task reply;
        input [7:0]  code;
        input [15:0] a;
        input [15:0] b;
        input [31:0] t;
        input [31:0] c;
        input [2:0]  next;
        begin
            out <= {~c, t, b, a, code, 8'h56};
            out_left <= 4'd14;
            mode <= M_REPLY;
            after_reply <= next;
            led_accept <= (code == 8'h01);
            led_reject <= (code >= 8'h10 && code < 8'h30);
            led_stop   <= (code >= 8'h30);
        end
    endtask

    always @(posedge clk) begin
        w_push     <= 1'b0;
        fifo_clear <= 1'b0;
        core_rst   <= 1'b0;
        tx_start   <= 1'b0;
        if (rst) begin
            mode <= M_HDR; after_reply <= M_HDR; nbyte <= 2'd0;
            word <= 32'd0; remaining <= 32'd0; tag <= 32'd0; crc <= 32'hFFFF_FFFF;
            overrun <= 1'b0; idle <= 24'd0; out_left <= 4'd0;
            led_accept <= 1'b0; led_reject <= 1'b0; led_stop <= 1'b0;
        end else begin
            if (rx_valid) idle <= 24'd0;
            else if (!timed_out) idle <= idle + 24'd1;

            if (w_push && full) overrun <= 1'b1;

            if (rx_valid) begin
                case (mode)
                M_HDR: begin
                    if (nbyte == 2'd0) overrun <= 1'b0;          // a new request
                    crc   <= crc_byte((nbyte == 2'd0) ? 32'hFFFF_FFFF : crc, rx_data);
                    word  <= wnext;
                    nbyte <= nbyte + 2'd1;
                    if (nbyte == 2'd3) begin remaining <= wnext; mode <= M_TAG; end
                end
                M_TAG: begin
                    crc   <= cnext;
                    word  <= wnext;
                    nbyte <= nbyte + 2'd1;
                    if (nbyte == 2'd3) begin
                        tag <= wnext;
                        if (remaining == 32'd0)
                            reply(C_MALFORMED, 16'd0, 16'd0, wnext, cnext, M_HDR);
                        else if (remaining > MAX_FRAME_WORDS)
                            reply(C_BUDGET, 16'd0, 16'd0, wnext, cnext, M_DISCARD);
                        else mode <= M_BODY;
                    end
                end
                M_BODY: begin
                    crc   <= cnext;
                    word  <= wnext;
                    nbyte <= nbyte + 2'd1;
                    if (nbyte == 2'd3) begin
                        w_push <= 1'b1;
                        w_in   <= {remaining == 32'd1, wnext};
                        remaining <= remaining - 32'd1;
                        if (remaining == 32'd1) mode <= M_WAIT;
                    end
                end
                // A byte while a request is being checked or answered breaks
                // the one-at-a-time protocol: drop it and resynchronise after.
                M_WAIT, M_REPLY: after_reply <= M_DISCARD;
                default: ;   // M_DISCARD: drop
                endcase
            end else if (open_req && timed_out) begin
                // Watchdog: abandon the request, reset the checker, answer.
                core_rst   <= 1'b1;
                fifo_clear <= 1'b1;
                nbyte      <= 2'd0;
                reply(overrun ? C_OVERRUN : C_TIMEOUT, 16'd0, 16'd0, tag, crc, M_HDR);
            end else if (mode == M_DISCARD && timed_out) begin
                mode  <= M_HDR;
                nbyte <= 2'd0;
            end

            if (v_valid && mode == M_WAIT) begin
                nbyte <= 2'd0;
                reply(overrun ? C_OVERRUN : v_code, v_a, v_b, tag, crc,
                      rx_valid ? M_DISCARD : after_reply);
            end

            if (mode == M_REPLY) begin
                if (out_left != 4'd0 && !tx_busy && !tx_start) tx_start <= 1'b1;
                if (tx_start) begin
                    out <= {8'd0, out[111:8]};
                    out_left <= out_left - 4'd1;
                end
                if (out_left == 4'd0 && !tx_busy && !tx_start) begin
                    mode  <= after_reply;
                    nbyte <= 2'd0;
                    after_reply <= M_HDR;
                    // Discarding needs a fresh idle gap.
                    idle <= 24'd0;
                end
            end
        end
    end

    always @(posedge clk) begin
        if (rst || fifo_clear) begin
            wr <= 5'd0; rd <= 5'd0;
        end else begin
            if (w_push && !full) begin fifo[wr[3:0]] <= w_in; wr <= wr + 5'd1; end
            if (pop) rd <= rd + 5'd1;
        end
    end
endmodule
`default_nettype wire
