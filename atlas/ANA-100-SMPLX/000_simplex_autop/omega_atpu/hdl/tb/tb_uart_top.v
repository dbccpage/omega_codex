// Serial-level tests of atpu_uart_top:
//   1. the first NF frames: verdict = Rust, TAG echoed, CRC = request CRC;
//   2. a truncated request and a request cut mid-word -> 0x33, then recovery;
//   3. N above MAX_FRAME_WORDS -> 0x30 at once, rest discarded, then recovery;
//   4. N = 0 -> 0x31;
//   5. a FIFO overrun (slow primality test at a fast simulation baud rate)
//      -> 0x32, then the next request is answered normally;
//   6. a second request sent before the first is answered -> the first reply
//      is still right, the intruder is discarded, then recovery.
// Recovery never uses a reset. Every reply CRC is also written to
// build/uart_crc.log, which check_uart_crc.py compares with zlib.crc32.
`timescale 1ns/1ps
`default_nettype none
module tb_uart_top;
    parameter integer MAX_CYCLES = 100000000;
    // Bound stalled input, UART reception and demo waits as well as verdicts.
    initial begin
        repeat (MAX_CYCLES) @(posedge clk);
        $fatal(1, "simulation watchdog expired");
    end
`include "counts.vh"
    localparam integer CPB     = 8;        // clocks per bit, fast for simulation
    localparam integer TIMEOUT = 150_000;  // above the checker's longest compute
    localparam integer NF      = 40;
    reg         clk = 1'b0;
    reg         rx  = 1'b1;
    wire        tx;
    wire        la, lr, ls, lb;
    reg  [35:0] frames   [0:NWORDS-1];
    reg  [39:0] expected [0:NFRAMES-1];
    integer     start_of [0:NFRAMES-1];
    integer     len_of   [0:NFRAMES-1];
    atpu_uart_top #(.CLKS_PER_BIT(CPB), .TIMEOUT_CLKS(TIMEOUT)) dut (.clk(clk), .rx(rx),
        .tx(tx), .led_accept(la), .led_reject(lr), .led_stop(ls), .led_busy(lb));
    always #5 clk = ~clk;
    initial begin #100_000_000; $display("FAIL: global timeout (100 ms simulated)"); $fatal(1); end

    reg [31:0] crc;
    function [31:0] crc_byte(input [31:0] c, input [7:0] b);
        integer k;
        reg [31:0] x;
        begin
            x = c ^ {24'd0, b};
            for (k = 0; k < 8; k = k + 1) x = x[0] ? ((x >> 1) ^ 32'hEDB8_8320) : (x >> 1);
            crc_byte = x;
        end
    endfunction

    task send_byte(input [7:0] b);
        integer i;
        begin
            crc = crc_byte(crc, b);
            rx = 1'b0; repeat (CPB) @(posedge clk);
            for (i = 0; i < 8; i = i + 1) begin rx = b[i]; repeat (CPB) @(posedge clk); end
            rx = 1'b1; repeat (CPB) @(posedge clk);
        end
    endtask
    task send_word(input [31:0] w);
        begin send_byte(w[7:0]); send_byte(w[15:8]); send_byte(w[23:16]); send_byte(w[31:24]); end
    endtask
    // Send a request: N, TAG, then `words` of frame f (words may be < N).
    task send_req(input [31:0] n, input [31:0] t, input integer f, input integer words);
        integer i;
        begin
            crc = 32'hFFFF_FFFF;
            send_word(n); send_word(t);
            for (i = 0; i < words; i = i + 1) send_word(frames[start_of[f] + i][31:0]);
        end
    endtask

    reg [7:0] r [0:13];
    task recv_reply;
        integer i, j;
        begin
            for (j = 0; j < 14; j = j + 1) begin
                @(negedge tx);
                repeat (CPB + CPB / 2) @(posedge clk);
                for (i = 0; i < 8; i = i + 1) begin r[j][i] = tx; repeat (CPB) @(posedge clk); end
            end
        end
    endtask
    wire [7:0]  r_code = r[1];
    wire [15:0] r_a    = {r[3], r[2]};
    wire [15:0] r_b    = {r[5], r[4]};
    wire [31:0] r_tag  = {r[9], r[8], r[7], r[6]};
    wire [31:0] r_crc  = {r[13], r[12], r[11], r[10]};

    integer fails, k, fi, logf;
    task expect_reply(input [255:0] what, input [7:0] code, input [31:0] t, input check_crc);
        begin
            if (r[0] !== 8'h56 || r_code !== code || r_tag !== t || (check_crc && r_crc !== ~crc)) begin
                fails = fails + 1;
                $display("FAIL %0s: got %02x code=%02x tag=%0d crc=%08x, want code=%02x tag=%0d crc=%08x",
                         what, r[0], r_code, r_tag, r_crc, code, t, ~crc);
            end else $display("ok   %0s: code %02x", what, r_code);
        end
    endtask
    task normal(input integer f, input [31:0] t);
        begin
            fork
                send_req(len_of[f], t, f, len_of[f]);
                recv_reply;
            join
            if (r[0] !== 8'h56 || {r_code, r_a, r_b} !== expected[f] || r_tag !== t || r_crc !== ~crc) begin
                fails = fails + 1;
                $display("FAIL frame %0d: got %02x:%0d:%0d tag=%0d crc=%08x want %010x tag=%0d crc=%08x",
                         f, r_code, r_a, r_b, r_tag, r_crc, expected[f], t, ~crc);
            end
            $fdisplay(logf, "%0d %0d %08x", f, t, r_crc);
        end
    endtask

    initial begin
        $readmemh("frames.hex", frames);
        $readmemh("expected.hex", expected);
        k = 0;
        for (fi = 0; fi < NFRAMES; fi = fi + 1) begin
            start_of[fi] = k;
            while (!frames[k][32]) k = k + 1;
            k = k + 1;
            len_of[fi] = k - start_of[fi];
        end
        logf = $fopen("../build/uart_crc.log", "w");
        fails = 0;
        repeat (300) @(posedge clk);

        for (fi = 0; fi < NF; fi = fi + 1) normal(fi, 32'd1000 + fi);
        $display("ok   %0d normal requests", NF);

        // 2. Truncated: half the words, then silence.
        fork send_req(len_of[0], 32'd2001, 0, len_of[0] / 2); recv_reply; join
        expect_reply("truncated request", 8'h33, 32'd2001, 1);
        normal(1, 32'd2002);
        // Cut mid-word: two words and two bytes.
        fork
            begin send_req(len_of[0], 32'd2003, 0, 2); send_byte(8'h01); send_byte(8'h00); end
            recv_reply;
        join
        expect_reply("request cut mid-word", 8'h33, 32'd2003, 1);
        normal(2, 32'd2004);

        // 3. Oversized N: answered at once, the following bytes discarded.
        fork
            begin
                send_req(32'd100000, 32'd3001, 0, 0);
                for (k = 0; k < 40; k = k + 1) send_byte(8'hA5);
            end
            recv_reply;
        join
        expect_reply("oversized N", 8'h30, 32'd3001, 0);
        repeat (TIMEOUT + 1000) @(posedge clk);
        normal(3, 32'd3002);

        // 4. N = 0.
        fork send_req(32'd0, 32'd4001, 0, 0); recv_reply; join
        expect_reply("N = 0", 8'h31, 32'd4001, 1);
        normal(4, 32'd4002);

        // 5. Overrun at the simulation baud rate, then a normal request.
        fork send_req(len_of[IDX_SLOW_PRIME], 32'd5001, IDX_SLOW_PRIME, len_of[IDX_SLOW_PRIME]);
             recv_reply; join
        expect_reply("FIFO overrun", 8'h32, 32'd5001, 0);
        normal(5, 32'd5002);

        // 6. A second request before the first reply: first answered, intruder dropped.
        fork
            begin
                send_req(len_of[6], 32'd6001, 6, len_of[6]);
                send_req(len_of[7], 32'd6002, 7, len_of[7]);
            end
            recv_reply;
        join
        if ({r_code, r_a, r_b} !== expected[6] || r_tag !== 32'd6001) begin
            fails = fails + 1; $display("FAIL first of two requests: %02x tag=%0d", r_code, r_tag);
        end else $display("ok   first of two requests answered, tag %0d", r_tag);
        repeat (TIMEOUT + 1000) @(posedge clk);
        normal(8, 32'd6003);

        $fclose(logf);
        $display("uart: mismatches=%0d", fails);
        if (fails != 0) $fatal(1);
        $display("PASS: serial verdicts, tags, CRCs and recovery");
        $finish;
    end
endmodule
`default_nettype wire
