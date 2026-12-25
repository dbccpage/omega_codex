// Replays every frame from the Rust generator through atpu_rank_check and
// compares each verdict with the Rust checker's (expected.hex). s_valid is
// gated by an LFSR so the stream has random gaps. Exits non-zero on any
// mismatch, or if a frame never produces a verdict.
`timescale 1ns/1ps
`default_nettype none
module tb_rank_check;
    parameter integer MAX_CYCLES = 100000000;
    // Bound stalled input, UART reception and demo waits as well as verdicts.
    initial begin
        repeat (MAX_CYCLES) @(posedge clk);
        $fatal(1, "simulation watchdog expired");
    end
`include "counts.vh"
`ifdef DEMO_VECTORS
    // The 4-frame demo set: small enough to paste into a browser simulator.
    localparam integer NF = DEMO_NFRAMES, NW = DEMO_NWORDS;
`else
    localparam integer NF = NFRAMES, NW = NWORDS;
`endif
    reg         clk = 1'b0;
    reg         rst = 1'b1;
    reg  [35:0] frames   [0:NW-1];
    reg  [39:0] expected [0:NF-1];
    reg         s_valid;
    reg  [31:0] s_data;
    reg         s_last;
    wire        s_ready;
    wire        v_valid;
    wire [7:0]  v_code;
    wire [15:0] v_a, v_b;

    atpu_rank_check dut (.clk(clk), .rst(rst), .s_valid(s_valid), .s_data(s_data),
                         .s_last(s_last), .s_ready(s_ready), .v_valid(v_valid),
                         .v_code(v_code), .v_a(v_a), .v_b(v_b));

    always #5 clk = ~clk;

    integer wi, fi, fails, waited, accepts;
    integer counts [0:255];
    reg [15:0] lfsr;
    reg        hs;
    reg [63:0] cycles;
    integer k;

    always @(posedge clk) cycles <= rst ? 64'd0 : cycles + 64'd1;

    initial begin
`ifdef DEMO_VECTORS
        $readmemh("demo_frames.hex", frames);
        $readmemh("demo_expected.hex", expected);
`else
        $readmemh("frames.hex", frames);
        $readmemh("expected.hex", expected);
`endif
        for (k = 0; k < 256; k = k + 1) counts[k] = 0;
        s_valid = 1'b0; s_data = 32'd0; s_last = 1'b0;
        lfsr = 16'hACE1;
        wi = 0; fails = 0; accepts = 0;
        repeat (4) @(posedge clk);
        rst = 1'b0;
        for (fi = 0; fi < NF; fi = fi + 1) begin
            // Feed one frame, honouring s_ready, with random idle cycles.
            begin : feed
                forever begin
                    lfsr = {lfsr[14:0], lfsr[15] ^ lfsr[13] ^ lfsr[12] ^ lfsr[10]};
                    s_valid = (lfsr[1:0] != 2'b00);
                    s_data  = frames[wi][31:0];
                    s_last  = frames[wi][32];
                    // s_ready only changes at a clock edge, so this is the
                    // handshake the DUT sees at the next edge.
                    hs = s_valid && s_ready;
                    @(posedge clk);
                    #1;
                    if (hs) begin
                        wi = wi + 1;
                        if (frames[wi-1][32]) disable feed;
                    end
                    if (v_valid) begin
                        $display("FAIL frame %0d: verdict before its last word", fi);
                        $fatal(1);
                    end
                end
            end
            s_valid = 1'b0; s_last = 1'b0;
            waited = 0;
            while (!v_valid && waited < 200000) begin
                @(posedge clk); #1;
                waited = waited + 1;
            end
            if (!v_valid) begin
                $display("FAIL frame %0d: no verdict", fi);
                $fatal(1);
            end
            counts[v_code] = counts[v_code] + 1;
            if (v_code == 8'h01) accepts = accepts + 1;
            if ({v_code, v_a, v_b} !== expected[fi]) begin
                fails = fails + 1;
                $display("MISMATCH frame %0d: hw %02x:%0d:%0d rust/envelope %02x:%0d:%0d",
                         fi, v_code, v_a, v_b, expected[fi][39:32], expected[fi][31:16],
                         expected[fi][15:0]);
            end
        end
        if (wi != NW) begin
            $display("FAIL: consumed %0d of %0d words", wi, NW);
            $fatal(1);
        end
        for (k = 0; k < 256; k = k + 1)
            if (counts[k] != 0) $display("  code %02x: %0d frames", k[7:0], counts[k]);
        $display("frames=%0d words=%0d accepts=%0d mismatches=%0d cycles=%0d",
                 NF, NW, accepts, fails, cycles);
        if (fails != 0) $fatal(1);
        $display("PASS: every verdict equals the Rust checker's (within the declared hw envelope)");
        $finish;
    end
endmodule
`default_nettype wire
