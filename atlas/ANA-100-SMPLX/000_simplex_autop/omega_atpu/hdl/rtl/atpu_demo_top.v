// atpu_demo_top: breadboard demo with no PC attached.
//
// Four frames from the Rust generator sit in block RAM (demo_frames.hex), with
// the Rust checker's verdict for each (demo_expected.hex):
//   0  RP^2 boundary d2 mod 3, valid certificate        -> ACCEPT, rank 10
//   1  RP^2 boundary d2 mod 2, valid certificate        -> ACCEPT, rank 9
//      (the rank drop at p = 2 is the Z/2 torsion of H_1(RP^2))
//   2  the mod-2 certificate with one kernel entry bumped -> REJECT
//   3  sphere d1 mod 65537 (prime, but above the hw limit) -> STOP (budget)
// Each button press streams the next frame into the checker.
// LEDs: accept, reject, stop, match (hw verdict equals the Rust verdict), busy.
`timescale 1ns/1ps
`default_nettype none
module atpu_demo_top #(parameter integer DEBOUNCE_BITS = 18) (
    input  wire       clk,
    input  wire       btn_n,        // active low
    output reg        led_accept,
    output reg        led_reject,
    output reg        led_stop,
    output reg        led_match,
    output wire       led_busy,
    output reg  [1:0] frame_shown   // which demo frame the LEDs describe
);
`include "counts.vh"
    reg [7:0] por = 8'd0;
    wire rst = ~por[7];
    always @(posedge clk) if (!por[7]) por <= por + 8'd1;

    reg [35:0] rom [0:DEMO_NWORDS-1];   // bit 32 = last word of a frame
    reg [39:0] exp_rom [0:DEMO_NFRAMES-1];
    initial begin
        $readmemh("demo_frames.hex", rom);
        $readmemh("demo_expected.hex", exp_rom);
    end

    // Debounce: the input must hold a new level for 2^DEBOUNCE_BITS clocks.
    reg [1:0] bsync = 2'b11;
    reg       bstate = 1'b1;
    reg [DEBOUNCE_BITS-1:0] bcnt = 0;
    reg       press;
    always @(posedge clk) begin
        bsync <= {bsync[0], btn_n};
        press <= 1'b0;
        if (bsync[1] == bstate) bcnt <= 0;
        else begin
            bcnt <= bcnt + 1'b1;
            if (&bcnt) begin
                bstate <= bsync[1];
                if (!bsync[1]) press <= 1'b1;
            end
        end
    end

    // ROM player: 2 clocks per word (address, then hold until taken).
    reg  [10:0] addr;
    reg  [35:0] q;
    reg  [1:0]  pst;            // 0 idle, 1 read, 2 hold
    reg  [1:0]  frame;
    wire        s_ready;
    always @(posedge clk) q <= rom[addr];
    always @(posedge clk) begin
        if (rst) begin
            pst <= 2'd0; addr <= 11'd0;
        end else case (pst)
            2'd0: if (press) pst <= 2'd1;
            2'd1: pst <= 2'd2;
            2'd2: if (s_ready) begin
                if (q[32]) begin
                    pst  <= 2'd0;
                    addr <= (addr + 11'd1 == DEMO_NWORDS[10:0]) ? 11'd0 : addr + 11'd1;
                end else begin
                    addr <= addr + 11'd1;
                    pst  <= 2'd1;
                end
            end
            default: pst <= 2'd0;
        endcase
    end

    wire        v_valid;
    wire [7:0]  v_code;
    wire [15:0] v_a, v_b;
    atpu_rank_check u_chk (
        .clk(clk), .rst(rst), .s_valid(pst == 2'd2), .s_data(q[31:0]),
        .s_last(q[32]), .s_ready(s_ready), .v_valid(v_valid),
        .v_code(v_code), .v_a(v_a), .v_b(v_b));
    assign led_busy = (pst != 2'd0) || !s_ready;

    always @(posedge clk) begin
        if (rst) begin
            led_accept <= 1'b0; led_reject <= 1'b0; led_stop <= 1'b0;
            led_match <= 1'b0; frame_shown <= 2'd0; frame <= 2'd0;
        end else if (v_valid) begin
            led_accept  <= (v_code == 8'h01);
            led_reject  <= (v_code >= 8'h10 && v_code < 8'h30);
            led_stop    <= (v_code >= 8'h30);
            led_match   <= ({v_code, v_a, v_b} == exp_rom[frame]);
            frame_shown <= frame;
            frame       <= (frame + 2'd1 == DEMO_NFRAMES[1:0]) ? 2'd0 : frame + 2'd1;
        end
    end
endmodule
`default_nettype wire
