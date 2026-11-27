// atpu_modred: r = x mod m, exact, one bit per clock (restoring division).
//
// x < 2^40, 2 <= m < 2^16. Invariant: acc < m before each step, so
// t = 2*acc + bit < 2*m and one conditional subtract restores acc < m.
// Latency: 40 clocks from start to done. No floats, no rounding.
// AuthorityEffect: None. Part of the ATPU certificate checker proposal.
`timescale 1ns/1ps
`default_nettype none
module atpu_modred (
    input  wire        clk,
    input  wire        rst,
    input  wire        start,
    input  wire [39:0] x,
    input  wire [15:0] m,
    output reg         busy,
    output reg         done,
    output reg  [15:0] r
);
    reg [39:0] sh;
    reg [15:0] acc;
    reg [15:0] mm;
    reg [5:0]  cnt;

    wire [16:0] t    = {acc, sh[39]};
    wire        ge   = (t >= {1'b0, mm});
    // When ge, t - m < m < 2^16, so the low 16 bits are the whole difference.
    wire [15:0] tsub = t[15:0] - mm;
    wire [15:0] nxt  = ge ? tsub : t[15:0];

    always @(posedge clk) begin
        done <= 1'b0;
        if (rst) begin
            busy <= 1'b0;
            acc  <= 16'd0;
            sh   <= 40'd0;
            mm   <= 16'd0;
            cnt  <= 6'd0;
            r    <= 16'd0;
        end else if (start && !busy) begin
            sh   <= x;
            mm   <= m;
            acc  <= 16'd0;
            cnt  <= 6'd40;
            busy <= 1'b1;
        end else if (busy) begin
            acc <= nxt;
            sh  <= {sh[38:0], 1'b0};
            cnt <= cnt - 6'd1;
            if (cnt == 6'd1) begin
                busy <= 1'b0;
                done <= 1'b1;
                r    <= nxt;
            end
        end
    end
endmodule
`default_nettype wire
