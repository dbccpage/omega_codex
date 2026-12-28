// 8N1 UART receiver and transmitter, plain and synthesizable.
// CLKS_PER_BIT = clock frequency / baud rate (12 MHz / 115200 -> 104).
`timescale 1ns/1ps
`default_nettype none
module atpu_uart_rx #(parameter integer CLKS_PER_BIT = 104) (
    input  wire       clk,
    input  wire       rst,
    input  wire       rx,
    output reg        valid,
    output reg  [7:0] data
);
    localparam integer HALF = CLKS_PER_BIT / 2 - 1;
    localparam integer FULL = CLKS_PER_BIT - 1;
    reg [1:0]  sync;
    reg [15:0] tick;
    reg [3:0]  bitn;
    reg [1:0]  st;              // 0 idle, 1 start, 2 data, 3 stop
    wire       r = sync[1];
    always @(posedge clk) begin
        valid <= 1'b0;
        sync  <= {sync[0], rx};
        if (rst) begin
            st <= 2'd0; tick <= 16'd0; bitn <= 4'd0; sync <= 2'b11; data <= 8'd0;
        end else case (st)
            2'd0: if (!r) begin st <= 2'd1; tick <= 16'd0; end
            2'd1: if (tick == HALF[15:0]) begin
                      // Middle of the start bit: still low, or it was a glitch.
                      tick <= 16'd0;
                      if (!r) begin st <= 2'd2; bitn <= 4'd0; end else st <= 2'd0;
                  end else tick <= tick + 16'd1;
            2'd2: if (tick == FULL[15:0]) begin
                      tick <= 16'd0;
                      data <= {r, data[7:1]};
                      if (bitn == 4'd7) st <= 2'd3; else bitn <= bitn + 4'd1;
                  end else tick <= tick + 16'd1;
            2'd3: if (tick == FULL[15:0]) begin
                      tick <= 16'd0;
                      st <= 2'd0;
                      if (r) valid <= 1'b1;   // a missing stop bit drops the byte
                  end else tick <= tick + 16'd1;
        endcase
    end
endmodule

module atpu_uart_tx #(parameter integer CLKS_PER_BIT = 104) (
    input  wire       clk,
    input  wire       rst,
    input  wire       start,
    input  wire [7:0] data,
    output reg        tx,
    output wire       busy
);
    localparam integer FULL = CLKS_PER_BIT - 1;
    reg [9:0]  shift;
    reg [3:0]  left;
    reg [15:0] tick;
    assign busy = (left != 4'd0);
    always @(posedge clk) begin
        if (rst) begin
            tx <= 1'b1; left <= 4'd0; tick <= 16'd0; shift <= 10'h3FF;
        end else if (!busy) begin
            tx <= 1'b1;
            if (start) begin
                shift <= {1'b1, data, 1'b0};
                left  <= 4'd10;
                tick  <= 16'd0;
            end
        end else begin
            tx <= shift[0];
            if (tick == FULL[15:0]) begin
                tick  <= 16'd0;
                shift <= {1'b1, shift[9:1]};
                left  <= left - 4'd1;
            end else tick <= tick + 16'd1;
        end
    end
endmodule
`default_nettype wire
