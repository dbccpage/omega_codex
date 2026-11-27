// iCEBreaker wrapper for atpu_uart_top: 115200 baud 8N1 on the FTDI's second
// port. host/atpu_send.py streams the Rust frames and compares the replies.
`default_nettype none
module icebreaker_uart (
    input  wire CLK,
    input  wire RX,
    output wire TX,
    output wire LEDR_N, LEDG_N,
    output wire P1A1, P1A2, P1A3, P1A4
);
    wire acc, rej, stp, bsy;
    atpu_uart_top #(.CLKS_PER_BIT(104)) u_top (.clk(CLK), .rx(RX), .tx(TX),
        .led_accept(acc), .led_reject(rej), .led_stop(stp), .led_busy(bsy));
    assign {P1A1, P1A2, P1A3, P1A4} = {acc, rej, stp, bsy};
    assign LEDG_N = ~acc;
    assign LEDR_N = ~(rej | stp);
endmodule
`default_nettype wire
