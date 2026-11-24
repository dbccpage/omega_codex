// iCEBreaker wrapper for atpu_demo_top. Press the on-board button, or a
// breadboard button from P1A7 to GND (internal pull-up enabled here).
//   breadboard LEDs (P1A1..P1A4, each through 330 ohm to GND):
//     P1A1 green  = ACCEPT
//     P1A2 red    = REJECT (certificate rejected or modulus refused)
//     P1A3 yellow = STOP   (hardware budget or malformed: no verdict)
//     P1A4 blue   = busy
//   on-board green = the hardware verdict equals the Rust verdict; red = it does not.
//   break-off PMOD LED1..LED5 mirror accept, reject, stop, match, busy.
`default_nettype none
module icebreaker_demo (
    input  wire CLK,
    input  wire BTN_N,
    inout  wire P1A7,
    output wire LEDR_N, LEDG_N,
    output wire LED1, LED2, LED3, LED4, LED5,
    output wire P1A1, P1A2, P1A3, P1A4
);
    wire ext_btn_n;
    SB_IO #(.PIN_TYPE(6'b0000_01), .PULLUP(1'b1)) u_btn (
        .PACKAGE_PIN(P1A7), .D_IN_0(ext_btn_n));
    wire acc, rej, stp, mat, bsy;
    wire [1:0] fs;
    reg  seen = 1'b0;
    always @(posedge CLK) if (acc | rej | stp) seen <= 1'b1;
    atpu_demo_top u_demo (.clk(CLK), .btn_n(BTN_N & ext_btn_n), .led_accept(acc),
        .led_reject(rej), .led_stop(stp), .led_match(mat), .led_busy(bsy), .frame_shown(fs));
    assign {P1A1, P1A2, P1A3, P1A4} = {acc, rej, stp, bsy};
    assign {LED1, LED2, LED3, LED4, LED5} = {acc, rej, stp, mat, bsy};
    assign LEDG_N = ~(seen & mat);
    assign LEDR_N = ~(seen & ~mat);
endmodule
`default_nettype wire
