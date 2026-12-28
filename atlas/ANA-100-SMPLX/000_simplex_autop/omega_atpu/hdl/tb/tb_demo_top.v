// Presses the demo button 5 times and checks that every verdict matches the
// Rust verdict stored next to the frame (led_match), and that the LEDs follow
// accept, accept, reject, stop, then wrap to accept.
`timescale 1ns/1ps
`default_nettype none
module tb_demo_top;
    parameter integer MAX_CYCLES = 100000000;
    // Bound stalled input, UART reception and demo waits as well as verdicts.
    initial begin
        repeat (MAX_CYCLES) @(posedge clk);
        $fatal(1, "simulation watchdog expired");
    end
    reg clk = 1'b0, btn_n = 1'b1;
    wire la, lr, ls, lm, lb;
    wire [1:0] fs;
    atpu_demo_top #(.DEBOUNCE_BITS(4)) dut (.clk(clk), .btn_n(btn_n), .led_accept(la),
        .led_reject(lr), .led_stop(ls), .led_match(lm), .led_busy(lb), .frame_shown(fs));
    always #5 clk = ~clk;
    reg [2:0] want [0:4];
    integer k, fails;
    initial begin
        want[0] = 3'b100; want[1] = 3'b100; want[2] = 3'b010; want[3] = 3'b001; want[4] = 3'b100;
        fails = 0;
        repeat (300) @(posedge clk);
        for (k = 0; k < 5; k = k + 1) begin
            btn_n = 1'b0; repeat (40) @(posedge clk);
            btn_n = 1'b1; repeat (40) @(posedge clk);
            wait (!lb); repeat (5) @(posedge clk);
            $display("press %0d: frame %0d accept=%b reject=%b stop=%b match=%b", k, fs, la, lr, ls, lm);
            if ({la, lr, ls} != want[k] || !lm) fails = fails + 1;
        end
        if (fails != 0) $fatal(1);
        $display("PASS: demo top");
        $finish;
    end
endmodule
`default_nettype wire
