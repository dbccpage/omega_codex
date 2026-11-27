# ATPU rank-certificate checker: vectors, simulation, lint, iCEBreaker build.
# Needs: cargo (for vectors), iverilog, verilator, yosys, nextpnr-ice40, icepack.
# On Windows run it under WSL2 Ubuntu (apt install iverilog verilator yosys
# nextpnr-ice40 fpga-icestorm) or use the OSS CAD Suite release bundle.

RTL   = rtl/atpu_modred.v rtl/atpu_rank_check.v
UART  = rtl/atpu_uart.v rtl/atpu_uart_top.v
DEMO  = rtl/atpu_demo_top.v
BOARD = boards/icebreaker
CELLS ?= $(shell dirname $$(which yosys))/../share/yosys/ice40/cells_sim.v

.PHONY: all check vectors check-vectors test-host test-rust sim sim-uart sim-demo sim-gate lint mutants bit-demo bit-uart prog-demo prog-uart

all: vectors test-host lint sim sim-uart sim-demo bit-demo bit-uart

# The local gate: Rust tests (vectors pinned), host tests, lint, RTL simulations, serial
# CRCs against zlib, and the mutation check. sim-gate (about 20 min) and the
# bitstreams run separately. This project does not use hosted CI; a pass here
# is a local receipt.
check: test-rust test-host lint sim sim-uart sim-demo mutants

test-rust:
	cargo test -j 1 --release -p omega_atpu --test atpu_hdl_vectors_pin

vectors:
	cargo run -j 1 --release -p omega_atpu --bin atpu_hdl_vectors -- --out $(CURDIR)/vectors

check-vectors:
	cargo run -j 1 --release -p omega_atpu --bin atpu_hdl_vectors -- --check $(CURDIR)/vectors

test-host:
	python3 -m unittest discover -s host -p 'test_atpu_send.py'

build:
	mkdir -p build

lint:
	verilator --lint-only -Wall -Wno-DECLFILENAME -Ivectors $(RTL) --top-module atpu_rank_check
	verilator --lint-only -Wall -Wno-DECLFILENAME -Wno-UNUSEDSIGNAL -Ivectors $(RTL) $(UART) --top-module atpu_uart_top

sim: build
	iverilog -g2005 -Ivectors -o build/tb_rank_check $(RTL) tb/tb_rank_check.v
	cd vectors && vvp -n ../build/tb_rank_check

sim-uart: build
	iverilog -g2005 -Ivectors -o build/tb_uart $(RTL) $(UART) tb/tb_uart_top.v
	cd vectors && vvp -n ../build/tb_uart
	python3 host/atpu_send.py --check-sim-log build/uart_crc.log

sim-demo: build
	iverilog -g2005 -Ivectors -o build/tb_demo $(RTL) $(DEMO) tb/tb_demo_top.v
	cd vectors && vvp -n ../build/tb_demo

mutants: build
	bash tb/mutants.sh

# Simulate the synthesized iCE40 netlist (cells, not RTL) on every vector.
sim-gate: build
	yosys -q -p "read_verilog $(RTL); synth_ice40 -dsp -top atpu_rank_check; write_verilog -noattr build/atpu_rank_check_netlist.v"
	iverilog -g2012 -Ivectors -o build/tb_gate build/atpu_rank_check_netlist.v $(CELLS) tb/tb_rank_check.v
	cd vectors && vvp -n ../build/tb_gate

build/icebreaker_%.json: build $(RTL) $(UART) $(DEMO) $(BOARD)/icebreaker_%.v
	cd vectors && yosys -q -l ../build/yosys_$*.log -p "read_verilog -I . $(addprefix ../,$(RTL) $(if $(filter demo,$*),$(DEMO),$(UART))) ../$(BOARD)/icebreaker_$*.v; synth_ice40 -dsp -top icebreaker_$* -json ../$@"

build/icebreaker_%.bin: build/icebreaker_%.json $(BOARD)/icebreaker.pcf
	nextpnr-ice40 --up5k --package sg48 --json $< --pcf $(BOARD)/icebreaker.pcf --asc build/icebreaker_$*.asc --freq 12 --seed 1 --log build/pnr_$*.log
	icepack build/icebreaker_$*.asc $@

bit-demo: build/icebreaker_demo.bin
bit-uart: build/icebreaker_uart.bin

# Writes the board's flash. Run only with the board plugged in.
prog-demo: build/icebreaker_demo.bin
	iceprog $<
prog-uart: build/icebreaker_uart.bin
	iceprog $<
