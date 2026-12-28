#![no_std]
#![no_main]
use hal::gpio::{DynPinId, FunctionSioInput, OutputEnableOverride, OutputOverride, Pin, PullNone};
use omega_atpu_c5_protocol::{self as wire, Io, Machine, Mode, Status};
use rp235x_hal as hal;
use usb_device::{class_prelude::*, prelude::*};
use usbd_serial::SerialPort;
include!(concat!(env!("OUT_DIR"), "/identity.rs"));

#[link_section = ".start_block"]
#[used]
pub static IMAGE_DEF: hal::block::ImageDef = hal::block::ImageDef::secure_exe();

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    cortex_m::peripheral::SCB::sys_reset()
}

// Keep SIO direction as input throughout. HAL function changes reset IO_CTRL
// overrides; changing to SIO output after Disable can briefly drive the pin.
// Explicit OUTOVER/OEOVER writes avoid any such function transition.
type DrivePin = Pin<DynPinId, FunctionSioInput, PullNone>;
struct BoardIo {
    // Exact order: GP2..GP6 = h01,h13,h32,h20,BENCH_H03; GP7..GP10 = u0..u3.
    outputs: [DrivePin; 9],
    timer: hal::Timer<hal::timer::CopyableTimer0>,
    mode: Option<Mode>,
}
impl Io for BoardIo {
    fn release(&mut self) {
        for pin in &mut self.outputs {
            pin.set_output_enable_override(OutputEnableOverride::Disable);
        }
        self.mode = None;
    }
    fn configure(&mut self, mode: Mode, outer: u8) -> Result<(), Status> {
        self.release();
        for (i, pin) in self.outputs.iter_mut().enumerate() {
            pin.set_output_override(if i < 4 && outer & (1 << i) != 0 {
                OutputOverride::AlwaysHigh
            } else {
                OutputOverride::AlwaysLow
            });
        }
        for (i, pin) in self.outputs.iter_mut().enumerate() {
            // GP6 stays electrically high impedance throughout manual mode.
            if wire::drive_enable(mode) & (1 << i) != 0 {
                pin.set_output_enable_override(OutputEnableOverride::Enable);
            }
        }
        self.mode = Some(mode);
        Ok(())
    }
    fn drive(&mut self, edges: u8, labels: u8) -> Result<(), Status> {
        if self.mode != Some(Mode::Bench) {
            return Err(Status::Mode);
        }
        let bits = (edges as u16) | ((labels as u16) << 5);
        for (i, pin) in self.outputs.iter_mut().enumerate() {
            pin.set_output_override(if bits & (1 << i) != 0 {
                OutputOverride::AlwaysHigh
            } else {
                OutputOverride::AlwaysLow
            });
        }
        Ok(())
    }
    fn sample(&mut self) -> Result<u8, Status> {
        if self.mode.is_none() {
            return Err(Status::State);
        }
        // One bank read captures GP11..GP18: r01,r13,r32,r20,r03,sL,sR,sO.
        Ok(((hal::sio::Sio::read_bank0() >> 11) & 255) as u8)
    }
    fn delay_us(&mut self, us: u32) {
        let start = self.now_us();
        while self.now_us() - start < u64::from(us) {
            core::hint::spin_loop();
        }
    }
    fn now_us(&self) -> u64 {
        self.timer.get_counter().ticks()
    }
}

#[hal::entry]
fn main() -> ! {
    let mut p = hal::pac::Peripherals::take().unwrap();
    let mut watchdog = hal::Watchdog::new(p.WATCHDOG);
    let clocks = hal::clocks::init_clocks_and_plls(
        12_000_000,
        p.XOSC,
        p.CLOCKS,
        p.PLL_SYS,
        p.PLL_USB,
        &mut p.RESETS,
        &mut watchdog,
    )
    .unwrap();
    let timer = hal::Timer::new_timer0(p.TIMER0, &mut p.RESETS, &clocks);
    let sio = hal::sio::Sio::new(p.SIO);
    let pins = hal::gpio::Pins::new(p.IO_BANK0, p.PADS_BANK0, sio.gpio_bank0, &mut p.RESETS);
    // Configure all sampled signals as inputs before enabling any driver.
    let _inputs = [
        pins.gpio11.into_floating_input().into_dyn_pin(),
        pins.gpio12.into_floating_input().into_dyn_pin(),
        pins.gpio13.into_floating_input().into_dyn_pin(),
        pins.gpio14.into_floating_input().into_dyn_pin(),
        pins.gpio15.into_floating_input().into_dyn_pin(),
        pins.gpio16.into_floating_input().into_dyn_pin(),
        pins.gpio17.into_floating_input().into_dyn_pin(),
        pins.gpio18.into_floating_input().into_dyn_pin(),
    ];
    macro_rules! disabled {
        ($p:expr) => {{
            let mut p = $p.into_floating_input();
            p.set_output_enable_override(OutputEnableOverride::Disable);
            p.set_output_override(OutputOverride::AlwaysLow);
            p.into_dyn_pin()
        }};
    }
    let outputs = [
        disabled!(pins.gpio2),
        disabled!(pins.gpio3),
        disabled!(pins.gpio4),
        disabled!(pins.gpio5),
        disabled!(pins.gpio6),
        disabled!(pins.gpio7),
        disabled!(pins.gpio8),
        disabled!(pins.gpio9),
        disabled!(pins.gpio10),
    ];
    let mut io = BoardIo {
        outputs,
        timer,
        mode: None,
    };
    let bus = UsbBusAllocator::new(hal::usb::UsbBus::new(
        p.USB,
        p.USB_DPRAM,
        clocks.usb_clock,
        true,
        &mut p.RESETS,
    ));
    let mut serial = SerialPort::new(&bus);
    // Development-only IDs, following the upstream HAL example. Not a registered product VID/PID.
    let mut usb = UsbDeviceBuilder::new(&bus, UsbVidPid(0x16c0, 0x27dd))
        .strings(&[StringDescriptors::default()
            .manufacturer("Omega C5 prototype")
            .product("C5 S4 experimental serial")
            .serial_number("C5-S4-DEV")])
        .unwrap()
        .max_packet_size_0(64)
        .unwrap()
        .device_class(2)
        .build();
    let mut machine = Machine::new(FINGERPRINT);
    let mut rx = wire::Receiver::new();
    let mut tx = [0u8; wire::FRAME_BYTES];
    let mut sent = wire::FRAME_BYTES;
    let mut last = io.now_us();
    loop {
        usb.poll(&mut [&mut serial]);
        let now = io.now_us();
        if usb.state() != UsbDeviceState::Configured
            || !serial.dtr()
            || now - last > 2_000_000
            || rx.expired(now)
        {
            machine.reset(&mut io);
            rx.clear();
            sent = wire::FRAME_BYTES;
            last = now;
        }
        if usb.state() != UsbDeviceState::Configured || !serial.dtr() {
            continue;
        }
        if sent < wire::FRAME_BYTES {
            match serial.write(&tx[sent..]) {
                Ok(n) => {
                    sent += n;
                }
                Err(UsbError::WouldBlock) => {}
                Err(_) => {
                    machine.reset(&mut io);
                    sent = wire::FRAME_BYTES;
                    rx.clear();
                }
            }
            continue;
        }
        let mut packet = [0u8; 64];
        match serial.read(&mut packet) {
            Ok(n) if n > 0 => {
                last = now;
                for &b in &packet[..n] {
                    if let Some(frame) = rx.push(b, now) {
                        match frame {
                            Ok(q) => {
                                tx = machine.handle(q, &mut io).encode().unwrap();
                                sent = 0;
                            }
                            Err(_) => machine.reset(&mut io),
                        }
                    }
                }
            }
            Err(UsbError::WouldBlock) | Ok(_) => {}
            Err(_) => {
                machine.reset(&mut io);
                rx.clear();
                sent = wire::FRAME_BYTES;
            }
        }
    }
}
