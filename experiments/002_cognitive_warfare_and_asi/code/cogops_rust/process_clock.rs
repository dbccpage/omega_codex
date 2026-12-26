//! CPU time charged to the current process.

use std::io;

#[cfg(unix)]
pub(crate) fn cpu_ns() -> io::Result<u64> {
    let mut time = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // The native clock writes into a valid, live timespec.
    if unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut time) } != 0 {
        return Err(io::Error::last_os_error());
    }
    u64::try_from(time.tv_sec)
        .ok()
        .and_then(|seconds| seconds.checked_mul(1_000_000_000))
        .zip(u64::try_from(time.tv_nsec).ok())
        .and_then(|(seconds, nanos)| seconds.checked_add(nanos))
        .ok_or_else(|| io::Error::other("process CPU clock was out of range"))
}

#[cfg(windows)]
pub(crate) fn cpu_ns() -> io::Result<u64> {
    use windows_sys::Win32::{
        Foundation::FILETIME,
        System::Threading::{GetCurrentProcess, GetProcessTimes},
    };
    let [mut creation, mut exit, mut kernel, mut user] = [FILETIME::default(); 4];
    // The current-process pseudo-handle needs no release. All four output pointers are live.
    let checked = unsafe {
        GetProcessTimes(
            GetCurrentProcess(),
            &mut creation,
            &mut exit,
            &mut kernel,
            &mut user,
        )
    };
    if checked == 0 {
        return Err(io::Error::last_os_error());
    }
    let ticks =
        |clock: FILETIME| (u64::from(clock.dwHighDateTime) << 32) | u64::from(clock.dwLowDateTime);
    ticks(kernel)
        .checked_add(ticks(user))
        .and_then(|total| total.checked_mul(100))
        .ok_or_else(|| io::Error::other("process CPU clock was out of range"))
}

#[cfg(not(any(unix, windows)))]
pub(crate) fn cpu_ns() -> io::Result<u64> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "process CPU clock is unavailable",
    ))
}
