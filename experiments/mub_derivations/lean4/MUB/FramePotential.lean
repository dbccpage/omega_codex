import Std

/-!
Arithmetic for one order-2 frame-potential comparison in dimension six.

The Rust census in `code/rust/math/mub/frame_potential.rs` evaluates the
identity basis, the Fourier basis, its quadratic chirp, and Tao's matrix.
It reports total 45, ideal 36, and defect 9, and it keeps the nonexistence
flag false. These counts do not prove that no mutually unbiased quartet exists.
-/
namespace MUB.FramePotential

theorem ideal_order_two_potential : (4 * (6 + 4 - 1) : Nat) = 36 := by decide

theorem ensemble_defect : (45 - 36 : Nat) = 9 := by decide

theorem candidate_exceeds_welch_bound : 45 * (6 * 7) > 2 * 24 * 24 := by decide

end MUB.FramePotential
