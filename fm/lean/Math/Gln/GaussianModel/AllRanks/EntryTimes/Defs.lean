import Gln.GaussianModel.AllRanks.Chain.Defs
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.PositiveDefiniteBump

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Matrix Set Real
open scoped SchwartzMap RealInnerProductSpace

variable {n : ℕ} (c : Chain n) (N : Window)

def blur (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := (c.ball (.int 1) t).q'

def spread (t : ℝ) : ℝ := √(blur c t).trace

def cap (w τ : ℝ) : ℝ := τ - c.z * log⁺ (spread c τ / w)

variable {N} in
def Within (w : ℝ) (x y : N.Point n) : Prop := x.2 = y.2 ∧ ‖x.1 - y.1‖ ≤ w

variable {N} in
structure Moderate (R : ℝ) (B : AtomicBall n N) : Prop where
  radius : √B.q'.trace ≤ R
  length {j} (f : FramedBall n N j) : f.ball = B → ∀ a : f.Atom, a.1 ≠ 0 → R⁻¹ ≤ √(f.quad (f.coord a) + ‖(f.addr a).1‖ ^ 2)

structure Atoms where
  carrier : Type
  [group : AddCommGroup carrier]
  addr : carrier →+ N.Point n
  time : carrier → ℝ
  time_mem (a) : time a ∈ c.times N.mod
  injective : c.z = 0 → Function.Injective addr
  sharp : c.z = 0 → ∀ t ∈ c.times N.mod, ∀ x, x ∈ c.atoms N t ↔ ∃ a, addr a = x ∧ (a ≠ 0 → time a ≤ t)
  blurred : 0 < c.z → ∃ (j : ℕ) (b : BlurredBall n j) (e : carrier ≃+ (Fin j → ℤ)), c.IsSmoothedChain b ∧
    (∀ a, addr a = (b.frame N).addr (e a, 0)) ∧ ∀ a ≠ 0, b.quad (fun i => e a i / N.den) = exp (2 * time a / c.z)

attribute [instance] Atoms.group

namespace Atoms

variable {c N} (A : Atoms c N)

instance : CoeSort (Atoms c N) Type := ⟨carrier⟩

def Present (t : ℝ) (a : A) : Prop := c.z = 0 → a ≠ 0 → A.time a ≤ t

open Classical in
def quad (t : ℝ) (a : A) : ℝ := if c.z = 0 ∨ a = 0 then 0 else exp (2 * (A.time a - t) / c.z)

def length (t : ℝ) (a : A) : ℝ := √(A.quad t a + ‖(A.addr a).1‖ ^ 2)

open Classical in
def age (τ : ℝ) (a : A) : ℝ := if a = 0 then 0 else max (τ - A.time a) 0

def Misses (τ w : ℝ) (x : N.Point n) : Prop := ∀ a ≠ 0, Within w (A.addr a) x → τ ≤ A.time a

inductive Entered (τ : ℝ) : N.Point n → Prop
  | atom {a : A} : a ≠ 0 → A.time a ≤ τ → Entered τ (A.addr a)
  | sharp {x} : c.z = 0 → x ∈ c.atoms N τ → Entered τ x
  | axis {v} : v ⬝ᵥ blur c τ *ᵥ v ≤ n → Entered τ (WithLp.toLp 2 (blur c τ *ᵥ v), 0)

def stop (w : ℝ) : ℝ := sSup {τ | Iio τ ⊆ c.times N.mod ∧ spread c τ ≤ w ∧ A.Misses τ w 0}

end Atoms

variable (n) in
def shell (w : ℝ) : Set (N.Point n) := {x | x.2 = 0 ∧ ‖x.1‖ ∈ Icc (w / 2) w ∨ addOrderOf x.2 = 6 ∧ ‖x.1‖ ≤ w / 6}

def gap (f : 𝓢(Euc (Fin n), ℝ)) (M : ℕ) (u : Fin n → 𝔸) : Test (Fin n) ℝ := Test.cell f 0 M - Test.translate u (Test.cell f 0 M)

def entry (d : ℕ) (w : ℝ) (x : N.Point n) : ℝ := sInf ((fun y => c.G (gap (round _ w) (d * N.mod) (vec x.1 y))) '' {y | N.InCell y x.2})

def least (d : ℕ) (w : ℝ) (U : Set (N.Point n)) : ℝ := sInf (entry c N d w '' U)

def single (w τ : ℝ) : ℝ :=
  τ + c.z * ∫ s, ((1 - exp (-π * exp (-s) ^ 2)) * (∫ v, round _ w (exp s • v) ∂BallForms.gauss (blur c τ)) - (Iic 0).indicator 1 s)

def shear (a : ℝ) (ξ : Euc (Fin n)) : Euc (Fin n) ≃L[ℝ] Euc (Fin n) :=
  (LinearEquiv.ofInjectiveEndo (.id + (a ^ 2 • innerₗ _ ξ).smulRight ξ) <| (injective_iff_map_eq_zero _).2 fun u h => by
    have e : ⟪u + (a ^ 2 * ⟪ξ, u⟫) • ξ, u⟫ = 0 := (congrArg (⟪·, u⟫) h).trans (inner_zero_left u)
    rw [inner_add_left, real_inner_smul_left] at e
    exact real_inner_self_nonpos.1 (by nlinarith [sq_nonneg (a * ⟪ξ, u⟫)])).toContinuousLinearEquiv

def slabSchwartzFunction (ε : ℝ) (ξ : Euc (Fin n)) : 𝓢(Euc (Fin n), ℝ) := subst (shear (ε ^ 2)⁻¹ ξ) (round _ (ε ^ 4))

def across (ε : ℝ) (ξ : Euc (Fin n)) : ℝ := sInf ((fun u => c.G (gap (slabSchwartzFunction ε ξ) N.mod (vec u 0))) '' Metric.sphere 0 1)

def slabConst (ε : ℝ) (ξ : Euc (Fin n)) : ℝ := (ε ^ 8 *
  exp (∫ s, ((∫ x, round _ 1 ((exp s * x) • ξ) ∂ProbabilityTheory.gaussianReal 0 (2 * π)⁻¹.toNNReal) - (Iic 0).indicator 1 s))) ^ 2

structure Estimates (C : ℕ) (h : ℝ) : Prop where
  pos : 0 < h
  one_le : 1 ≤ C
  z_le : c.z ≤ C * h
  le_entry {N : Window} (A : Atoms c N) {d : ℕ} {w τ : ℝ} {x} : d ≠ 0 → 0 < w → Iio τ ⊆ c.times N.mod → A.Misses τ (2 * w) 0 → A.Misses τ (2 * w) x →
    ¬Within (2 * w) x 0 → cap c w τ - C * c.z ≤ entry c N d w x + c.zp d
  entry_le {N : Window} (A : Atoms c N) {d : ℕ} {w τ : ℝ} {x} : (c.z = 0 → d = 1) → 0 < w → w ≤ d → A.Misses τ (2 * w) 0 → A.Entered τ x → ¬Within w x 0 →
    entry c N d w x ≤ cap c w τ + C * c.z + C * (w / d) * (1 + log⁺ (spread c τ / w)) * h
  early_times {N : Window} {R : ℝ} : 2 ≤ R → N.size ≤ R → -(R ^ C * h) ∈ c.times N.mod
  early_spread : spread c (-(C * h)) ≤ 1
  le_time {N : Window} (A : Atoms c N) {R : ℝ} {a : A} : 2 ≤ R → N.size ≤ R → a ≠ 0 → ‖(A.addr a).1‖ ≤ R → -(R ^ C * h) ≤ A.time a
  moderate_le {N : Window} {R τ : ℝ} : 2 ≤ R → N.size ≤ R → τ ∈ c.times N.mod → Moderate R (c.ball N τ) → τ ≤ R ^ C * h
  sum_age_le {N : Window} (A : Atoms c N) {R τ : ℝ} : 2 ≤ R → N.size ≤ R → τ ∈ c.times N.mod → Moderate R (c.ball N τ) →
    ∀ s : Finset A, ∑ a ∈ s, A.age τ a / (1 + ‖(A.addr a).1‖) ^ C ≤ R ^ C * h
  before_sub_le {N : Window} (A : Atoms c N) {R τ ε : ℝ} {φ : Test (Fin n) ℝ} {F : N.Point n → ℝ} : 2 ≤ R → N.size ≤ R → τ ∈ c.times N.mod →
    Moderate R (c.ball N τ) → N.Fits φ → (∀ x, (1 + ‖x.1‖) ^ C * |φ (N.point x) - F x| ≤ ε) →
    |c.before N.mod τ φ - φ 0 * τ - ∑' a, F (A.addr a) * A.age τ a| ≤ R ^ C * (φ.seminorm C * c.z + ε * h)
  entry_even {N : Window} (A : Atoms c N) {d : ℕ} {w τ : ℝ} {a : A} (u) : 0 < c.z → 1 ≤ w → 8 * w ≤ d → a ≠ 0 → A.time a ≤ τ → spread c τ ≤ w →
    A.Misses (τ + c.z) (‖u‖ + 2 * w) 0 →
    min (entry c N d w (A.addr a - (u, 0))) (τ - C * c.z) ≤ entry c N d w (A.addr a + (u, 0)) + C * √(w / d) * h
  single_le_entry {N : Window} (A : Atoms c N) {d : ℕ} {w τ : ℝ} {a : A} (u) : 0 < c.z → 1 ≤ w → 8 * w ≤ d → a ≠ 0 → A.time a ≤ τ → spread c τ ≤ w →
    A.Misses (τ + c.z) (‖u‖ + 2 * w) 0 → min (single c w (A.time a)) (τ - C * c.z) ≤ entry c N d w (A.addr a + (u, 0)) + C * √(w / d) * h
  entry_le_single {N : Window} (A : Atoms c N) {d : ℕ} {w : ℝ} {a : A} : 0 < c.z → 1 ≤ w → 8 * w ≤ d → a ≠ 0 → spread c (A.time a) ≤ w →
    A.Misses (A.time a) (2 * w) 0 → entry c N d w (A.addr a) ≤ single c w (A.time a) + C * √(w / d) * h
  single_le {w τ : ℝ} : 0 < w → single c w τ ≤ τ + 2 * c.z
  le_across {N : Window} (A : Atoms c N) {ε τ : ℝ} {ξ} : ‖ξ‖ = 1 → 0 < ε → C * ε ≤ 1 → Iio τ ⊆ c.times N.mod → spread c τ ≤ ε⁻¹ → A.Misses τ 2 0 →
    τ - C * log ε⁻¹ * c.z ≤ across c N ε ξ
  blur_sub_le {N : Window} (A : Atoms c N) {ε τ : ℝ} {ξ : Euc (Fin n)} : ‖ξ‖ = 1 → 0 < ε → C * ε ≤ 1 → ε * h ≤ c.z → spread c τ ≤ ε⁻¹ → A.Misses τ 2 0 →
    |ξ ⬝ᵥ blur c τ *ᵥ ξ - slabConst ε ξ * exp (2 * max (τ - across c N ε ξ) 0 / c.z)| ≤ C * (1 + spread c τ ^ 2) * ε

end Grand.Entry
