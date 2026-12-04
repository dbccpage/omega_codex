import WitnessedDifference.DropOneImports

/-!
# M4: the eighth turn is the boundary

Attack-plan milestone M4. The ledger's ladder of half steps continues past the quarter turn
`P = diag(1, i)`: its half step is the eighth turn `T = diag(1, ζ8)` (`t_sq_eq_p`). Over
`Z[ζ8]` (DER-262's `Z8`, coordinates on `1, z, z^2, z^3` with `z^4 = -1`):

* `txt_not_pauli`: `T X T^H` is not proportional over `Q(ζ8)` to any of `I, X, Y, Z`, so no
  complex phase makes it a Pauli (any scalar relating two `Q(ζ8)` matrices lies in `Q(ζ8)`).
  By contrast `pxp_is_y`: `P X P^H = Y`. So `T` leaves the Bool presentation of M2.
* `ht_never_scalar`: with `M = √2 · H · T = [[1, z], [1, -z]]`, no power `M^k`, `k ≥ 1`, is
  diagonal: its lower-left entry is never 0. So `H T` has infinite order, even up to phase.
  By contrast `hp_cube_scalar`: `(√2 · H · P)^3` is scalar.

Proof of `ht_never_scalar` (all steps linear in the unknowns, so `omega` closes them). The
lower-left entries obey `c_{k+2} = t c_{k+1} + 2z c_k` with `t = 1 - z` (`c_rec`). Since
`2z = t^2 r` with `r = -2 - z + z^3` (`two_z_eq`), `c_{k+1} = t^k g_k` where
`g_{k+2} = g_{k+1} + r g_k`, `g_0 = g_1 = 1` (`c_eq_iter`). The parity of the coordinate sum
is a ring map to F2 and `r` is even, so every `g_k` is odd (`g_odd`); multiplication by `t` is
injective (`t_mul_inj`); hence `c_{k+1} ≠ 0`. Read as valuations (prose, not a theorem
here): `c_{k+1} = t^k g_k` with `g_k` odd, and odd elements are not divisible by `t`, so the
`t`-adic valuation of `c_{k+1}` is exactly `k`. Since `√2` has `t`-adic valuation 2, this is not
one `√2` per `T`; no formula for the least `√2` denominator of `(H T)^k` is claimed.

Admissions: `S0_lean_core_host`; DER-262's `Z8` carrier and its multiplication; matrices at
scale `√2` cleared (entries of `√2 H T` lie in `Z[ζ8]`); the embedding of `Z[ζ8]` in the
complex numbers is not formalised (prose: `x^4 + 1` is irreducible over `Q`, so a nonzero
`Z8` element is a nonzero complex number). Not claimed: any statement about classical
simulation cost past the boundary (conditional, cited), Solovay–Kitaev, or density.
-/

open WitnessedDifference.DropOneImports

namespace CheapPhases.M4

def zr (a b c d : Int) : Z8 := ⟨a, b, c, d⟩
def z0 : Z8 := zr 0 0 0 0
def z1 : Z8 := zr 1 0 0 0
def zz : Z8 := zr 0 1 0 0
def neg8 (x : Z8) : Z8 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
/-- Complex conjugation on `Z[ζ8]`: `z ↦ z^7 = -z^3`. -/
def conj8 (x : Z8) : Z8 := ⟨x.c0, -x.c3, -x.c2, -x.c1⟩
def adj8 (A : M2 Z8) : M2 Z8 := ⟨conj8 A.a, conj8 A.c, conj8 A.b, conj8 A.d⟩

def tG : M2 Z8 := ⟨z1, z0, z0, zz⟩
def pG : M2 Z8 := ⟨z1, z0, z0, zr 0 0 1 0⟩
def iG8 : M2 Z8 := ⟨z1, z0, z0, z1⟩
def xG8 : M2 Z8 := ⟨z0, z1, z1, z0⟩
def yG8 : M2 Z8 := ⟨z0, zr 0 0 (-1) 0, zr 0 0 1 0, z0⟩
def zG8 : M2 Z8 := ⟨z1, z0, z0, zr (-1) 0 0 0⟩
/-- `√2 H`. -/
def hG8 : M2 Z8 := ⟨z1, z1, z1, zr (-1) 0 0 0⟩

theorem t_sq_eq_p : tG * tG = pG := by decide

/-- Proportional over `Q(ζ8)`: all 2x2 minors of the entry quadruples vanish. -/
def prop8 (A B : M2 Z8) : Bool :=
  let x := [A.a, A.b, A.c, A.d]
  let y := [B.a, B.b, B.c, B.d]
  (List.range 4).all fun k => (List.range 4).all fun l =>
    x.getD k z0 * y.getD l z0 == x.getD l z0 * y.getD k z0

set_option maxHeartbeats 800000 in
theorem txt_not_pauli :
    [iG8, xG8, yG8, zG8].all (fun Q => !prop8 (tG * xG8 * adj8 tG) Q) = true := by decide

theorem pxp_is_y : pG * xG8 * adj8 pG = yG8 := by decide

/-- `√2 · H · T` and `√2 · H · P`. -/
def mT : M2 Z8 := hG8 * tG
def mP : M2 Z8 := hG8 * pG

theorem hp_cube_scalar : (mP * mP * mP).b = z0 ∧ (mP * mP * mP).c = z0 ∧
    (mP * mP * mP).a = (mP * mP * mP).d := by decide

/-- Powers `M^k`, multiplied on the right. -/
def powM : Nat → M2 Z8
  | 0 => iG8
  | k + 1 => powM k * mT

theorem mT_def : mT = ⟨z1, zz, z1, zr 0 (-1) 0 0⟩ := by decide

/-! ## Linear facts about multiplication by constants -/

theorem z8_ext {x y : Z8} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp_all

theorem mul_def (x y : Z8) : x * y =
    ⟨x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1,
     x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2,
     x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3,
     x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩ := rfl
theorem add_def (x y : Z8) : x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩ := rfl
theorem m2c (A B : M2 Z8) : (A * B).c = A.c * B.a + A.d * B.c := rfl
theorem m2d (A B : M2 Z8) : (A * B).d = A.c * B.b + A.d * B.d := rfl

def tZ : Z8 := zr 1 (-1) 0 0
def rZ : Z8 := zr (-2) (-1) 0 1
def twoZ : Z8 := zr 0 2 0 0

theorem two_z_eq : tZ * (tZ * rZ) = twoZ := by decide

/-- Lower-left and lower-right entries of `M^k`. -/
def cS (k : Nat) : Z8 := (powM k).c
def dS (k : Nat) : Z8 := (powM k).d

theorem cS_succ (k : Nat) : cS (k + 1) = cS k + dS k := by
  show (powM k * mT).c = _
  rw [mT_def]; apply z8_ext <;>
    simp only [cS, dS, m2c, mul_def, add_def, z1, zz, zr] <;>
    omega

theorem dS_succ (k : Nat) : dS (k + 1) = zz * cS k + zr 0 (-1) 0 0 * dS k := by
  show (powM k * mT).d = _
  rw [mT_def]; apply z8_ext <;>
    simp only [cS, dS, m2d, mul_def, add_def, z1, zz, zr] <;>
    omega

theorem c_rec (k : Nat) : cS (k + 2) = tZ * cS (k + 1) + twoZ * cS k := by
  have h1 := cS_succ (k + 1)
  have h2 := dS_succ k
  have h3 := cS_succ k
  rw [h1, h2]
  have hd : dS k = ⟨(cS (k+1)).c0 - (cS k).c0, (cS (k+1)).c1 - (cS k).c1,
      (cS (k+1)).c2 - (cS k).c2, (cS (k+1)).c3 - (cS k).c3⟩ := by
    rw [h3]; apply z8_ext <;> simp only [add_def] <;> omega
  rw [hd, h3]
  apply z8_ext <;>
    simp only [mul_def, add_def, tZ, twoZ, zz, zr] <;> omega

/-- `t^n · x`. -/
def iterT : Nat → Z8 → Z8
  | 0, x => x
  | n + 1, x => tZ * iterT n x

theorem t_mul_add (x y : Z8) : tZ * (x + y) = tZ * x + tZ * y := by
  apply z8_ext <;> simp only [mul_def, add_def, tZ, zr] <;> omega

theorem iterT_add (n : Nat) (x y : Z8) : iterT n (x + y) = iterT n x + iterT n y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterT]; rw [ih, t_mul_add]

theorem t_r_comm (x : Z8) : tZ * (rZ * x) = rZ * (tZ * x) := by
  apply z8_ext <;> simp only [mul_def, tZ, rZ, zr] <;> omega

theorem iterT_r (n : Nat) (x : Z8) : iterT n (rZ * x) = rZ * iterT n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterT]; rw [ih, t_r_comm]

theorem ttr (y : Z8) : rZ * (tZ * (tZ * y)) = twoZ * y := by
  apply z8_ext <;> simp only [mul_def, tZ, rZ, twoZ, zr] <;> omega

/-- `g_0 = g_1 = 1`, `g_{n+2} = g_{n+1} + r g_n`. -/
def gS : Nat → Z8
  | 0 => z1
  | 1 => z1
  | n + 2 => gS (n + 1) + rZ * gS n

theorem cS_one : cS 1 = z1 := by decide
theorem cS_two : cS 2 = tZ := by decide

theorem c_eq_iter : ∀ n, cS (n + 1) = iterT n (gS n) ∧ cS (n + 2) = iterT (n + 1) (gS (n + 1))
  | 0 => ⟨by rw [cS_one]; rfl, by rw [cS_two]; decide⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := c_eq_iter n
    refine ⟨h2, ?_⟩
    rw [c_rec (n + 1), h2, h1]
    show _ = iterT (n + 2) (gS (n + 1) + rZ * gS n)
    rw [iterT_add, iterT_r]
    simp only [iterT]
    rw [ttr]

/-- Parity of the coordinate sum (the ring map `Z[ζ8] → F2`, `z ↦ 1`). -/
def par8 (x : Z8) : Int := (x.c0 + x.c1 + x.c2 + x.c3) % 2

theorem par_add (x y : Z8) : par8 (x + y) = (par8 x + par8 y) % 2 := by
  simp only [par8, add_def]; omega

theorem par_r (x : Z8) : par8 (rZ * x) = 0 := by
  simp only [par8, mul_def, rZ, zr]; omega

theorem g_odd : ∀ n, par8 (gS n) = 1 ∧ par8 (gS (n + 1)) = 1
  | 0 => ⟨by decide, by decide⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := g_odd n
    refine ⟨h2, ?_⟩
    show par8 (gS (n + 1) + rZ * gS n) = 1
    rw [par_add, par_r, h2]; decide

theorem t_mul_inj (x : Z8) (h : tZ * x = z0) : x = z0 := by
  have h0 := congrArg Z8.c0 h; have h1 := congrArg Z8.c1 h
  have h2 := congrArg Z8.c2 h; have h3 := congrArg Z8.c3 h
  simp only [mul_def, tZ, z0, zr] at h0 h1 h2 h3
  apply z8_ext <;> simp only [z0, zr] <;> omega

theorem iterT_inj : ∀ n (x : Z8), iterT n x = z0 → x = z0
  | 0, _, h => h
  | n + 1, x, h => iterT_inj n x (t_mul_inj _ h)

/-- No power `M^k`, `k ≥ 1`, of `√2 H T` has a zero lower-left entry. -/
theorem ht_lower_left_ne (n : Nat) : (powM (n + 1)).c ≠ z0 := by
  intro h
  have hx := iterT_inj n (gS n) ((c_eq_iter n).1 ▸ h)
  have hp := (g_odd n).1
  rw [hx] at hp
  exact absurd hp (by decide)

/-- Hence no power of `H T` is a scalar matrix (nor even diagonal). -/
theorem ht_never_scalar (n : Nat) (s : Z8) : powM (n + 1) ≠ ⟨s, z0, z0, s⟩ := by
  intro h
  exact ht_lower_left_ne n (by rw [h])

end CheapPhases.M4
