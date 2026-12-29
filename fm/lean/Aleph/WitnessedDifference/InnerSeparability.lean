import WitnessedDifference.MixingClassification

/-!
# Inner separability and mixing force the square of the modulus (DER-12304)

Milestone 3 (L1 to L2). DER-12301 showed that mixing alone keeps every PSD quadratic form and
that the square of the modulus needs a further term. This module checks one such term that is
bookkeeping rather than symmetry: the inner pair is read by the same additive rule as the outer
pair, `q (m, n) = q (m, 0) + q (0, n)` (`Split`).

* `split_mixing`: for any integer-valued `q ≥ 0` with `q 0 = 0`, `Split`, and the mixing law
  `k · q (m + n, m - n) = p · q (m, n)` (`k > 0`), there is `w ≥ 0` with
  `q (m, n) = w (m² + n²)` and either `p = 2 k` or `w = 0`. No quadratic shape is assumed.
* `split_square_keeps`: conversely `w (m² + n²)` is split and kept at scale 2.
* Within the quadratic family: the law for `M (m, n) = (m + n, m - n)` alone is `C = A − D`
  (`m_law_iff`, with the counterexample `3m² + 2mn + n²`, `m_law_counterexample`); the law for
  `M' (m, n) = (m − n, m + n)` alone is `A = C ∧ D = 0` (`mprime_law_iff`), the same as quarter-turn
  invariance (`mprime_law_iff_quarter_turn`), so it is not a cheaper term.
* `certificate`: inside the family, `q(1,1) = 2 q(1,0)` and `q(1,1) = q(1,0) + q(0,1)` force
  `A = C`, `D = 0`. `mod3_certificate_without_background`: outside the family a split,
  nonnegative function passes both equalities and is not a multiple of `m² + n²`, so the finite
  certificate needs the quadratic background.

Core only, axioms within `propext` and `Quot.sound`, integer values.
-/

namespace WitnessedDifference.InnerSeparability

open WitnessedDifference.MixingClassification

/-- Inner separability. -/
def Split (q : P → Int) : Prop := ∀ m n : Int, q (m, n) = q (m, 0) + q (0, n)

/-- The mixing law at scale `p / k` for one readout on pairs. -/
def MixLaw (q : P → Int) (p k : Int) : Prop := ∀ m n : Int, k * q (m + n, m - n) = p * q (m, n)

/-- At scale 2 a split keeping readout is `q(1,0) (m² + n²)`. -/
theorem split_scale_two_square (q : P → Int) (k : Int) (hk : 0 < k) (h0 : q (0, 0) = 0)
    (hs : Split q) (h : MixLaw q (2 * k) k) : ∀ m n, q (m, n) = q (1, 0) * (m * m + n * n) := by
  have law : ∀ m n, q (m + n, m - n) = 2 * q (m, n) := by
    intro m n
    have e := h m n
    rw [Int.mul_comm 2 k, Int.mul_assoc] at e
    exact Int.eq_of_mul_eq_mul_left (by omega) e
  have g0 : q (0, 0) = 0 := h0
  -- g = f on every point
  have gf : ∀ x, q (0, x) = q (x, 0) := by
    intro x
    have e := law x 0
    simp only [Int.add_zero, Int.sub_zero] at e
    rw [hs x x, hs x 0, g0, Int.add_zero] at e
    omega
  -- f even
  have fe : ∀ x, q (-x, 0) = q (x, 0) := by
    intro x
    have e := law 0 x
    simp only [Int.zero_add, Int.zero_sub] at e
    rw [hs x (-x), hs 0 x, g0, Int.zero_add, gf (-x), gf x] at e
    omega
  -- one-variable parallelogram
  have par : ∀ m n, q (m + n, 0) + q (m - n, 0) = 2 * (q (m, 0) + q (n, 0)) := by
    intro m n
    have e := law m n
    rw [hs (m + n) (m - n), hs m n, gf (m - n), gf n] at e
    exact e
  have r := second_difference_affine (fun m => q (m, 0)) (q (1, 0)) (by
    intro m
    have e := par m 1
    omega)
  intro m n
  rw [hs m n, gf n]
  have em := r m
  have en := r n
  simp only [g0] at em en
  rw [em, en]
  int_ring

/-- **Inner separability with mixing forces the square.** -/
theorem split_mixing (q : P → Int) (p k : Int) (hk : 0 < k) (h0 : q (0, 0) = 0)
    (hq : ∀ z, 0 ≤ q z) (hs : Split q) (h : MixLaw q p k) :
    0 ≤ q (1, 0) ∧ (∀ m n, q (m, n) = q (1, 0) * (m * m + n * n)) ∧ (p = 2 * k ∨ q (1, 0) = 0) := by
  -- the four axial equations at x force p = 2k when x carries weight
  have axial : ∀ x : Int, 0 < q (x, 0) + q (0, x) + q (-x, 0) + q (0, -x) → p = 2 * k := by
    intro x hx
    have e1 := h x 0
    have e2 := h 0 x
    have e3 := h (-x) 0
    have e4 := h 0 (-x)
    simp only [Int.add_zero, Int.sub_zero, Int.zero_add, Int.zero_sub, Int.neg_neg] at e1 e2 e3 e4
    rw [hs x x] at e1
    rw [hs x (-x)] at e2
    rw [hs (-x) (-x)] at e3
    rw [hs (-x) x] at e4
    have hsum : (p - 2 * k) * (q (x, 0) + q (0, x) + q (-x, 0) + q (0, -x)) = 0 := by
      simp only [Int.sub_mul, Int.mul_add] at *
      simp only [two_mul_add, Int.add_mul] at *
      omega
    rcases Int.mul_eq_zero.mp hsum with h1 | h1 <;> omega
  refine ⟨hq (1, 0), ?_, ?_⟩
  · intro m n
    rcases Int.lt_or_eq_of_le (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (hq (1, 0)) (hq (0, 1)))
      (hq (-1, 0))) (hq (0, -1))) with h1 | h1
    · have hp := axial 1 h1
      subst hp
      exact split_scale_two_square q k hk h0 hs h m n
    · -- q vanishes on the unit axes; any point with weight would force scale 2 and then the
      -- square formula with w = q(1,0) = 0, a contradiction
      have z1 : q (1, 0) = 0 := by have := hq (0, 1); have := hq (-1, 0); have := hq (0, -1); have := hq (1, 0); omega
      rw [z1, Int.zero_mul]
      have pt : ∀ x : Int, q (x, 0) = 0 ∧ q (0, x) = 0 := by
        intro x
        rcases Int.lt_or_eq_of_le (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (hq (x, 0)) (hq (0, x)))
          (hq (-x, 0))) (hq (0, -x))) with hx | hx
        · exfalso
          have hp := axial x hx
          subst hp
          have sq := split_scale_two_square q k hk h0 hs h
          rw [z1] at sq
          have a := sq x 0; have b := sq 0 x; have c := sq (-x) 0; have d := sq 0 (-x)
          simp only [Int.zero_mul] at a b c d
          omega
        · exact ⟨by have := hq (x, 0); have := hq (0, x); have := hq (-x, 0); have := hq (0, -x); omega,
                 by have := hq (x, 0); have := hq (0, x); have := hq (-x, 0); have := hq (0, -x); omega⟩
      rw [hs m n, (pt m).1, (pt n).2]; rfl
  · rcases Int.lt_or_eq_of_le (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (hq (1, 0)) (hq (0, 1)))
      (hq (-1, 0))) (hq (0, -1))) with h1 | h1
    · exact Or.inl (axial 1 h1)
    · right; have := hq (0, 1); have := hq (-1, 0); have := hq (0, -1); have := hq (1, 0); omega

/-- Conversely `w (m² + n²)` is split and kept at scale 2. -/
theorem split_square_keeps (w : Int) :
    Split (fun z => w * (z.1 * z.1 + z.2 * z.2)) ∧ MixLaw (fun z => w * (z.1 * z.1 + z.2 * z.2)) 2 1 := by
  refine ⟨fun m n => ?_, fun m n => ?_⟩
  · simp only [Int.mul_zero, Int.add_zero, Int.zero_add]; int_ring
  · simp only; int_ring

/-! ## The two conventions inside the quadratic family -/

/-- The law for `M (m, n) = (m + n, m - n)`. -/
def MLaw (A D C : Int) : Prop := ∀ m n : Int, qf A D C (m + n, m - n) = 2 * qf A D C (m, n)
/-- The law for `M' (m, n) = (m - n, m + n)`. -/
def MPrimeLaw (A D C : Int) : Prop := ∀ m n : Int, qf A D C (m - n, m + n) = 2 * qf A D C (m, n)

/-- **First convention.** The `M` law alone is `C = A − D` (i.e. `C = A − 2B`). -/
theorem m_law_iff (A D C : Int) : MLaw A D C ↔ C = A - D := by
  constructor
  · intro h
    have e := h 1 0
    simp only [qf] at e
    omega
  · intro hc m n
    subst hc
    simp only [qf]
    int_ring

/-- `3m² + 2mn + n²` keeps the `M` law and is no multiple of `m² + n²`. -/
theorem m_law_counterexample : MLaw 3 2 1 ∧ ¬ ∃ w : Int, ∀ z, qf 3 2 1 z = w * norm z := by
  refine ⟨(m_law_iff 3 2 1).mpr (by decide), ?_⟩
  intro ⟨w, hw⟩
  have a := hw (1, 0); have b := hw (0, 1)
  simp [qf, norm] at a b
  omega

/-- **Second convention.** The `M'` law alone is `A = C ∧ D = 0`. -/
theorem mprime_law_iff (A D C : Int) : MPrimeLaw A D C ↔ A = C ∧ D = 0 := by
  constructor
  · intro h
    have e1 := h 1 0
    have e2 := h 1 1
    simp only [qf] at e1 e2
    exact ⟨by omega, by omega⟩
  · intro ⟨hac, hd⟩ m n
    subst hac; subst hd
    simp only [qf]
    int_ring

/-- The `M'` law is quarter-turn invariance: not a cheaper term. -/
theorem mprime_law_iff_quarter_turn (A D C : Int) :
    MPrimeLaw A D C ↔ ∀ z, qf A D C (rot z) = qf A D C z :=
  (mprime_law_iff A D C).trans (quarter_turn_iff A D C).symm

/-- **Finite certificate inside the family.** -/
theorem certificate (A D C : Int)
    (h1 : qf A D C (1, 1) = 2 * qf A D C (1, 0)) (h2 : qf A D C (1, 1) = qf A D C (1, 0) + qf A D C (0, 1)) :
    A = C ∧ D = 0 := by
  simp only [qf] at h1 h2
  exact ⟨by omega, by omega⟩

/-- A split, nonnegative function by residues mod 3. -/
def q3 (z : P) : Int := (if z.1 % 3 = 0 then 0 else 1) + (if z.2 % 3 = 0 then 0 else 1)

/-- **The certificate needs the quadratic background.** `q3` is split, zero at zero and passes
both equalities, yet `q3 (2, 0) = 1 ≠ 4 · q3 (1, 0)`. -/
theorem mod3_certificate_without_background :
    Split q3 ∧ q3 (0, 0) = 0 ∧ q3 (1, 1) = 2 * q3 (1, 0) ∧ q3 (1, 1) = q3 (1, 0) + q3 (0, 1) ∧
      ¬ ∃ w : Int, ∀ m n, q3 (m, n) = w * (m * m + n * n) := by
  refine ⟨fun m n => ?_, by decide, by decide, by decide, ?_⟩
  · simp only [q3]
    have : (0 : Int) % 3 = 0 := by decide
    rw [this]
    simp only [if_true, Int.add_zero, Int.zero_add]
  · intro ⟨w, hw⟩
    have a := hw 1 0
    have b := hw 2 0
    have va : q3 (1, 0) = 1 := by decide
    have vb : q3 (2, 0) = 1 := by decide
    rw [va] at a; rw [vb] at b
    omega

/-- **Outer mixing and inner separability are not enough.** `m² + 2n²` is split, nonnegative and
kept by the two-sector mixing of DER-12301 (`anisotropic_keeps`), is no multiple of `m² + n²`
(`anisotropic_not_norm`), and satisfies the inner mixing law at no scale: at `(1,0)` it needs
`p = 3k`, at `(0,1)` it needs `2p = 3k`. So the inner law is a separate application of the
mixing term, to the two coordinates inside one sector. -/
theorem outer_mixing_not_enough :
    Split (qf 1 0 2) ∧ (∀ z, 0 ≤ qf 1 0 2 z) ∧ Keeps (qf 1 0 2) (qf 1 0 2) 2 1 ∧
      (¬ ∃ w : Int, ∀ z, qf 1 0 2 z = w * norm z) ∧ ∀ p k : Int, 0 < k → ¬ MixLaw (qf 1 0 2) p k := by
  refine ⟨fun m n => ?_, fun z => ?_, anisotropic_keeps, anisotropic_not_norm, fun p k hk h => ?_⟩
  · simp only [qf]; int_ring
  · simp only [qf]
    have h1 := sq_nonneg_int z.1
    have h2 := sq_nonneg_int z.2
    omega
  · have a := h 1 0
    have b := h 0 1
    simp only [qf] at a b
    omega

end WitnessedDifference.InnerSeparability
