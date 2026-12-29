import Aleph.«0.1.5.3.0.GaussianIntegers»

/-!
# Gaussian localization (fraction field of `SnGauss`)

AuthorityEffect: None.

Constructs `SnGaussRat` as formal fractions `num / den` (`den ≠ gZero`) over the
integral domain `SnGauss`, proves full field laws (with totalized convention
`qInv qZero = qZero`), denominator rationalization, universal property, canonical
reduced forms, `snGaussRat_no_sqrt_two`, and Heron step residual plus concrete
non-contraction controls (`heron_non_contraction_half`,
`heron_non_contraction_one_tenth_nat`, consolidated from `0.1.5.6.0.HeronControls`).
-/

set_option autoImplicit false

/-!
# Localization of Gaussian integers

Fractions retain a nonzero denominator. Their quotient carries field operations, a universal property of localization, reduced encodings and explicit limits of the resulting field.

Source: TheLibraryOfBabel/aleph_001.lean at 62385639f939, lines 4772–6396.
-/

namespace Aleph.Arithmetic.GaussianFractions

open Aleph.GeneratedCounting
open Aleph.Arithmetic.Balance
open Aleph.Arithmetic.Gaussian

/-! ## 5.1 Localization Quotient `SnGaussRat := Frac(SnGauss)` & Countermodels -/

theorem gOne_ne_gZero : gOne ≠ gZero := by
  intro h
  exact tally_sep .empty (embedTally_inj (congrArg SnGauss.re h))

theorem gTwo_ne_gZero : embedInt bTwo ≠ gZero := by
  intro h
  exact tally_sep (.extend .empty) (embedTally_inj (congrArg SnGauss.re h))

theorem gMul_cancel_right {a b c : SnGauss} (hc : c ≠ gZero)
    (h : gMul a c = gMul b c) : a = b := by
  have hsub : gMul (gAdd a (gNeg b)) c = gZero := by
    rw [gMul_distrib_right, gMul_comm (gNeg b) c]
    have hneg : gMul c (gNeg b) = gNeg (gMul c b) := by
      have hz : gAdd (gMul c b) (gMul c (gNeg b)) = gZero := by
        rw [← gMul_distrib_left, gAdd_neg_right, gMul_zero_right]
      have hs := congrArg (fun u => gAdd (gNeg (gMul c b)) u) hz
      rw [← gAdd_assoc, gAdd_neg_left, gAdd_zero_left, gAdd_zero_right] at hs
      exact hs
    rw [hneg, gMul_comm c b, ← h, gAdd_neg_right]
  cases snGauss_no_zero_divisors (gAdd a (gNeg b)) c hsub with
  | inl hd =>
      have hs := congrArg (fun u => gAdd u b) hd
      rw [gAdd_assoc, gAdd_neg_left, gAdd_zero_right, gAdd_zero_left] at hs
      exact hs
  | inr hc0 => exact absurd hc0 hc

theorem gMul_ne_zero {a b : SnGauss} (ha : a ≠ gZero) (hb : b ≠ gZero) :
    gMul a b ≠ gZero := by
  intro hab
  cases snGauss_no_zero_divisors a b hab with
  | inl h => exact ha h
  | inr h => exact hb h

theorem gConj_eq_zero_iff (z : SnGauss) : gConj z = gZero ↔ z = gZero := by
  constructor
  · intro h
    have h2 := congrArg gConj h
    rw [gConj_involutive] at h2
    exact h2.trans (snGauss_ext rfl rfl)
  · intro h; rw [h]; exact snGauss_ext rfl rfl

structure GaussFracRaw where
  num    : SnGauss
  den    : SnGauss
  den_ne : den ≠ gZero

def qEquiv (p q : GaussFracRaw) : Prop :=
  gMul p.num q.den = gMul q.num p.den

theorem qEquiv_refl (p : GaussFracRaw) : qEquiv p p := rfl

theorem qEquiv_symm {p q : GaussFracRaw} (h : qEquiv p q) : qEquiv q p := h.symm

theorem qEquiv_trans {p q r : GaussFracRaw} (hpq : qEquiv p q) (hqr : qEquiv q r) :
    qEquiv p r := by
  dsimp only [qEquiv] at hpq hqr ⊢
  have hmul : gMul (gMul p.num r.den) q.den = gMul (gMul r.num p.den) q.den := by
    calc
      gMul (gMul p.num r.den) q.den
          = gMul (gMul p.num q.den) r.den := by rw [gMul_assoc, gMul_comm r.den q.den, ← gMul_assoc]
      _   = gMul (gMul q.num p.den) r.den := by rw [hpq]
      _   = gMul (gMul q.num r.den) p.den := by rw [gMul_assoc, gMul_comm p.den r.den, ← gMul_assoc]
      _   = gMul (gMul r.num q.den) p.den := by rw [hqr]
      _   = gMul (gMul r.num p.den) q.den := by rw [gMul_assoc, gMul_comm q.den p.den, ← gMul_assoc]
  exact gMul_cancel_right q.den_ne hmul

/-- Zero-divisor countermodel over `Fin 6`: cross-product relation fails transitivity
when zero divisors exist, showing `snGauss_no_zero_divisors` is load-bearing. -/
def fin6Equiv (p q : Fin 6 × Fin 6) : Prop :=
  (p.1.val * q.2.val) % 6 = (q.1.val * p.2.val) % 6

theorem cm_zero_divisor_localization_trans_fails :
    let p : Fin 6 × Fin 6 := (⟨0, by decide⟩, ⟨1, by decide⟩)
    let q : Fin 6 × Fin 6 := (⟨0, by decide⟩, ⟨2, by decide⟩)
    let r : Fin 6 × Fin 6 := (⟨3, by decide⟩, ⟨2, by decide⟩)
    p.2.val ≠ 0 ∧ q.2.val ≠ 0 ∧ r.2.val ≠ 0 ∧
    fin6Equiv p q ∧ fin6Equiv q r ∧ ¬ fin6Equiv p r := by
  dsimp only [fin6Equiv]
  decide

def qSetoid : Setoid GaussFracRaw where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

abbrev SnGaussRat : Type := Quotient qSetoid

def qMk (n d : SnGauss) (hd : d ≠ gZero) : SnGaussRat :=
  Quotient.mk qSetoid ⟨n, d, hd⟩

theorem qMk_sound {n₁ d₁ n₂ d₂ : SnGauss} {hd₁ : d₁ ≠ gZero} {hd₂ : d₂ ≠ gZero}
    (h : gMul n₁ d₂ = gMul n₂ d₁) : qMk n₁ d₁ hd₁ = qMk n₂ d₂ hd₂ :=
  Quotient.sound h

theorem qRecord_distinct_same_ratio :
    (⟨gOne, gOne, gOne_ne_gZero⟩ : GaussFracRaw).den ≠
      (⟨embedInt bTwo, embedInt bTwo, gTwo_ne_gZero⟩ : GaussFracRaw).den ∧
    qMk gOne gOne gOne_ne_gZero = qMk (embedInt bTwo) (embedInt bTwo) gTwo_ne_gZero := by
  refine ⟨?_, qMk_sound (by rw [gMul_one_right, gMul_one_left])⟩
  intro h
  have h1 : (1 : Int) = 2 := by
    have hr := congrArg (fun z => balIntToInt z.re) h
    exact hr
  omega

def qEqBool : SnGaussRat → SnGaussRat → Bool :=
  Quotient.lift₂
    (fun p q => decide (gMul p.num q.den = gMul q.num p.den))
    (fun p₁ q₁ p₂ q₂ hp hq => by
      by_cases h1 : gMul p₁.num q₁.den = gMul q₁.num p₁.den
      · have h2 : gMul p₂.num q₂.den = gMul q₂.num p₂.den :=
          qEquiv_trans (qEquiv_symm hp) (qEquiv_trans h1 hq)
        rw [decide_eq_true h1, decide_eq_true h2]
      · have h2 : gMul p₂.num q₂.den ≠ gMul q₂.num p₂.den := fun heq =>
          h1 (qEquiv_trans hp (qEquiv_trans heq (qEquiv_symm hq)))
        rw [decide_eq_false h1, decide_eq_false h2])

theorem qEqBool_iff (x y : SnGaussRat) : qEqBool x y = true ↔ x = y := by
  induction x using Quotient.ind with
  | _ p => induction y using Quotient.ind with
    | _ q =>
      change decide (gMul p.num q.den = gMul q.num p.den) = true ↔
             Quotient.mk qSetoid p = Quotient.mk qSetoid q
      constructor
      · intro h
        have he : gMul p.num q.den = gMul q.num p.den := of_decide_eq_true h
        exact Quotient.sound he
      · intro h
        have he : gMul p.num q.den = gMul q.num p.den := Quotient.exact h
        by_cases hm : gMul p.num q.den = gMul q.num p.den
        · simp [hm]
        · exact absurd he hm

instance : DecidableEq SnGaussRat := fun x y =>
  if h : qEqBool x y = true then isTrue ((qEqBool_iff x y).mp h)
  else isFalse (fun hxy => h ((qEqBool_iff x y).mpr hxy))

theorem snGaussRat_ne_isApart : Aleph.Apartness.IsApart (fun x y : SnGaussRat => x ≠ y) :=
  Aleph.Apartness.decidableEq_ne_isApart

/-! ## 5.2 Field Operations, Nonzero Division, Rationalization & Norm -/

def embedGauss (z : SnGauss) : SnGaussRat := qMk z gOne gOne_ne_gZero

def qZero : SnGaussRat := embedGauss gZero
def qOne  : SnGaussRat := embedGauss gOne
def qI    : SnGaussRat := embedGauss gI
def qTwo  : SnGaussRat := embedGauss (embedInt bTwo)
def qHalf : SnGaussRat := qMk gOne (embedInt bTwo) gTwo_ne_gZero

private theorem qAdd_respects {p₁ p₂ q₁ q₂ : GaussFracRaw}
    (hp : qEquiv p₁ p₂) (hq : qEquiv q₁ q₂) :
    gMul (gAdd (gMul p₁.num q₁.den) (gMul q₁.num p₁.den)) (gMul p₂.den q₂.den) =
    gMul (gAdd (gMul p₂.num q₂.den) (gMul q₂.num p₂.den)) (gMul p₁.den q₁.den) := by
  dsimp only [qEquiv] at hp hq
  simp only [gMul_distrib_right]
  have hL : gMul (gMul p₁.num q₁.den) (gMul p₂.den q₂.den) =
            gMul (gMul p₂.num q₂.den) (gMul p₁.den q₁.den) := by
    calc
      gMul (gMul p₁.num q₁.den) (gMul p₂.den q₂.den)
          = gMul (gMul p₁.num p₂.den) (gMul q₁.den q₂.den) := by
              rw [gMul_assoc, ← gMul_assoc q₁.den p₂.den q₂.den, gMul_comm q₁.den p₂.den,
                  gMul_assoc p₂.den q₁.den q₂.den, ← gMul_assoc]
      _   = gMul (gMul p₂.num p₁.den) (gMul q₂.den q₁.den) := by rw [hp, gMul_comm q₁.den q₂.den]
      _   = gMul (gMul p₂.num q₂.den) (gMul p₁.den q₁.den) := by
              rw [gMul_assoc, ← gMul_assoc p₁.den q₂.den q₁.den, gMul_comm p₁.den q₂.den,
                  gMul_assoc q₂.den p₁.den q₁.den, ← gMul_assoc]
  have hR : gMul (gMul q₁.num p₁.den) (gMul p₂.den q₂.den) =
            gMul (gMul q₂.num p₂.den) (gMul p₁.den q₁.den) := by
    calc
      gMul (gMul q₁.num p₁.den) (gMul p₂.den q₂.den)
          = gMul (gMul q₁.num q₂.den) (gMul p₁.den p₂.den) := by
              rw [gMul_assoc, ← gMul_assoc p₁.den p₂.den q₂.den, gMul_comm (gMul p₁.den p₂.den) q₂.den,
                  ← gMul_assoc]
      _   = gMul (gMul q₂.num q₁.den) (gMul p₂.den p₁.den) := by rw [hq, gMul_comm p₁.den p₂.den]
      _   = gMul (gMul q₂.num p₂.den) (gMul p₁.den q₁.den) := by
              rw [gMul_assoc, ← gMul_assoc q₁.den p₂.den p₁.den, gMul_comm q₁.den p₂.den,
                  gMul_assoc p₂.den q₁.den p₁.den, gMul_comm q₁.den p₁.den, ← gMul_assoc]
  rw [hL, hR]

def qAdd : SnGaussRat → SnGaussRat → SnGaussRat :=
  Quotient.lift₂
    (fun p q => qMk (gAdd (gMul p.num q.den) (gMul q.num p.den))
                    (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne))
    (fun _ _ _ _ hp hq => qMk_sound (qAdd_respects hp hq))

def qNeg : SnGaussRat → SnGaussRat :=
  Quotient.lift
    (fun p => qMk (gNeg p.num) p.den p.den_ne)
    (fun p q h => qMk_sound (by
      have hneg : ∀ u v : SnGauss, gMul (gNeg u) v = gNeg (gMul u v) := by
        intro u v
        have hz : gAdd (gMul u v) (gMul (gNeg u) v) = gZero := by
          rw [← gMul_distrib_right, gAdd_neg_right, gMul_zero_left]
        have hs := congrArg (fun w => gAdd (gNeg (gMul u v)) w) hz
        rw [← gAdd_assoc, gAdd_neg_left, gAdd_zero_left, gAdd_zero_right] at hs
        exact hs
      rw [hneg, hneg, h]))

def qSub (x y : SnGaussRat) : SnGaussRat := qAdd x (qNeg y)

private theorem gMul_swap_mid (a b c d : SnGauss) :
    gMul (gMul a b) (gMul c d) = gMul (gMul a c) (gMul b d) := by
  rw [gMul_assoc, ← gMul_assoc b c d, gMul_comm b c, gMul_assoc c b d, ← gMul_assoc]

def qMul : SnGaussRat → SnGaussRat → SnGaussRat :=
  Quotient.lift₂
    (fun p q => qMk (gMul p.num q.num) (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne))
    (fun p₁ q₁ p₂ q₂ hp hq => qMk_sound (by
      calc
        gMul (gMul p₁.num q₁.num) (gMul p₂.den q₂.den)
            = gMul (gMul p₁.num p₂.den) (gMul q₁.num q₂.den) := gMul_swap_mid _ _ _ _
        _   = gMul (gMul p₂.num p₁.den) (gMul q₂.num q₁.den) := by rw [hp, hq]
        _   = gMul (gMul p₂.num q₂.num) (gMul p₁.den q₁.den) := gMul_swap_mid _ _ _ _))

def qInv : SnGaussRat → SnGaussRat :=
  Quotient.lift
    (fun p => if h : p.num = gZero then qZero else qMk p.den p.num h)
    (fun p q hpq => by
      by_cases hp : p.num = gZero
      · have hq0 : gMul q.num p.den = gZero := by rw [← hpq, hp, gMul_zero_left]
        have hq : q.num = gZero := by
          cases snGauss_no_zero_divisors q.num p.den hq0 with
          | inl h => exact h
          | inr hd => exact absurd hd p.den_ne
        rw [dif_pos hp, dif_pos hq]
      · have hq : q.num ≠ gZero := by
          intro hq0
          have hp0 : gMul p.num q.den = gZero := by rw [hpq, hq0, gMul_zero_left]
          cases snGauss_no_zero_divisors p.num q.den hp0 with
          | inl h => exact hp h
          | inr hd => exact q.den_ne hd
        rw [dif_neg hp, dif_neg hq]
        exact qMk_sound (by rw [gMul_comm p.den q.num, gMul_comm q.den p.num]; exact hpq.symm))

def qDiv (x y : SnGaussRat) : SnGaussRat := qMul x (qInv y)

def qConj : SnGaussRat → SnGaussRat :=
  Quotient.lift
    (fun p => qMk (gConj p.num) (gConj p.den) (fun h => p.den_ne ((gConj_eq_zero_iff _).mp h)))
    (fun p q h => qMk_sound (by
      rw [← gConj_mul, ← gConj_mul]; exact congrArg gConj h))

def qNorm (z : SnGaussRat) : SnGaussRat := qMul z (qConj z)

private theorem gNeg_mul_left (a b : SnGauss) : gMul (gNeg a) b = gNeg (gMul a b) := by
  have hz : gAdd (gMul a b) (gMul (gNeg a) b) = gZero := by
    rw [← gMul_distrib_right, gAdd_neg_right, gMul_zero_left]
  have hs := congrArg (fun u => gAdd (gNeg (gMul a b)) u) hz
  rw [← gAdd_assoc, gAdd_neg_left, gAdd_zero_left, gAdd_zero_right] at hs
  exact hs

private theorem gNeg_mul_right (a b : SnGauss) : gMul a (gNeg b) = gNeg (gMul a b) := by
  rw [gMul_comm, gNeg_mul_left, gMul_comm]

theorem qAdd_comm (x y : SnGaussRat) : qAdd x y = qAdd y x := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  exact qMk_sound (by rw [gAdd_comm (gMul p.num q.den) (gMul q.num p.den), gMul_comm q.den p.den])

theorem qAdd_zero_right (x : SnGaussRat) : qAdd x qZero = x := by
  induction x using Quotient.ind with | _ p =>
  exact qMk_sound (by
    change gMul (gAdd (gMul p.num gOne) (gMul gZero p.den)) p.den = gMul p.num (gMul p.den gOne)
    rw [gMul_one_right, gMul_zero_left, gAdd_zero_right, gMul_one_right])

theorem qAdd_zero_left (x : SnGaussRat) : qAdd qZero x = x :=
  (qAdd_comm qZero x).trans (qAdd_zero_right x)

theorem qAdd_assoc (x y z : SnGaussRat) : qAdd (qAdd x y) z = qAdd x (qAdd y z) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  induction z using Quotient.ind with | _ r =>
  apply qMk_sound
  have hnum :
      gAdd (gMul (gAdd (gMul p.num q.den) (gMul q.num p.den)) r.den) (gMul r.num (gMul p.den q.den)) =
      gAdd (gMul p.num (gMul q.den r.den)) (gMul (gAdd (gMul q.num r.den) (gMul r.num q.den)) p.den) := by
    rw [gMul_distrib_right, gMul_distrib_right, gAdd_assoc, gMul_assoc p.num q.den r.den]
    congr 1
    rw [gMul_assoc q.num p.den r.den, gMul_comm p.den r.den, ← gMul_assoc q.num r.den p.den,
        gMul_comm p.den q.den, ← gMul_assoc r.num q.den p.den]
  calc
    gMul (gAdd (gMul (gAdd (gMul p.num q.den) (gMul q.num p.den)) r.den) (gMul r.num (gMul p.den q.den)))
         (gMul p.den (gMul q.den r.den))
        = gMul (gAdd (gMul p.num (gMul q.den r.den)) (gMul (gAdd (gMul q.num r.den) (gMul r.num q.den)) p.den))
               (gMul p.den (gMul q.den r.den)) := congrArg (fun u => gMul u _) hnum
    _   = gMul (gAdd (gMul p.num (gMul q.den r.den)) (gMul (gAdd (gMul q.num r.den) (gMul r.num q.den)) p.den))
               (gMul (gMul p.den q.den) r.den) := by rw [gMul_assoc p.den q.den r.den]

theorem qAdd_neg_right (x : SnGaussRat) : qAdd x (qNeg x) = qZero := by
  induction x using Quotient.ind with | _ p =>
  apply qMk_sound
  rw [gMul_one_right, gMul_zero_left, gNeg_mul_left, gAdd_neg_right]

theorem qAdd_neg_left (x : SnGaussRat) : qAdd (qNeg x) x = qZero :=
  (qAdd_comm (qNeg x) x).trans (qAdd_neg_right x)

theorem qMul_comm (x y : SnGaussRat) : qMul x y = qMul y x := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  exact qMk_sound (by rw [gMul_comm p.num q.num, gMul_comm q.den p.den])

theorem qMul_assoc (x y z : SnGaussRat) : qMul (qMul x y) z = qMul x (qMul y z) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  induction z using Quotient.ind with | _ r =>
  exact qMk_sound (by rw [gMul_assoc p.num q.num r.num, gMul_assoc p.den q.den r.den])

theorem qMul_one_right (x : SnGaussRat) : qMul x qOne = x := by
  induction x using Quotient.ind with | _ p =>
  exact qMk_sound (by rw [gMul_one_right, gMul_one_right])

theorem qMul_one_left (x : SnGaussRat) : qMul qOne x = x :=
  (qMul_comm qOne x).trans (qMul_one_right x)

theorem qMul_zero_right (x : SnGaussRat) : qMul x qZero = qZero := by
  induction x using Quotient.ind with | _ p =>
  exact qMk_sound (by rw [gMul_zero_right, gMul_one_right, gMul_zero_left])

theorem qMul_zero_left (x : SnGaussRat) : qMul qZero x = qZero :=
  (qMul_comm qZero x).trans (qMul_zero_right x)

theorem qMul_distrib_left (x y z : SnGaussRat) :
    qMul x (qAdd y z) = qAdd (qMul x y) (qMul x z) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  induction z using Quotient.ind with | _ r =>
  apply qMk_sound
  dsimp only
  have hterm1 : gMul r.den (gMul (gMul p.den q.den) (gMul p.den r.den)) =
                gMul (gMul p.den r.den) (gMul p.den (gMul q.den r.den)) := by
    rw [gMul_comm (gMul p.den q.den) (gMul p.den r.den),
        gMul_comm r.den (gMul (gMul p.den r.den) (gMul p.den q.den)),
        gMul_assoc (gMul p.den r.den) (gMul p.den q.den) r.den,
        gMul_assoc p.den q.den r.den]
  have hterm2 : gMul q.den (gMul (gMul p.den q.den) (gMul p.den r.den)) =
                gMul (gMul p.den q.den) (gMul p.den (gMul q.den r.den)) := by
    rw [gMul_comm q.den (gMul (gMul p.den q.den) (gMul p.den r.den)),
        gMul_assoc (gMul p.den q.den) (gMul p.den r.den) q.den,
        gMul_assoc p.den r.den q.den,
        gMul_comm r.den q.den]
  rw [gMul_distrib_left, gMul_distrib_right, gMul_distrib_right]
  congr 1
  · rw [← gMul_assoc p.num q.num r.den, gMul_assoc (gMul p.num q.num) r.den _,
        hterm1, ← gMul_assoc (gMul p.num q.num) (gMul p.den r.den) _]
  · rw [← gMul_assoc p.num r.num q.den, gMul_assoc (gMul p.num r.num) q.den _,
        hterm2, ← gMul_assoc (gMul p.num r.num) (gMul p.den q.den) _]

theorem qMul_distrib_right (x y z : SnGaussRat) :
    qMul (qAdd x y) z = qAdd (qMul x z) (qMul y z) := by
  rw [qMul_comm (qAdd x y) z, qMul_distrib_left, qMul_comm z x, qMul_comm z y]

theorem qOne_ne_qZero : qOne ≠ qZero := by
  intro h
  have he := Quotient.exact h
  change gMul gOne gOne = gMul gZero gOne at he
  rw [gMul_one_right, gMul_zero_left] at he
  exact gOne_ne_gZero he

theorem qMul_inv_right (x : SnGaussRat) (hx : x ≠ qZero) : qMul x (qInv x) = qOne := by
  induction x using Quotient.ind with | _ p =>
  have hp : p.num ≠ gZero := by
    intro hp0
    apply hx
    exact qMk_sound (by rw [hp0, gMul_one_right, gMul_zero_left])
  change qMul (qMk p.num p.den p.den_ne) (if h : p.num = gZero then qZero else qMk p.den p.num h) = qOne
  rw [dif_neg hp]
  exact qMk_sound (by rw [gMul_one_right, gMul_one_left, gMul_comm p.num p.den])

theorem qMul_inv_left (x : SnGaussRat) (hx : x ≠ qZero) : qMul (qInv x) x = qOne :=
  (qMul_comm (qInv x) x).trans (qMul_inv_right x hx)

theorem snGaussRat_no_zero_divisors (x y : SnGaussRat) :
    qMul x y = qZero → x = qZero ∨ y = qZero := by
  intro h
  by_cases hx : x = qZero
  · exact Or.inl hx
  · right
    calc
      y = qMul qOne y := (qMul_one_left y).symm
      _ = qMul (qMul (qInv x) x) y := by rw [qMul_inv_left x hx]
      _ = qMul (qInv x) (qMul x y) := qMul_assoc (qInv x) x y
      _ = qMul (qInv x) qZero := by rw [h]
      _ = qZero := qMul_zero_right (qInv x)

theorem embedGauss_inj {z w : SnGauss} (h : embedGauss z = embedGauss w) : z = w := by
  have he := Quotient.exact h
  change gMul z gOne = gMul w gOne at he
  rwa [gMul_one_right, gMul_one_right] at he

theorem embedGauss_zero : embedGauss gZero = qZero := rfl
theorem embedGauss_one  : embedGauss gOne = qOne := rfl

theorem embedGauss_add (z w : SnGauss) :
    embedGauss (gAdd z w) = qAdd (embedGauss z) (embedGauss w) :=
  qMk_sound (by
    change gMul (gAdd z w) (gMul gOne gOne) = gMul (gAdd (gMul z gOne) (gMul w gOne)) gOne
    simp only [gMul_one_right])

theorem embedGauss_neg (z : SnGauss) : embedGauss (gNeg z) = qNeg (embedGauss z) := rfl

theorem embedGauss_mul (z w : SnGauss) :
    embedGauss (gMul z w) = qMul (embedGauss z) (embedGauss w) :=
  qMk_sound (by rw [gMul_one_right, gMul_one_right])

theorem qI_sq_add_one : qAdd (qMul qI qI) qOne = qZero := by
  dsimp only [qI, qOne, qZero]
  rw [← embedGauss_mul, ← embedGauss_add, gI_sq_add_one]

/-- **Resolution of the `2z = 1` boundary in `Z[i] → Q[i]`:** `2 * (1/2) = 1` inside `SnGaussRat`. -/
theorem snGaussRat_resolves_half :
    qMul qTwo qHalf = qOne :=
  qMk_sound (by
    dsimp only [qTwo, qHalf, qOne]
    rw [gMul_one_right, gMul_one_right, gMul_one_left, gMul_one_left])

theorem snGaussRat_solves_all_nonzero_div (a b : SnGaussRat) (ha : a ≠ qZero) :
    ∃ z : SnGaussRat, qMul a z = b ∧ ∀ w, qMul a w = b → w = z := by
  refine ⟨qDiv b a, ?_, ?_⟩
  · dsimp only [qDiv]
    rw [qMul_comm b (qInv a), ← qMul_assoc, qMul_inv_right a ha, qMul_one_left]
  · intro w hw
    calc
      w = qMul qOne w := (qMul_one_left w).symm
      _ = qMul (qMul (qInv a) a) w := by rw [qMul_inv_left a ha]
      _ = qMul (qInv a) (qMul a w) := qMul_assoc (qInv a) a w
      _ = qMul (qInv a) b := by rw [hw]
      _ = qDiv b a := qMul_comm (qInv a) b

/-- **Denominator rationalization (`Frac(Z[i]) ≅ Q[i]`):**
every element equals `num / embedInt d` with nonzero integer denominator `d : BalInt`. -/
theorem qRat_real_den_rep (x : SnGaussRat) :
    ∃ (num : SnGauss) (d : BalInt) (hd : embedInt d ≠ gZero),
      d ≠ bZero ∧ x = qMk num (embedInt d) hd := by
  induction x using Quotient.ind with | _ p =>
  have hd0 : gNorm p.den ≠ bZero := fun h => p.den_ne ((gNorm_eq_zero_iff p.den).mp h)
  have hde : embedInt (gNorm p.den) ≠ gZero := fun h => hd0 (embedInt_inj h)
  refine ⟨gMul p.num (gConj p.den), gNorm p.den, hde, hd0, qMk_sound ?_⟩
  rw [← gMul_conj_eq_norm p.den, gMul_comm p.den (gConj p.den), gMul_assoc]

theorem qConj_involutive (z : SnGaussRat) : qConj (qConj z) = z := by
  induction z using Quotient.ind with | _ p =>
  exact qMk_sound (by rw [gConj_involutive, gConj_involutive])

theorem qConj_add (z w : SnGaussRat) : qConj (qAdd z w) = qAdd (qConj z) (qConj w) := by
  induction z using Quotient.ind with | _ p =>
  induction w using Quotient.ind with | _ q =>
  exact qMk_sound (by rw [gConj_add, gConj_mul, gConj_mul, gConj_mul])

theorem qConj_mul (z w : SnGaussRat) : qConj (qMul z w) = qMul (qConj z) (qConj w) := by
  induction z using Quotient.ind with | _ p =>
  induction w using Quotient.ind with | _ q =>
  exact qMk_sound (by rw [gConj_mul, gConj_mul])

theorem qMul_conj_eq_norm (z : SnGaussRat) : qMul z (qConj z) = qNorm z := rfl

theorem qNorm_mul (z w : SnGaussRat) : qNorm (qMul z w) = qMul (qNorm z) (qNorm w) := by
  dsimp only [qNorm]
  rw [qConj_mul, qMul_assoc, ← qMul_assoc w (qConj z) (qConj w), qMul_comm w (qConj z),
      qMul_assoc (qConj z) w (qConj w), ← qMul_assoc z (qConj z) _]

theorem qNorm_eq_zero_iff (z : SnGaussRat) : qNorm z = qZero ↔ z = qZero := by
  constructor
  · intro h
    cases snGaussRat_no_zero_divisors z (qConj z) h with
    | inl hz => exact hz
    | inr hc =>
        have hcc := congrArg qConj hc
        rw [qConj_involutive] at hcc
        exact hcc.trans (congrArg embedGauss (snGauss_ext rfl rfl))
  · intro h; rw [h, qNorm, qMul_zero_left]

/-! ## 5.3 Universal Property of Localization and Declared Comparison Class

The universal property uses a supplied Gaussian ring homomorphism and inverse
witnesses for the images of nonzero denominators. Its uniqueness statement
fixes that homomorphism. It does not assert uniqueness among arbitrary maps
with a different preserved Gaussian embedding.
-/

def snGaussRatRing : CommRingStruct SnGaussRat where
  zero      := qZero
  one       := qOne
  add       := qAdd
  neg       := qNeg
  mul       := qMul
  zero_add  := qAdd_zero_left
  add_zero  := qAdd_zero_right
  add_assoc := qAdd_assoc
  add_comm  := qAdd_comm
  add_neg   := qAdd_neg_right
  neg_add   := qAdd_neg_left
  one_mul   := qMul_one_left
  mul_one   := qMul_one_right
  mul_assoc := qMul_assoc
  mul_comm  := qMul_comm
  distrib_l := qMul_distrib_left
  distrib_r := qMul_distrib_right

/-- Constructive universal property of the localization `SnGauss → SnGaussRat` (zero `Classical.choice`). -/
theorem snGaussRat_universal_property {T : Type} (R : CommRingStruct T)
    (φ : SnGauss → T)
    (h0 : φ gZero = R.zero) (h1 : φ gOne = R.one)
    (hadd : ∀ a b, φ (gAdd a b) = R.add (φ a) (φ b))
    (hmul : ∀ a b, φ (gMul a b) = R.mul (φ a) (φ b))
    (inv : (d : SnGauss) → d ≠ gZero → T)
    (hinv : ∀ d hd, R.mul (φ d) (inv d hd) = R.one) :
    ∃ Φ : SnGaussRat → T,
      (Φ qZero = R.zero ∧ Φ qOne = R.one) ∧
      (∀ x y, Φ (qAdd x y) = R.add (Φ x) (Φ y)) ∧
      (∀ x y, Φ (qMul x y) = R.mul (Φ x) (Φ y)) ∧
      (∀ a, Φ (embedGauss a) = φ a) ∧
      (∀ Ψ : SnGaussRat → T,
        (∀ x y, Ψ (qAdd x y) = R.add (Ψ x) (Ψ y)) →
        (∀ x y, Ψ (qMul x y) = R.mul (Ψ x) (Ψ y)) →
        (∀ a, Ψ (embedGauss a) = φ a) →
        ∀ z, Ψ z = Φ z) := by
  have hinv_comm : ∀ d hd, R.mul (inv d hd) (φ d) = R.one := fun d hd =>
    (R.mul_comm _ _).trans (hinv d hd)
  let Φ : SnGaussRat → T :=
    Quotient.lift
      (fun p => R.mul (φ p.num) (inv p.den p.den_ne))
      (fun p q h => by
        have hm := congrArg φ h
        rw [hmul, hmul] at hm
        calc
          R.mul (φ p.num) (inv p.den p.den_ne)
              = R.mul (R.mul (φ p.num) (inv p.den p.den_ne)) R.one := (R.mul_one _).symm
          _   = R.mul (R.mul (φ p.num) (inv p.den p.den_ne)) (R.mul (φ q.den) (inv q.den q.den_ne)) := by
                  rw [hinv q.den q.den_ne]
          _   = R.mul (R.mul (φ p.num) (φ q.den)) (R.mul (inv p.den p.den_ne) (inv q.den q.den_ne)) := by
                  rw [R.mul_assoc, ← R.mul_assoc (inv p.den p.den_ne) (φ q.den) _,
                      R.mul_comm (inv p.den p.den_ne) (φ q.den),
                      R.mul_assoc (φ q.den) (inv p.den p.den_ne) _, ← R.mul_assoc]
          _   = R.mul (R.mul (φ q.num) (φ p.den)) (R.mul (inv p.den p.den_ne) (inv q.den q.den_ne)) := by
                  rw [hm]
          _   = R.mul (φ q.num) (R.mul (R.mul (φ p.den) (inv p.den p.den_ne)) (inv q.den q.den_ne)) := by
                  rw [R.mul_assoc (φ q.num) (φ p.den) _, ← R.mul_assoc (φ p.den) (inv p.den p.den_ne) _]
          _   = R.mul (φ q.num) (inv q.den q.den_ne) := by rw [hinv p.den p.den_ne, R.one_mul])
  have hΦemb : ∀ a, Φ (embedGauss a) = φ a := by
    intro a
    change R.mul (φ a) (inv gOne gOne_ne_gZero) = φ a
    have hone_inv : inv gOne gOne_ne_gZero = R.one := by
      have hi := hinv gOne gOne_ne_gZero
      rwa [h1, R.one_mul] at hi
    rw [hone_inv, R.mul_one]
  have hΦzero : Φ qZero = R.zero := (hΦemb gZero).trans h0
  have hΦone : Φ qOne = R.one := (hΦemb gOne).trans h1
  have hΦmul : ∀ x y, Φ (qMul x y) = R.mul (Φ x) (Φ y) := by
    intro x y
    induction x using Quotient.ind with | _ p =>
    induction y using Quotient.ind with | _ q =>
    change R.mul (φ (gMul p.num q.num)) (inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)) =
           R.mul (R.mul (φ p.num) (inv p.den p.den_ne)) (R.mul (φ q.num) (inv q.den q.den_ne))
    have hinv_mul : inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne) =
                    R.mul (inv p.den p.den_ne) (inv q.den q.den_ne) := by
      let iPQ := inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)
      let iP := inv p.den p.den_ne
      let iQ := inv q.den q.den_ne
      have hm : R.mul (R.mul (φ p.den) (φ q.den)) iPQ = R.one := by
        rw [← hmul]; exact hinv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)
      calc
        iPQ = R.mul R.one iPQ := (R.one_mul iPQ).symm
        _   = R.mul (R.mul iP (φ p.den)) iPQ := by rw [hinv_comm p.den p.den_ne]
        _   = R.mul iP (R.mul (φ p.den) iPQ) := R.mul_assoc _ _ _
        _   = R.mul iP (R.mul (R.mul R.one (φ p.den)) iPQ) := by rw [R.one_mul]
        _   = R.mul iP (R.mul (R.mul (R.mul iQ (φ q.den)) (φ p.den)) iPQ) := by rw [hinv_comm q.den q.den_ne]
        _   = R.mul iP (R.mul (R.mul iQ (R.mul (φ q.den) (φ p.den))) iPQ) := by
                rw [R.mul_assoc iQ (φ q.den) (φ p.den)]
        _   = R.mul iP (R.mul iQ (R.mul (R.mul (φ p.den) (φ q.den)) iPQ)) := by
                rw [R.mul_comm (φ q.den) (φ p.den), R.mul_assoc iQ (R.mul (φ p.den) (φ q.den)) iPQ]
        _   = R.mul (R.mul iP iQ) (R.mul (R.mul (φ p.den) (φ q.den)) iPQ) := (R.mul_assoc _ _ _).symm
        _   = R.mul iP iQ := by rw [hm, R.mul_one]
    rw [hmul, hinv_mul, R.mul_assoc, ← R.mul_assoc (φ q.num) (inv p.den p.den_ne) _,
        R.mul_comm (φ q.num) (inv p.den p.den_ne),
        R.mul_assoc (inv p.den p.den_ne) (φ q.num) _, ← R.mul_assoc]
  have hΦadd : ∀ x y, Φ (qAdd x y) = R.add (Φ x) (Φ y) := by
    intro x y
    induction x using Quotient.ind with | _ p =>
    induction y using Quotient.ind with | _ q =>
    change R.mul (φ (gAdd (gMul p.num q.den) (gMul q.num p.den)))
                 (inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)) =
           R.add (R.mul (φ p.num) (inv p.den p.den_ne)) (R.mul (φ q.num) (inv q.den q.den_ne))
    have h1x : R.mul (φ (gMul p.num q.den)) (inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)) =
               R.mul (φ p.num) (inv p.den p.den_ne) := by
      have hq : qMk (gMul p.num q.den) (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne) =
                qMk p.num p.den p.den_ne :=
        qMk_sound (by rw [gMul_assoc, gMul_comm q.den p.den])
      have hc := congrArg Φ hq
      exact hc
    have h2x : R.mul (φ (gMul q.num p.den)) (inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)) =
               R.mul (φ q.num) (inv q.den q.den_ne) := by
      have hq : qMk (gMul q.num p.den) (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne) =
                qMk q.num q.den q.den_ne :=
        qMk_sound (by rw [gMul_assoc, gMul_comm p.den q.den])
      have hc := congrArg Φ hq
      exact hc
    rw [hadd, R.distrib_r, h1x, h2x]
  refine ⟨Φ, ⟨hΦzero, hΦone⟩, hΦadd, hΦmul, hΦemb, ?_⟩
  intro Ψ hΨadd hΨmul hΨemb z
  induction z using Quotient.ind with | _ p =>
  have hp_eq : qMk p.num p.den p.den_ne =
               qMul (embedGauss p.num) (qMk gOne p.den p.den_ne) :=
    qMk_sound (by rw [gMul_one_right, gMul_one_left])
  have hp_inv : qMul (embedGauss p.den) (qMk gOne p.den p.den_ne) = qOne :=
    qMk_sound (by
      change gMul (gMul p.den gOne) gOne = gMul gOne (gMul gOne p.den)
      rw [gMul_one_right, gMul_one_right, gMul_one_left, gMul_one_left])
  have hΨ_one : Ψ qOne = R.one := (hΨemb gOne).trans h1
  have hΨ_inv : Ψ (qMk gOne p.den p.den_ne) = inv p.den p.den_ne := by
    have hm := congrArg Ψ hp_inv
    rw [hΨmul, hΨemb, hΨ_one] at hm
    calc
      Ψ (qMk gOne p.den p.den_ne)
          = R.mul R.one (Ψ (qMk gOne p.den p.den_ne)) := (R.one_mul _).symm
      _   = R.mul (R.mul (inv p.den p.den_ne) (φ p.den)) (Ψ (qMk gOne p.den p.den_ne)) := by
              rw [hinv_comm p.den p.den_ne]
      _   = R.mul (inv p.den p.den_ne) (R.mul (φ p.den) (Ψ (qMk gOne p.den p.den_ne))) :=
              R.mul_assoc _ _ _
      _   = inv p.den p.den_ne := by rw [hm, R.mul_one]
  calc
    Ψ (Quotient.mk qSetoid p)
        = Ψ (qMul (embedGauss p.num) (qMk gOne p.den p.den_ne)) := congrArg Ψ hp_eq
    _   = R.mul (Ψ (embedGauss p.num)) (Ψ (qMk gOne p.den p.den_ne)) := hΨmul _ _
    _   = R.mul (φ p.num) (inv p.den p.den_ne) := by rw [hΨemb, hΨ_inv]

/-! ### Declared Demand Basis `B_GaussRat = {Q_hom, Q_inj, Q_inv, Q_gen}`

`GaussLocExtension` includes an inverse function as data. The four countermodels
test omission of these bundled conditions within that comparison class;
they do not establish a globally shortest axiom system.
-/

structure GaussLocExtension where
  T   : Type
  R   : CommRingStruct T
  ι   : SnGauss → T
  inv : SnGauss → T

def Q_hom (E : GaussLocExtension) : Prop :=
  E.ι gZero = E.R.zero ∧
  E.ι gOne = E.R.one ∧
  (∀ a b, E.ι (gAdd a b) = E.R.add (E.ι a) (E.ι b)) ∧
  (∀ a b, E.ι (gMul a b) = E.R.mul (E.ι a) (E.ι b))

def Q_inj (E : GaussLocExtension) : Prop :=
  ∀ a b, E.ι a = E.ι b → a = b

def Q_inv (E : GaussLocExtension) : Prop :=
  ∀ d, d ≠ gZero → E.R.mul (E.ι d) (E.inv d) = E.R.one

def Q_gen (E : GaussLocExtension) : Prop :=
  ∀ x : E.T, ∃ n d : SnGauss, d ≠ gZero ∧ E.R.mul x (E.ι d) = E.ι n

theorem bGaussRat_sufficient (E : GaussLocExtension)
    (hHom : Q_hom E) (hInj : Q_inj E) (hInv : Q_inv E) (hGen : Q_gen E) :
    ∃ Φ : SnGaussRat → E.T,
      (∀ x y, Φ (qAdd x y) = E.R.add (Φ x) (Φ y)) ∧
      (∀ x y, Φ (qMul x y) = E.R.mul (Φ x) (Φ y)) ∧
      (∀ a, Φ (embedGauss a) = E.ι a) ∧
      (∀ z w, Φ z = Φ w → z = w) ∧
      (∀ y : E.T, ∃ z : SnGaussRat, Φ z = y) := by
  obtain ⟨Φ, ⟨hΦ0, _⟩, hΦadd, hΦmul, hΦemb, _⟩ :=
    snGaussRat_universal_property E.R E.ι hHom.1 hHom.2.1 hHom.2.2.1 hHom.2.2.2
      (fun d _ => E.inv d) (fun d hd => hInv d hd)
  have hnegΦ : ∀ u, Φ (qNeg u) = E.R.neg (Φ u) := by
    intro u
    have hz : E.R.add (Φ u) (Φ (qNeg u)) = E.R.zero := by
      rw [← hΦadd, qAdd_neg_right, hΦ0]
    have hs := congrArg (E.R.add (E.R.neg (Φ u))) hz
    rw [← E.R.add_assoc, E.R.neg_add, E.R.zero_add, E.R.add_zero] at hs
    exact hs
  have hΦsub : ∀ u v, Φ (qSub u v) = E.R.add (Φ u) (E.R.neg (Φ v)) := fun u v => by
    dsimp only [qSub]; rw [hΦadd, hnegΦ]
  refine ⟨Φ, hΦadd, hΦmul, hΦemb, ?_, ?_⟩
  · intro z w hzw
    have hdiff0 : Φ (qSub z w) = E.R.zero := by
      rw [hΦsub, hzw, E.R.add_neg]
    generalize hq : qSub z w = dq at hdiff0
    have hp0_iff : ∀ u : SnGaussRat, Φ u = E.R.zero → u = qZero := by
      intro u hu
      induction u using Quotient.ind with | _ p =>
      have hnum0 : Φ (embedGauss p.num) = E.R.zero := by
        have hd : qMul (qMk p.num p.den p.den_ne) (embedGauss p.den) = embedGauss p.num :=
          qMk_sound (by
            change gMul (gMul p.num p.den) gOne = gMul p.num (gMul p.den gOne)
            rw [gMul_one_right, gMul_one_right])
        have hc := congrArg Φ hd
        rw [hΦmul] at hc
        change E.R.mul (Φ (Quotient.mk qSetoid p)) (Φ (embedGauss p.den)) = Φ (embedGauss p.num) at hc
        rw [hu] at hc
        have hzm : E.R.mul E.R.zero (Φ (embedGauss p.den)) = E.R.zero := by
          have h1 : E.R.mul (E.R.add E.R.zero E.R.zero) (Φ (embedGauss p.den)) =
                    E.R.add (E.R.mul E.R.zero (Φ (embedGauss p.den)))
                            (E.R.mul E.R.zero (Φ (embedGauss p.den))) := E.R.distrib_r _ _ _
          rw [E.R.zero_add] at h1
          have h2 := congrArg (fun v => E.R.add v (E.R.neg (E.R.mul E.R.zero (Φ (embedGauss p.den))))) h1
          rw [E.R.add_neg, E.R.add_assoc, E.R.add_neg, E.R.add_zero] at h2
          exact h2.symm
        rw [hzm] at hc
        exact hc.symm
      rw [hΦemb, ← hHom.1] at hnum0
      have hp0 : p.num = gZero := hInj _ _ hnum0
      exact qMk_sound (by rw [hp0, gMul_zero_left, gMul_zero_left])
    have hdz : qSub z w = qZero := by rw [hq]; exact hp0_iff dq hdiff0
    have hs := congrArg (fun u => qAdd u w) hdz
    dsimp only [qSub] at hs
    rw [qAdd_assoc, qAdd_neg_left, qAdd_zero_right, qAdd_zero_left] at hs
    exact hs
  · intro y
    obtain ⟨n, d, hd, hyd⟩ := hGen y
    refine ⟨qMk n d hd, ?_⟩
    have hm : E.R.mul (Φ (qMk n d hd)) (E.ι d) = E.ι n := by
      rw [← hΦemb d, ← hΦmul]
      have hq : qMul (qMk n d hd) (embedGauss d) = embedGauss n :=
        qMk_sound (by rw [gMul_one_right, gMul_one_right, gMul_comm n d])
      rw [hq, hΦemb]
    have hmul_inv : E.R.mul (Φ (qMk n d hd)) (E.R.mul (E.ι d) (E.inv d)) =
                    E.R.mul y (E.R.mul (E.ι d) (E.inv d)) := by
      rw [← E.R.mul_assoc, hm, ← E.R.mul_assoc, hyd]
    rwa [hInv d hd, E.R.mul_one, E.R.mul_one] at hmul_inv

/-- Countermodel Q1 (drop `Q_inv`): `SnGauss` itself (`2` has no inverse by `snGauss_no_half`). -/
def cmQRatGauss : GaussLocExtension where
  T   := SnGauss
  R   := snGaussRing
  ι   := id
  inv := fun _ => gOne

theorem cm_qrat_drop_inv_gauss :
    Q_hom cmQRatGauss ∧ Q_inj cmQRatGauss ∧ ¬ Q_inv cmQRatGauss ∧ Q_gen cmQRatGauss := by
  refine ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ h => h, ?_, ?_⟩
  · intro hInv
    have h2 := hInv (embedInt bTwo) gTwo_ne_gZero
    exact snGauss_no_half ⟨cmQRatGauss.inv (embedInt bTwo), h2⟩
  · intro x
    refine ⟨x, gOne, gOne_ne_gZero, gMul_one_right x⟩

/-- Countermodel Q2 (drop `Q_inj`): zero ring `Unit` (forced under `Q_hom ∧ Q_inv` if `ι` collapses a nonzero element). -/
def unitRing : CommRingStruct Unit where
  zero := (); one := ()
  add := fun _ _ => (); neg := fun _ => (); mul := fun _ _ => ()
  zero_add := fun () => rfl; add_zero := fun () => rfl
  add_assoc := fun _ _ _ => rfl; add_comm := fun _ _ => rfl
  add_neg := fun _ => rfl; neg_add := fun _ => rfl
  one_mul := fun () => rfl; mul_one := fun () => rfl
  mul_assoc := fun _ _ _ => rfl; mul_comm := fun _ _ => rfl
  distrib_l := fun _ _ _ => rfl; distrib_r := fun _ _ _ => rfl

def cmQRatUnit : GaussLocExtension where
  T   := Unit
  R   := unitRing
  ι   := fun _ => ()
  inv := fun _ => ()

theorem cm_qrat_drop_inj_zero_ring :
    Q_hom cmQRatUnit ∧ ¬ Q_inj cmQRatUnit ∧ Q_inv cmQRatUnit ∧ Q_gen cmQRatUnit := by
  refine ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_, fun _ _ => rfl, ?_⟩
  · intro hInj
    exact gOne_ne_gZero (hInj gOne gZero rfl)
  · intro x; cases x; exact ⟨gZero, gOne, gOne_ne_gZero, rfl⟩

/-- Countermodel Q3 (drop `Q_gen`): product ring `SnGaussRat × SnGaussRat` misses `(qOne, qZero)`. -/
def prodGaussRatRing : CommRingStruct (SnGaussRat × SnGaussRat) where
  zero      := (qZero, qZero)
  one       := (qOne, qOne)
  add       := fun x y => (qAdd x.1 y.1, qAdd x.2 y.2)
  neg       := fun x => (qNeg x.1, qNeg x.2)
  mul       := fun x y => (qMul x.1 y.1, qMul x.2 y.2)
  zero_add  := fun ⟨a, b⟩ => Prod.ext (qAdd_zero_left a) (qAdd_zero_left b)
  add_zero  := fun ⟨a, b⟩ => Prod.ext (qAdd_zero_right a) (qAdd_zero_right b)
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (qAdd_assoc a1 a2 a3) (qAdd_assoc b1 b2 b3)
  add_comm  := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (qAdd_comm a1 a2) (qAdd_comm b1 b2)
  add_neg   := fun ⟨a, b⟩ => Prod.ext (qAdd_neg_right a) (qAdd_neg_right b)
  neg_add   := fun ⟨a, b⟩ => Prod.ext (qAdd_neg_left a) (qAdd_neg_left b)
  one_mul   := fun ⟨a, b⟩ => Prod.ext (qMul_one_left a) (qMul_one_left b)
  mul_one   := fun ⟨a, b⟩ => Prod.ext (qMul_one_right a) (qMul_one_right b)
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (qMul_assoc a1 a2 a3) (qMul_assoc b1 b2 b3)
  mul_comm  := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (qMul_comm a1 a2) (qMul_comm b1 b2)
  distrib_l := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (qMul_distrib_left a1 a2 a3) (qMul_distrib_left b1 b2 b3)
  distrib_r := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (qMul_distrib_right a1 a2 a3) (qMul_distrib_right b1 b2 b3)

def cmQRatProd : GaussLocExtension where
  T   := SnGaussRat × SnGaussRat
  R   := prodGaussRatRing
  ι   := fun z => (embedGauss z, embedGauss z)
  inv := fun d => (qInv (embedGauss d), qInv (embedGauss d))

theorem cm_qrat_drop_gen_prod :
    Q_hom cmQRatProd ∧ Q_inj cmQRatProd ∧ Q_inv cmQRatProd ∧ ¬ Q_gen cmQRatProd := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b; exact Prod.ext (embedGauss_add a b) (embedGauss_add a b)
  · intro a b; exact Prod.ext (embedGauss_mul a b) (embedGauss_mul a b)
  · intro a b h; exact embedGauss_inj (congrArg Prod.fst h)
  · intro d hd
    have hne : embedGauss d ≠ qZero := fun h => hd (embedGauss_inj h)
    exact Prod.ext (qMul_inv_right _ hne) (qMul_inv_right _ hne)
  · intro hGen
    obtain ⟨n, d, hd, hEq⟩ := hGen (qOne, qZero)
    have h1 : embedGauss d = embedGauss n := by
      have hf := congrArg Prod.fst hEq
      simpa [cmQRatProd, prodGaussRatRing, qMul_one_left] using hf
    have h2 : qZero = embedGauss n := by
      have hs := congrArg Prod.snd hEq
      simpa [cmQRatProd, prodGaussRatRing, qMul_zero_left] using hs
    have hd0 : embedGauss d = qZero := h1.trans h2.symm
    exact hd (embedGauss_inj hd0)

/-- Countermodel Q4 (drop `Q_hom`): swap `gOne` and `gNeg gOne` (keeping `gZero` fixed so `Q_inv` still holds). -/
def swapGaussOneNegOne (z : SnGauss) : SnGauss :=
  if z = gOne then gNeg gOne else if z = gNeg gOne then gOne else z

theorem swapGaussOneNegOne_involutive (z : SnGauss) :
    swapGaussOneNegOne (swapGaussOneNegOne z) = z := by
  dsimp only [swapGaussOneNegOne]
  have hne : gNeg gOne ≠ gOne := by
    intro h
    have hr := congrArg (fun u => balIntToInt u.re) h
    have h1 : balIntToInt (gNeg gOne).re = -1 := rfl
    have h2 : balIntToInt gOne.re = 1 := rfl
    rw [h1, h2] at hr
    omega
  by_cases h1 : z = gOne
  · subst h1; rw [if_pos rfl, if_neg hne, if_pos rfl]
  · rw [if_neg h1]
    by_cases h2 : z = gNeg gOne
    · subst h2; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h2, if_neg h1, if_neg h2]

theorem swapGaussOneNegOne_ne_zero {z : SnGauss} (hz : z ≠ gZero) :
    swapGaussOneNegOne z ≠ gZero := by
  dsimp only [swapGaussOneNegOne]
  split
  · intro h
    have hr := congrArg (fun u => balIntToInt u.re) h
    have h1 : balIntToInt (gNeg gOne).re = -1 := rfl
    have h0 : balIntToInt gZero.re = 0 := rfl
    rw [h1, h0] at hr; omega
  · split
    · exact gOne_ne_gZero
    · exact hz

def cmQRatSwappedHom : GaussLocExtension where
  T   := SnGaussRat
  R   := snGaussRatRing
  ι   := fun z => embedGauss (swapGaussOneNegOne z)
  inv := fun d => qInv (embedGauss (swapGaussOneNegOne d))

theorem cm_qrat_drop_hom_swapped :
    ¬ Q_hom cmQRatSwappedHom ∧ Q_inj cmQRatSwappedHom ∧
    Q_inv cmQRatSwappedHom ∧ Q_gen cmQRatSwappedHom := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hHom
    have hsw : swapGaussOneNegOne gOne = gNeg gOne := if_pos rfl
    have h1 : embedGauss (gNeg gOne) = qOne := by
      simpa [cmQRatSwappedHom, hsw, snGaussRatRing] using hHom.2.1
    have hre := congrArg (fun u => balIntToInt u.re) (embedGauss_inj h1)
    have ha : balIntToInt (gNeg gOne).re = -1 := rfl
    have hb : balIntToInt gOne.re = 1 := rfl
    rw [ha, hb] at hre; omega
  · intro a b h
    have he := congrArg swapGaussOneNegOne (embedGauss_inj h)
    rwa [swapGaussOneNegOne_involutive, swapGaussOneNegOne_involutive] at he
  · intro d hd
    have hne : embedGauss (swapGaussOneNegOne d) ≠ qZero := fun h =>
      swapGaussOneNegOne_ne_zero hd (embedGauss_inj h)
    exact qMul_inv_right _ hne
  · intro x
    induction x using Quotient.ind with | _ p =>
    refine ⟨swapGaussOneNegOne p.num, swapGaussOneNegOne p.den, swapGaussOneNegOne_ne_zero p.den_ne, ?_⟩
    dsimp only [cmQRatSwappedHom, snGaussRatRing]
    rw [swapGaussOneNegOne_involutive, swapGaussOneNegOne_involutive]
    exact qMk_sound (by rw [gMul_one_right, gMul_one_right, gMul_comm p.num p.den])

/-! ## 5.4 Canonical Reduced Representation and Explicit Encodings (`Q1`, `Q2`)

The five-glyph and two-glyph encoders below are injective constructions.
Absence of one half from the Gaussian integer image does not by itself prove
a positive fresh-glyph minimum; such a minimum needs a declared rival class
of grammars and readers with the relevant semantic restrictions.
-/

theorem gNorm_toInt_pos {d : SnGauss} (hd : d ≠ gZero) :
    0 < balIntToInt (gNorm d) := by
  obtain ⟨m1, hm1⟩ := bMul_self_eq_embedTally d.re
  obtain ⟨m2, hm2⟩ := bMul_self_eq_embedTally d.im
  have hnorm : gNorm d = embedTally (tAdd m1 m2) := by
    dsimp only [gNorm]
    rw [hm1, hm2, embedTally_add]
  have hne : gNorm d ≠ bZero := fun h => hd ((gNorm_eq_zero_iff d).mp h)
  have hnt : balIntToInt (gNorm d) ≠ 0 := by
    intro hz
    exact hne (by rw [← intToBalInt_balIntToInt (gNorm d), hz]; rfl)
  rw [hnorm, balIntToInt_embed]
  have h0 : 0 ≤ (tallyToNat (tAdd m1 m2) : Int) := Int.natCast_nonneg _
  rw [hnorm, balIntToInt_embed] at hnt
  omega

private theorem int_dvd_of_nat_dvd_natAbs {g : Nat} {a : Int} (h : g ∣ a.natAbs) :
    (g : Int) ∣ a := by
  cases a with
  | ofNat n =>
      rcases h with ⟨k, hk⟩
      have hna : (Int.ofNat n).natAbs = n := rfl
      rw [hna] at hk
      exact ⟨(k : Int), by change (n : Int) = (g : Int) * (k : Int); rw [hk, Int.natCast_mul]⟩
  | negSucc n =>
      rcases h with ⟨k, hk⟩
      refine ⟨-(k : Int), ?_⟩
      change -((n + 1 : Nat) : Int) = (g : Int) * -(k : Int)
      have hna : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [hna] at hk
      rw [Int.mul_neg, ← Int.natCast_mul, ← hk]

private theorem int_natAbs_ediv_of_dvd {a : Int} {g : Nat} (hg : 0 < g) (h : g ∣ a.natAbs) :
    (a / (g : Int)).natAbs = a.natAbs / g := by
  have hdvd : (g : Int) ∣ a := int_dvd_of_nat_dvd_natAbs h
  have hmul : (a / (g : Int)) * (g : Int) = a := Int.ediv_mul_cancel hdvd
  have hna := congrArg Int.natAbs hmul
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hna
  exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hg) hna

private theorem int_mul_cancel_right {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp hsub with
  | inl hab => omega
  | inr hc0 => exact absurd hc0 hc

private theorem nat_gcd_double_mul_right (a b c k : Nat) :
    Nat.gcd (Nat.gcd (a * k) (b * k)) (c * k) = Nat.gcd (Nat.gcd a b) c * k := by
  rw [Nat.gcd_mul_right a k b, Nat.gcd_mul_right (Nat.gcd a b) k c]

private theorem nat_gcd_reduce_one {a b c : Nat} (hc : 0 < c) :
    let g := Nat.gcd (Nat.gcd a b) c
    Nat.gcd (Nat.gcd (a / g) (b / g)) (c / g) = 1 := by
  intro g
  have hg_pos : 0 < g := by
    by_cases h0 : g = 0
    · have hc0 := (Nat.gcd_eq_zero_iff.mp h0).2
      omega
    · exact Nat.pos_of_ne_zero h0
  have hdvd_ab : g ∣ Nat.gcd a b := Nat.gcd_dvd_left _ c
  have hdvd_a : g ∣ a := Nat.dvd_trans hdvd_ab (Nat.gcd_dvd_left a b)
  have hdvd_b : g ∣ b := Nat.dvd_trans hdvd_ab (Nat.gcd_dvd_right a b)
  have hdvd_c : g ∣ c := Nat.gcd_dvd_right _ c
  have hmul : Nat.gcd (Nat.gcd (a / g) (b / g)) (c / g) * g = 1 * g := by
    rw [← nat_gcd_double_mul_right (a / g) (b / g) (c / g) g]
    rw [Nat.div_mul_cancel hdvd_a, Nat.div_mul_cancel hdvd_b, Nat.div_mul_cancel hdvd_c]
    exact (Nat.one_mul g).symm
  exact Nat.eq_of_mul_eq_mul_right hg_pos hmul

def gaussRatCanonTuple (p : GaussFracRaw) : Int × Int × Nat :=
  let z' := gMul p.num (gConj p.den)
  let r  := balIntToInt z'.re
  let j  := balIntToInt z'.im
  let d  := Int.natAbs (balIntToInt (gNorm p.den))
  let g  := Nat.gcd (Nat.gcd r.natAbs j.natAbs) d
  (r / (g : Int), j / (g : Int), d / g)

theorem gaussRatCanonTuple_respects {p q : GaussFracRaw} (hpq : qEquiv p q) :
    gaussRatCanonTuple p = gaussRatCanonTuple q := by
  dsimp only [gaussRatCanonTuple]
  -- Cross-multiply equivalence by conjugates to relate rationalized forms.
  have hcross : gMul (gMul p.num (gConj p.den)) (embedInt (gNorm q.den)) =
                gMul (gMul q.num (gConj q.den)) (embedInt (gNorm p.den)) := by
    calc
      gMul (gMul p.num (gConj p.den)) (embedInt (gNorm q.den))
          = gMul (gMul p.num (gConj p.den)) (gMul q.den (gConj q.den)) := by rw [gMul_conj_eq_norm q.den]
      _   = gMul (gMul p.num q.den) (gMul (gConj p.den) (gConj q.den)) := gMul_swap_mid _ _ _ _
      _   = gMul (gMul q.num p.den) (gMul (gConj q.den) (gConj p.den)) := by
              rw [hpq, gMul_comm (gConj p.den) (gConj q.den)]
      _   = gMul (gMul q.num (gConj q.den)) (gMul p.den (gConj p.den)) := gMul_swap_mid _ _ _ _
      _   = gMul (gMul q.num (gConj q.den)) (embedInt (gNorm p.den)) := by rw [gMul_conj_eq_norm p.den]
  let zp := gMul p.num (gConj p.den)
  let zq := gMul q.num (gConj q.den)
  let dpPos := gNorm_toInt_pos p.den_ne
  let dqPos := gNorm_toInt_pos q.den_ne
  let dp : Nat := Int.natAbs (balIntToInt (gNorm p.den))
  let dq : Nat := Int.natAbs (balIntToInt (gNorm q.den))
  have hdp_cast : (dp : Int) = balIntToInt (gNorm p.den) := Int.natAbs_of_nonneg (Int.le_of_lt dpPos)
  have hdq_cast : (dq : Int) = balIntToInt (gNorm q.den) := Int.natAbs_of_nonneg (Int.le_of_lt dqPos)
  have hdp_pos : 0 < dp := by omega
  have hdq_pos : 0 < dq := by omega
  have hre : balIntToInt zp.re * (dq : Int) = balIntToInt zq.re * (dp : Int) := by
    have hc := congrArg (fun z => balIntToInt z.re) hcross
    change balIntToInt (bSub (bMul zp.re (gNorm q.den)) (bMul zp.im bZero)) =
           balIntToInt (bSub (bMul zq.re (gNorm p.den)) (bMul zq.im bZero)) at hc
    have h0 : bNeg (bMul zp.im bZero) = bZero := by rw [bMul_zero_right]; rfl
    have h1 : bNeg (bMul zq.im bZero) = bZero := by rw [bMul_zero_right]; rfl
    dsimp only [bSub] at hc
    rw [h0, h1, bAdd_zero_right, bAdd_zero_right, balIntToInt_mul, balIntToInt_mul] at hc
    rwa [← hdq_cast, ← hdp_cast] at hc
  have him : balIntToInt zp.im * (dq : Int) = balIntToInt zq.im * (dp : Int) := by
    have hc := congrArg (fun z => balIntToInt z.im) hcross
    change balIntToInt (bAdd (bMul zp.re bZero) (bMul zp.im (gNorm q.den))) =
           balIntToInt (bAdd (bMul zq.re bZero) (bMul zq.im (gNorm p.den))) at hc
    rw [bMul_zero_right, bMul_zero_right, bAdd_zero_left, bAdd_zero_left,
        balIntToInt_mul, balIntToInt_mul] at hc
    rwa [← hdq_cast, ← hdp_cast] at hc
  let gp := Nat.gcd (Nat.gcd (balIntToInt zp.re).natAbs (balIntToInt zp.im).natAbs) dp
  let gq := Nat.gcd (Nat.gcd (balIntToInt zq.re).natAbs (balIntToInt zq.im).natAbs) dq
  have hgp_pos : 0 < gp := by
    by_cases h0 : gp = 0
    · have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    · exact Nat.pos_of_ne_zero h0
  have hgq_pos : 0 < gq := by
    by_cases h0 : gq = 0
    · have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    · exact Nat.pos_of_ne_zero h0
  have hdvd_p_re : (gp : Int) ∣ balIntToInt zp.re :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_left _ _))
  have hdvd_p_im : (gp : Int) ∣ balIntToInt zp.im :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_right _ _))
  have hdvd_p_d  : gp ∣ dp := Nat.gcd_dvd_right _ dp
  have hdvd_q_re : (gq : Int) ∣ balIntToInt zq.re :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dq) (Nat.gcd_dvd_left _ _))
  have hdvd_q_im : (gq : Int) ∣ balIntToInt zq.im :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dq) (Nat.gcd_dvd_right _ _))
  have hdvd_q_d  : gq ∣ dq := Nat.gcd_dvd_right _ dq
  let rp' := balIntToInt zp.re / (gp : Int)
  let jp' := balIntToInt zp.im / (gp : Int)
  let dp' := dp / gp
  let rq' := balIntToInt zq.re / (gq : Int)
  let jq' := balIntToInt zq.im / (gq : Int)
  let dq' := dq / gq
  have hre' : rp' * (dq' : Int) = rq' * (dp' : Int) := by
    have hmul : (rp' * (dq' : Int)) * ((gp : Int) * (gq : Int)) =
                (rq' * (dp' : Int)) * ((gp : Int) * (gq : Int)) := by
      calc
        (rp' * (dq' : Int)) * ((gp : Int) * (gq : Int))
            = (rp' * (gp : Int)) * ((dq' : Int) * (gq : Int)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (dq' : Int) (gp : Int) (gq : Int),
                    Int.mul_comm (dq' : Int) (gp : Int), Int.mul_assoc (gp : Int) (dq' : Int) _,
                    ← Int.mul_assoc]
        _   = balIntToInt zp.re * (dq : Int) := by
                rw [Int.ediv_mul_cancel hdvd_p_re, ← Int.natCast_mul, Nat.div_mul_cancel hdvd_q_d]
        _   = balIntToInt zq.re * (dp : Int) := hre
        _   = (rq' * (gq : Int)) * ((dp' : Int) * (gp : Int)) := by
                rw [Int.ediv_mul_cancel hdvd_q_re, ← Int.natCast_mul, Nat.div_mul_cancel hdvd_p_d]
        _   = (rq' * (dp' : Int)) * ((gp : Int) * (gq : Int)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (gq : Int) (dp' : Int) (gp : Int),
                    Int.mul_comm (gq : Int) (dp' : Int), Int.mul_assoc (dp' : Int) (gq : Int) (gp : Int),
                    Int.mul_comm (gq : Int) (gp : Int), ← Int.mul_assoc]
    have hgne : (gp : Int) * (gq : Int) ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
    exact int_mul_cancel_right hgne hmul
  have him' : jp' * (dq' : Int) = jq' * (dp' : Int) := by
    have hmul : (jp' * (dq' : Int)) * ((gp : Int) * (gq : Int)) =
                (jq' * (dp' : Int)) * ((gp : Int) * (gq : Int)) := by
      calc
        (jp' * (dq' : Int)) * ((gp : Int) * (gq : Int))
            = (jp' * (gp : Int)) * ((dq' : Int) * (gq : Int)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (dq' : Int) (gp : Int) (gq : Int),
                    Int.mul_comm (dq' : Int) (gp : Int), Int.mul_assoc (gp : Int) (dq' : Int) _,
                    ← Int.mul_assoc]
        _   = balIntToInt zp.im * (dq : Int) := by
                rw [Int.ediv_mul_cancel hdvd_p_im, ← Int.natCast_mul, Nat.div_mul_cancel hdvd_q_d]
        _   = balIntToInt zq.im * (dp : Int) := him
        _   = (jq' * (gq : Int)) * ((dp' : Int) * (gp : Int)) := by
                rw [Int.ediv_mul_cancel hdvd_q_im, ← Int.natCast_mul, Nat.div_mul_cancel hdvd_p_d]
        _   = (jq' * (dp' : Int)) * ((gp : Int) * (gq : Int)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (gq : Int) (dp' : Int) (gp : Int),
                    Int.mul_comm (gq : Int) (dp' : Int), Int.mul_assoc (dp' : Int) (gq : Int) (gp : Int),
                    Int.mul_comm (gq : Int) (gp : Int), ← Int.mul_assoc]
    have hgne : (gp : Int) * (gq : Int) ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
    exact int_mul_cancel_right hgne hmul
  have hgcd_p : Nat.gcd (Nat.gcd rp'.natAbs jp'.natAbs) dp' = 1 := by
    have hrn := int_natAbs_ediv_of_dvd hgp_pos (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_left _ _))
    have hjn := int_natAbs_ediv_of_dvd hgp_pos (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_right _ _))
    change Nat.gcd (Nat.gcd (balIntToInt zp.re / ↑gp).natAbs (balIntToInt zp.im / ↑gp).natAbs) (dp / gp) = 1
    rw [hrn, hjn]
    exact nat_gcd_reduce_one hdp_pos
  have hgcd_q : Nat.gcd (Nat.gcd rq'.natAbs jq'.natAbs) dq' = 1 := by
    have hrn := int_natAbs_ediv_of_dvd hgq_pos (Nat.dvd_trans (Nat.gcd_dvd_left _ dq) (Nat.gcd_dvd_left _ _))
    have hjn := int_natAbs_ediv_of_dvd hgq_pos (Nat.dvd_trans (Nat.gcd_dvd_left _ dq) (Nat.gcd_dvd_right _ _))
    change Nat.gcd (Nat.gcd (balIntToInt zq.re / ↑gq).natAbs (balIntToInt zq.im / ↑gq).natAbs) (dq / gq) = 1
    rw [hrn, hjn]
    exact nat_gcd_reduce_one hdq_pos
  have hr_abs : rp'.natAbs * dq' = rq'.natAbs * dp' := by
    have ha := congrArg Int.natAbs hre'
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using ha
  have hj_abs : jp'.natAbs * dq' = jq'.natAbs * dp' := by
    have ha := congrArg Int.natAbs him'
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using ha
  have hd_eq : dp' = dq' := by
    calc
      dp' = 1 * dp' := (Nat.one_mul dp').symm
      _   = Nat.gcd (Nat.gcd rq'.natAbs jq'.natAbs) dq' * dp' := by rw [hgcd_q]
      _   = Nat.gcd (Nat.gcd (rq'.natAbs * dp') (jq'.natAbs * dp')) (dq' * dp') :=
              (nat_gcd_double_mul_right rq'.natAbs jq'.natAbs dq' dp').symm
      _   = Nat.gcd (Nat.gcd (rp'.natAbs * dq') (jp'.natAbs * dq')) (dp' * dq') := by
              rw [hr_abs, hj_abs, Nat.mul_comm dq' dp']
      _   = Nat.gcd (Nat.gcd rp'.natAbs jp'.natAbs) dp' * dq' :=
              nat_gcd_double_mul_right rp'.natAbs jp'.natAbs dp' dq'
      _   = 1 * dq' := by rw [hgcd_p]
      _   = dq' := Nat.one_mul dq'
  have hdp'_pos : 0 < dp' := Nat.div_pos (Nat.le_of_dvd hdp_pos hdvd_p_d) hgp_pos
  have hd_ne : (dp' : Int) ≠ 0 := by omega
  have hr_eq : rp' = rq' := by
    rw [← hd_eq] at hre'
    exact int_mul_cancel_right hd_ne hre'
  have hj_eq : jp' = jq' := by
    rw [← hd_eq] at him'
    exact int_mul_cancel_right hd_ne him'
  exact Prod.ext hr_eq (Prod.ext hj_eq hd_eq)

def gaussRatToCanon : SnGaussRat → BalInt × BalInt × Aleph.GeneratedCounting.Tally :=
  Quotient.lift
    (fun p =>
      let t := gaussRatCanonTuple p
      (intToBalInt t.1, intToBalInt t.2.1, natToTally (t.2.2 - 1)))
    (fun p q h => by
      have ht := gaussRatCanonTuple_respects h
      dsimp only
      rw [ht])

def canonToGaussRat (c : BalInt × BalInt × Aleph.GeneratedCounting.Tally) : SnGaussRat :=
  let denPos : BalInt := embedTally (.extend c.2.2)
  have hd : embedInt denPos ≠ gZero := by
    intro h
    exact tally_sep c.2.2 (embedTally_inj (embedInt_inj h))
  qMk ⟨c.1, c.2.1⟩ (embedInt denPos) hd

theorem canonToGaussRat_gaussRatToCanon (x : SnGaussRat) :
    canonToGaussRat (gaussRatToCanon x) = x := by
  induction x using Quotient.ind with | _ p =>
  dsimp only [canonToGaussRat, gaussRatToCanon, gaussRatCanonTuple]
  apply qMk_sound
  let zp := gMul p.num (gConj p.den)
  let dpPos := gNorm_toInt_pos p.den_ne
  let dp : Nat := Int.natAbs (balIntToInt (gNorm p.den))
  let g := Nat.gcd (Nat.gcd (balIntToInt zp.re).natAbs (balIntToInt zp.im).natAbs) dp
  have hdp_cast : (dp : Int) = balIntToInt (gNorm p.den) := Int.natAbs_of_nonneg (Int.le_of_lt dpPos)
  have hdp_pos : 0 < dp := by omega
  have hg_pos : 0 < g := by
    by_cases h0 : g = 0
    · have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    · exact Nat.pos_of_ne_zero h0
  have hdvd_d : g ∣ dp := Nat.gcd_dvd_right _ dp
  have hd_pos : 0 < dp / g := Nat.div_pos (Nat.le_of_dvd hdp_pos hdvd_d) hg_pos
  have hd_succ : dp / g - 1 + 1 = dp / g := Nat.sub_add_cancel hd_pos
  have hdvd_re : (g : Int) ∣ balIntToInt zp.re :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_left _ _))
  have hdvd_im : (g : Int) ∣ balIntToInt zp.im :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_right _ _))
  have hden_val : balIntToInt (embedTally (.extend (natToTally (dp / g - 1)))) = ((dp / g : Nat) : Int) := by
    rw [balIntToInt_embed]
    show ((tallyToNat (natToTally (dp / g - 1)) + 1 : Nat) : Int) = ((dp / g : Nat) : Int)
    rw [tallyToNat_natToTally, hd_succ]
  have hnum_eq : gMul ⟨intToBalInt (balIntToInt zp.re / ↑g), intToBalInt (balIntToInt zp.im / ↑g)⟩ p.den =
                 gMul p.num (embedInt (embedTally (.extend (natToTally (dp / g - 1))))) := by
    have hleft_mul : gMul (gMul ⟨intToBalInt (balIntToInt zp.re / ↑g), intToBalInt (balIntToInt zp.im / ↑g)⟩ p.den)
                          (gConj p.den) =
                     gMul (gMul p.num (embedInt (embedTally (.extend (natToTally (dp / g - 1))))))
                          (gConj p.den) := by
      rw [gMul_assoc _ p.den (gConj p.den), gMul_conj_eq_norm p.den]
      rw [gMul_assoc p.num _ (gConj p.den),
          gMul_comm (embedInt (embedTally (.extend (natToTally (dp / g - 1))))) (gConj p.den),
          ← gMul_assoc p.num (gConj p.den) _]
      refine snGauss_ext ?_ ?_
      · change bAdd (bMul (intToBalInt (balIntToInt zp.re / ↑g)) (gNorm p.den))
                    (bNeg (bMul (intToBalInt (balIntToInt zp.im / ↑g)) bZero)) =
               bAdd (bMul zp.re (embedTally (natToTally (dp / g - 1)).extend))
                    (bNeg (bMul zp.im bZero))
        have hre0 : bNeg (bMul (intToBalInt (balIntToInt zp.im / ↑g)) bZero) = bZero := by
          rw [bMul_zero_right]; rfl
        have hre1 : bNeg (bMul zp.im bZero) = bZero := by rw [bMul_zero_right]; rfl
        rw [hre0, hre1, bAdd_zero_right, bAdd_zero_right]
        rw [← intToBalInt_balIntToInt (bMul _ (gNorm p.den)), ← intToBalInt_balIntToInt (bMul zp.re _)]
        congr 1
        rw [balIntToInt_mul, balIntToInt_mul, balIntToInt_intToBalInt, ← hdp_cast, hden_val]
        change (balIntToInt zp.re / (g : Int)) * (dp : Int) = balIntToInt zp.re * ((dp / g : Nat) : Int)
        calc
          (balIntToInt zp.re / (g : Int)) * (dp : Int)
              = (balIntToInt zp.re / (g : Int)) * (((dp / g : Nat) : Int) * (g : Int)) := by
                  rw [← Int.natCast_mul, Nat.div_mul_cancel hdvd_d]
          _   = (balIntToInt zp.re / (g : Int) * (g : Int)) * ((dp / g : Nat) : Int) := by
                  rw [Int.mul_comm ((dp / g : Nat) : Int) (g : Int), ← Int.mul_assoc]
          _   = balIntToInt zp.re * ((dp / g : Nat) : Int) := by rw [Int.ediv_mul_cancel hdvd_re]
      · change bAdd (bMul (intToBalInt (balIntToInt zp.re / ↑g)) bZero)
                    (bMul (intToBalInt (balIntToInt zp.im / ↑g)) (gNorm p.den)) =
               bAdd (bMul zp.re bZero)
                    (bMul zp.im (embedTally (natToTally (dp / g - 1)).extend))
        rw [bMul_zero_right, bMul_zero_right, bAdd_zero_left, bAdd_zero_left]
        rw [← intToBalInt_balIntToInt (bMul _ (gNorm p.den)), ← intToBalInt_balIntToInt (bMul zp.im _)]
        congr 1
        rw [balIntToInt_mul, balIntToInt_mul, balIntToInt_intToBalInt, ← hdp_cast, hden_val]
        change (balIntToInt zp.im / (g : Int)) * (dp : Int) = balIntToInt zp.im * ((dp / g : Nat) : Int)
        calc
          (balIntToInt zp.im / (g : Int)) * (dp : Int)
              = (balIntToInt zp.im / (g : Int)) * (((dp / g : Nat) : Int) * (g : Int)) := by
                  rw [← Int.natCast_mul, Nat.div_mul_cancel hdvd_d]
          _   = (balIntToInt zp.im / (g : Int) * (g : Int)) * ((dp / g : Nat) : Int) := by
                  rw [Int.mul_comm ((dp / g : Nat) : Int) (g : Int), ← Int.mul_assoc]
          _   = balIntToInt zp.im * ((dp / g : Nat) : Int) := by rw [Int.ediv_mul_cancel hdvd_im]
    exact gMul_cancel_right (fun h => p.den_ne ((gConj_eq_zero_iff _).mp h)) hleft_mul
  exact hnum_eq

theorem gaussRatToCanon_inj {x y : SnGaussRat}
    (h : gaussRatToCanon x = gaussRatToCanon y) : x = y := by
  have hc := congrArg canonToGaussRat h
  rwa [canonToGaussRat_gaussRatToCanon, canonToGaussRat_gaussRatToCanon] at hc

inductive SignedGaussRatGlyph where
  | mark    : SignedGaussRatGlyph
  | delim   : SignedGaussRatGlyph
  | minus   : SignedGaussRatGlyph
  | imagSep : SignedGaussRatGlyph
  | fracSep : SignedGaussRatGlyph
  deriving DecidableEq, Repr

def toGaussRatGlyph : SignedUnaryGlyph → SignedGaussRatGlyph
  | .mark  => .mark
  | .delim => .delim
  | .minus => .minus

theorem map_toGaussRatGlyph_prefix_free (s₁ s₂ : SignedInt) (r₁ r₂ : List SignedGaussRatGlyph)
    (h : (encodeSignedUnaryAux s₁).map toGaussRatGlyph ++ r₁ =
         (encodeSignedUnaryAux s₂).map toGaussRatGlyph ++ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  have hpos : ∀ m n : Aleph.GeneratedCounting.Tally, ∀ u₁ u₂ : List SignedGaussRatGlyph,
      (encodePosUnary m).map toGaussRatGlyph ++ u₁ = (encodePosUnary n).map toGaussRatGlyph ++ u₂ →
      m = n ∧ u₁ = u₂ := by
    intro m
    induction m with
    | empty =>
      intro n u₁ u₂ hm
      cases n with
      | empty =>
        simp only [encodePosUnary, List.map_cons, List.map_nil, toGaussRatGlyph,
                   List.cons_append, List.nil_append] at hm
        exact ⟨rfl, (List.cons.inj hm).2⟩
      | extend _ =>
        simp only [encodePosUnary, List.map_cons, toGaussRatGlyph, List.cons_append] at hm; cases hm
    | extend m' ih =>
      intro n u₁ u₂ hm
      cases n with
      | empty =>
        simp only [encodePosUnary, List.map_cons, toGaussRatGlyph, List.cons_append] at hm; cases hm
      | extend n' =>
        simp only [encodePosUnary, List.map_cons, toGaussRatGlyph, List.cons_append] at hm
        have ⟨hmn, hu⟩ := ih n' u₁ u₂ (List.cons.inj hm).2
        exact ⟨congrArg Aleph.GeneratedCounting.Tally.extend hmn, hu⟩
  cases s₁ with
  | zero =>
    cases s₂ with
    | zero =>
      simp only [encodeSignedUnaryAux, List.map_cons, List.map_nil, toGaussRatGlyph,
                 List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
    | pos _ => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
    | neg _ => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
  | pos a =>
    cases s₂ with
    | zero => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
    | pos b =>
      simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h
      have ⟨hab, hr⟩ := hpos a b r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg SignedInt.pos hab, hr⟩
    | neg _ => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
  | neg a =>
    cases s₂ with
    | zero => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
    | pos _ => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
    | neg b =>
      simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h
      have ⟨hab, hr⟩ := hpos a b r₁ r₂ (List.cons.inj (List.cons.inj h).2).2
      exact ⟨congrArg SignedInt.neg hab, hr⟩

def encodeSignedGaussRat (x : SnGaussRat) : List SignedGaussRatGlyph :=
  let c := gaussRatToCanon x
  (encodeSignedUnary c.1).map toGaussRatGlyph ++ [.imagSep] ++
  (encodeSignedUnary c.2.1).map toGaussRatGlyph ++ [.fracSep] ++
  (encodePosUnary c.2.2).map toGaussRatGlyph

theorem encodeSignedGaussRat_inj (x y : SnGaussRat)
    (h : encodeSignedGaussRat x = encodeSignedGaussRat y) : x = y := by
  dsimp only [encodeSignedGaussRat, encodeSignedUnary] at h
  simp only [List.append_assoc] at h
  have ⟨hreS, h1⟩ := map_toGaussRatGlyph_prefix_free _ _ _ _ h
  have ⟨himS, h2⟩ := map_toGaussRatGlyph_prefix_free _ _ _ _ (List.cons.inj h1).2
  have hden := (List.cons.inj h2).2
  have hpos_inj : ∀ m n : Aleph.GeneratedCounting.Tally, (encodePosUnary m).map toGaussRatGlyph = (encodePosUnary n).map toGaussRatGlyph → m = n := by
    intro m
    induction m with
    | empty => intro n hm; cases n with | empty => rfl | extend _ => simp only [encodePosUnary, List.map_cons] at hm; cases hm
    | extend m' ih =>
      intro n hm
      cases n with
      | empty => simp only [encodePosUnary, List.map_cons] at hm; cases hm
      | extend n' => simp only [encodePosUnary, List.map_cons] at hm; exact congrArg Aleph.GeneratedCounting.Tally.extend (ih n' (List.cons.inj hm).2)
  have hden_eq := hpos_inj _ _ hden
  have hre_eq : (gaussRatToCanon x).1 = (gaussRatToCanon y).1 := by
    rw [← signedToBalInt_balIntToSigned (gaussRatToCanon x).1,
        ← signedToBalInt_balIntToSigned (gaussRatToCanon y).1, hreS]
  have him_eq : (gaussRatToCanon x).2.1 = (gaussRatToCanon y).2.1 := by
    rw [← signedToBalInt_balIntToSigned (gaussRatToCanon x).2.1,
        ← signedToBalInt_balIntToSigned (gaussRatToCanon y).2.1, himS]
  exact gaussRatToCanon_inj (Prod.ext hre_eq (Prod.ext him_eq hden_eq))

/-- One half is absent from the Gaussian integer image; a new glyph does not follow without grammar restrictions. -/
theorem half_not_in_gaussian_integer_image :
    ¬ ∃ z : SnGauss, embedGauss z = qHalf := by
  rintro ⟨z, hz⟩
  exact snGauss_no_half ⟨z, by
    have hm := congrArg (qMul qTwo) hz
    dsimp only [qTwo] at hm
    rw [← embedGauss_mul] at hm
    have hq : qMul qTwo qHalf = qOne := snGaussRat_resolves_half
    change qMul (embedGauss (embedInt bTwo)) qHalf = qOne at hq
    rw [hq] at hm
    exact embedGauss_inj hm⟩

def encodePairGaussRat (x : SnGaussRat) : List UnaryGlyph :=
  let c := gaussRatToCanon x
  encodePairUnary c.1 ++ encodePairUnary c.2.1 ++ encodeUnary c.2.2

theorem encodePairGaussRat_inj (x y : SnGaussRat)
    (h : encodePairGaussRat x = encodePairGaussRat y) : x = y := by
  dsimp only [encodePairGaussRat, encodePairUnary] at h
  simp only [List.append_assoc] at h
  have ⟨hreS, h1⟩ := encodePairUnaryAux_prefix_free _ _ _ _ h
  have ⟨himS, h2⟩ := encodePairUnaryAux_prefix_free _ _ _ _ h1
  have h2app : encodeUnary (gaussRatToCanon x).2.2 ++ [] =
               encodeUnary (gaussRatToCanon y).2.2 ++ [] := by simpa using h2
  have ⟨hden_eq, _⟩ := encodeUnary_prefix_free _ _ [] [] h2app
  have hre_eq : (gaussRatToCanon x).1 = (gaussRatToCanon y).1 := by
    rw [← signedToBalInt_balIntToSigned (gaussRatToCanon x).1,
        ← signedToBalInt_balIntToSigned (gaussRatToCanon y).1, hreS]
  have him_eq : (gaussRatToCanon x).2.1 = (gaussRatToCanon y).2.1 := by
    rw [← signedToBalInt_balIntToSigned (gaussRatToCanon x).2.1,
        ← signedToBalInt_balIntToSigned (gaussRatToCanon y).2.1, himS]
  exact gaussRatToCanon_inj (Prod.ext hre_eq (Prod.ext him_eq hden_eq))

/-! ## 5.5 Explicit Pre-Continuum Boundary (`Q[i]` vs. Algebraic Closure & Cauchy `C`) -/

private theorem nat_odd_sq_ne_two_mul (u v : Nat) :
    (2 * u + 1) * (2 * u + 1) ≠ 2 * v := by
  intro h
  have hexp : (2 * u + 1) * (2 * u + 1) = 2 * (u * (2 * u) + u + u) + 1 := by
    calc
      (2 * u + 1) * (2 * u + 1)
          = (2 * u + 1) * (2 * u) + (2 * u + 1) * 1 := Nat.mul_add _ _ 1
      _   = 2 * u * (2 * u) + 1 * (2 * u) + (2 * u + 1) := by rw [Nat.add_mul, Nat.mul_one]
      _   = 2 * (u * (2 * u)) + 2 * u + (2 * u + 1) := by rw [Nat.mul_assoc 2 u (2 * u), Nat.one_mul]
      _   = 2 * (u * (2 * u) + u + u) + 1 := by rw [Nat.mul_add, Nat.mul_add]; omega
  rw [hexp] at h
  omega

/-- Constructive strong-induction proof that `m^2 ≠ 2 * n^2` for `n > 0` in `Nat` (zero `Classical.choice`). -/
theorem nat_no_sqrt_two : ∀ n m : Nat, 0 < n → m * m ≠ 2 * (n * n) := by
  intro n
  refine Nat.strongRecOn n (fun k ih m hk hsq => ?_)
  have hm_even : m % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exact he
    · exfalso
      have h1 : m = 2 * (m / 2) + 1 := by omega
      rw [h1] at hsq
      exact nat_odd_sq_ne_two_mul (m / 2) (k * k) hsq
  let m' := m / 2
  have hm_eq : m = 2 * m' := by omega
  rw [hm_eq] at hsq
  have hk_sq : k * k = 2 * (m' * m') := by
    have h2 : 2 * (k * k) = 2 * (2 * (m' * m')) := by
      have hexp : (2 * m') * (2 * m') = 2 * (2 * (m' * m')) := by
        rw [Nat.mul_assoc 2 m' (2 * m'), ← Nat.mul_assoc m' 2 m',
            Nat.mul_comm m' 2, Nat.mul_assoc 2 m' m']
      rw [← hexp]; exact hsq.symm
    exact Nat.mul_left_cancel (by decide : 0 < 2) h2
  have hk_even : k % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · exact he
    · exfalso
      have h1 : k = 2 * (k / 2) + 1 := by omega
      rw [h1] at hk_sq
      exact nat_odd_sq_ne_two_mul (k / 2) (m' * m') hk_sq
  let k' := k / 2
  have hk_eq : k = 2 * k' := by omega
  have hk'_lt : k' < k := by omega
  have hk'_pos : 0 < k' := by omega
  have hsq' : m' * m' = 2 * (k' * k') := by
    have h2 : 2 * (m' * m') = 2 * (2 * (k' * k')) := by
      have hexp : (2 * k') * (2 * k') = 2 * (2 * (k' * k')) := by
        rw [Nat.mul_assoc 2 k' (2 * k'), ← Nat.mul_assoc k' 2 k',
            Nat.mul_comm k' 2, Nat.mul_assoc 2 k' k']
      rw [← hk_sq, hk_eq, hexp]
    exact Nat.mul_left_cancel (by decide : 0 < 2) h2
  exact ih k' hk'_lt m' hk'_pos hsq'

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
      have heq : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := by
        change -((n + 1 : Nat) : Int) * -((n + 1 : Nat) : Int) = (((n + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, ← Int.natCast_mul]
      rw [heq]; exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem int_mul_self_eq_natAbs (a : Int) :
    a * a = ((a.natAbs * a.natAbs : Nat) : Int) := by
  have h := congrArg (fun k : Nat => (k : Int)) (Int.natAbs_mul a a)
  rw [Int.natCast_mul] at h
  exact (Int.natAbs_of_nonneg (int_sq_nonneg a)).symm.trans h

/-- **Explicit boundary separating `Q[i]` from algebraic closure and Cauchy `C`:**
`z^2 = 2` has NO solution in `SnGaussRat`. -/
theorem snGaussRat_no_sqrt_two : ¬ ∃ z : SnGaussRat, qMul z z = qTwo := by
  rintro ⟨z, hz⟩
  obtain ⟨num, d, hd, hd0, rfl⟩ := qRat_real_den_rep z
  have hmul : gMul num num = gMul (embedInt bTwo) (embedInt (bMul d d)) := by
    have hq : qMk (gMul num num) (gMul (embedInt d) (embedInt d)) (gMul_ne_zero hd hd) =
              qTwo := hz
    have he := Quotient.exact hq
    change gMul (gMul num num) gOne = gMul (embedInt bTwo) (gMul (embedInt d) (embedInt d)) at he
    rw [gMul_one_right, ← embedInt_mul d d] at he
    exact he
  have him : bAdd (bMul num.re num.im) (bMul num.im num.re) = bZero := by
    have hi := congrArg SnGauss.im hmul
    change bAdd (bMul num.re num.im) (bMul num.im num.re) =
           bAdd (bMul bTwo bZero) (bMul bZero (bMul d d)) at hi
    rwa [bMul_zero_right, bMul_zero_left, bAdd_zero_right] at hi
  have h2ab : balIntToInt num.re * balIntToInt num.im = 0 := by
    have hi := congrArg balIntToInt him
    rw [balIntToInt_add, balIntToInt_mul, balIntToInt_mul] at hi
    have hz0 : balIntToInt bZero = 0 := rfl
    rw [hz0, Int.mul_comm (balIntToInt num.im) (balIntToInt num.re)] at hi
    omega
  have hre : balIntToInt num.re * balIntToInt num.re - balIntToInt num.im * balIntToInt num.im =
             2 * (balIntToInt d * balIntToInt d) := by
    have hr := congrArg (fun u => balIntToInt u.re) hmul
    change balIntToInt (bSub (bMul num.re num.re) (bMul num.im num.im)) =
           balIntToInt (bSub (bMul bTwo (bMul d d)) (bMul bZero bZero)) at hr
    dsimp only [bSub] at hr
    have hzz : bNeg (bMul bZero bZero) = bZero := by rw [bMul_zero_left]; rfl
    rw [hzz, bAdd_zero_right, balIntToInt_add, balIntToInt_neg,
        balIntToInt_mul, balIntToInt_mul, balIntToInt_mul, balIntToInt_mul] at hr
    have htwo : balIntToInt bTwo = 2 := rfl
    rw [htwo] at hr
    omega
  have hd_nat_pos : 0 < (balIntToInt d).natAbs := by
    by_cases hdz : (balIntToInt d).natAbs = 0
    · have hdz_i : balIntToInt d = 0 := Int.natAbs_eq_zero.mp hdz
      exact absurd (by rw [← intToBalInt_balIntToInt d, hdz_i]; rfl) hd0
    · exact Nat.pos_of_ne_zero hdz
  have hd_sq_nat := int_mul_self_eq_natAbs (balIntToInt d)
  rcases Int.mul_eq_zero.mp h2ab with ha0 | hb0
  · rw [ha0] at hre
    have hb_nn := int_sq_nonneg (balIntToInt num.im)
    have hd_pos_sq : 0 < balIntToInt d * balIntToInt d := by
      rw [hd_sq_nat]
      have hp := Nat.mul_pos hd_nat_pos hd_nat_pos
      omega
    omega
  · rw [hb0] at hre
    have ha_sq_nat := int_mul_self_eq_natAbs (balIntToInt num.re)
    rw [ha_sq_nat, hd_sq_nat] at hre
    have hnat : (balIntToInt num.re).natAbs * (balIntToInt num.re).natAbs =
                2 * ((balIntToInt d).natAbs * (balIntToInt d).natAbs) := by
      omega
    exact nat_no_sqrt_two (balIntToInt d).natAbs (balIntToInt num.re).natAbs hd_nat_pos hnat

private theorem qMul_swap_mid (a b c d : SnGaussRat) :
    qMul (qMul a b) (qMul c d) = qMul (qMul a c) (qMul b d) := by
  rw [qMul_assoc, ← qMul_assoc b c d, qMul_comm b c, qMul_assoc c b d, ← qMul_assoc]

def heronStep (x : SnGaussRat) : SnGaussRat :=
  qMul qHalf (qAdd x (qDiv qTwo x))

/-- Exact algebraic residual identity for one Heron step
`x ↦ (1/2)(x + 2/x)` inside the constructed `Q[i]`, for nonzero `x`.
This identity alone shows neither per-step contraction nor convergence of an
iteration. Such claims require a specified initial value, norm/order, and
separate estimates. The absence of a square root of two is established above. -/
theorem heron_step_residual (x : SnGaussRat) (hx : x ≠ qZero) :
    qSub (qMul (heronStep x) (heronStep x)) qTwo =
    qDiv (qMul (qSub (qMul x x) qTwo) (qSub (qMul x x) qTwo))
         (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x)) := by
  dsimp only [heronStep, qDiv, qSub]
  have hx2ne : qMul x x ≠ qZero := fun h => by
    cases snGaussRat_no_zero_divisors x x h with
    | inl h0 => exact hx h0
    | inr h0 => exact hx h0
  have h4ne : embedGauss (embedInt (bAdd bTwo bTwo)) ≠ qZero := by
    intro h
    have h4 : balIntToInt (bAdd bTwo bTwo) = balIntToInt bZero :=
      congrArg (fun u => balIntToInt u.re) (embedGauss_inj h)
    have h4v : balIntToInt (bAdd bTwo bTwo) = 4 := rfl
    have h0v : balIntToInt bZero = 0 := rfl
    rw [h4v, h0v] at h4
    omega
  have hden_ne : qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x) ≠ qZero := by
    intro h
    cases snGaussRat_no_zero_divisors _ _ h with
    | inl h0 => exact h4ne h0
    | inr h0 => exact hx2ne h0
  have h2half : qMul qTwo qHalf = qOne := snGaussRat_resolves_half
  have h4_eq : embedGauss (embedInt (bAdd bTwo bTwo)) = qMul qTwo qTwo := by
    dsimp only [qTwo]
    rw [← embedGauss_mul, ← embedInt_mul]
    exact congrArg embedGauss (congrArg embedInt (bMk_sound rfl))
  have h4half : qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul qHalf qHalf) = qOne := by
    rw [h4_eq, qMul_swap_mid qTwo qTwo qHalf qHalf, h2half, qMul_one_right]
  have hqNeg_mul_left : ∀ a b : SnGaussRat, qMul (qNeg a) b = qNeg (qMul a b) := by
    intro a b
    have hz : qAdd (qMul a b) (qMul (qNeg a) b) = qZero := by
      rw [← qMul_distrib_right, qAdd_neg_right, qMul_zero_left]
    have hs := congrArg (fun u => qAdd (qNeg (qMul a b)) u) hz
    rw [← qAdd_assoc, qAdd_neg_left, qAdd_zero_left, qAdd_zero_right] at hs
    exact hs
  have hqNeg_mul_right : ∀ a b : SnGaussRat, qMul a (qNeg b) = qNeg (qMul a b) := fun a b => by
    rw [qMul_comm, hqNeg_mul_left, qMul_comm]
  have hclear :
      qMul (qAdd (qMul (qMul qHalf (qAdd x (qMul qTwo (qInv x))))
                       (qMul qHalf (qAdd x (qMul qTwo (qInv x))))) (qNeg qTwo))
           (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x)) =
      qMul (qAdd (qMul x x) (qNeg qTwo)) (qAdd (qMul x x) (qNeg qTwo)) := by
    let D : SnGaussRat := embedGauss (embedInt (bAdd bTwo bTwo))
    let S : SnGaussRat := qAdd x (qMul qTwo (qInv x))
    have hS : qMul S x = qAdd (qMul x x) qTwo := by
      dsimp only [S]
      rw [qMul_distrib_right, qMul_assoc, qMul_inv_left x hx, qMul_one_right]
    have hLHS :
        qMul (qMul (qMul qHalf S) (qMul qHalf S)) (qMul D (qMul x x)) =
        qMul (qAdd (qMul x x) qTwo) (qAdd (qMul x x) qTwo) := by
      calc
        qMul (qMul (qMul qHalf S) (qMul qHalf S)) (qMul D (qMul x x))
            = qMul (qMul (qMul qHalf qHalf) (qMul S S)) (qMul D (qMul x x)) := by
                rw [qMul_swap_mid qHalf S qHalf S]
        _   = qMul (qMul (qMul qHalf qHalf) D) (qMul (qMul S S) (qMul x x)) :=
                qMul_swap_mid _ _ _ _
        _   = qMul (qMul D (qMul qHalf qHalf)) (qMul (qMul S x) (qMul S x)) := by
                rw [qMul_comm (qMul qHalf qHalf) D, qMul_swap_mid S S x x]
        _   = qMul (qAdd (qMul x x) qTwo) (qAdd (qMul x x) qTwo) := by
                rw [h4half, qMul_one_left, hS]
    have hsub_sq : ∀ A B : SnGaussRat,
        qAdd (qMul (qAdd A B) (qAdd A B)) (qNeg (qMul D (qMul A B))) =
        qMul (qAdd A (qNeg B)) (qAdd A (qNeg B)) := by
      intro A B
      have h2_11 : qTwo = qAdd qOne qOne := by
        dsimp only [qTwo, qOne]
        rw [← embedGauss_add]
        exact congrArg embedGauss (snGauss_ext (bMk_sound rfl) (bAdd_zero_right bZero).symm)
      have hAB_2AB : qAdd (qMul A B) (qMul A B) = qMul qTwo (qMul A B) := by
        rw [h2_11, qMul_distrib_right, qMul_one_left]
      have hD_22 : qMul D (qMul A B) = qAdd (qMul qTwo (qMul A B)) (qMul qTwo (qMul A B)) := by
        have hDsum : D = qAdd qTwo qTwo := by
          change embedGauss (embedInt (bAdd bTwo bTwo)) =
                 qAdd (embedGauss (embedInt bTwo)) (embedGauss (embedInt bTwo))
          rw [embedInt_add, embedGauss_add]
        rw [hDsum, qMul_distrib_right]
      have hAB_add : qMul (qAdd A B) (qAdd A B) =
                     qAdd (qAdd (qMul A A) (qMul B B)) (qMul qTwo (qMul A B)) := by
        rw [qMul_distrib_left, qMul_distrib_right, qMul_distrib_right, qMul_comm B A]
        calc
          qAdd (qAdd (qMul A A) (qMul A B)) (qAdd (qMul A B) (qMul B B))
              = qAdd (qMul A A) (qAdd (qMul A B) (qAdd (qMul A B) (qMul B B))) := qAdd_assoc _ _ _
          _   = qAdd (qMul A A) (qAdd (qMul B B) (qAdd (qMul A B) (qMul A B))) := by
                  rw [← qAdd_assoc (qMul A B) (qMul A B) (qMul B B),
                      qAdd_comm (qAdd (qMul A B) (qMul A B)) (qMul B B)]
          _   = qAdd (qAdd (qMul A A) (qMul B B)) (qAdd (qMul A B) (qMul A B)) := (qAdd_assoc _ _ _).symm
          _   = qAdd (qAdd (qMul A A) (qMul B B)) (qMul qTwo (qMul A B)) := by rw [hAB_2AB]
      have hneg_add : ∀ u v : SnGaussRat, qNeg (qAdd u v) = qAdd (qNeg u) (qNeg v) := by
        intro u v
        have hz : qAdd (qAdd u v) (qAdd (qNeg u) (qNeg v)) = qZero := by
          rw [qAdd_assoc, ← qAdd_assoc v (qNeg u) (qNeg v), qAdd_comm v (qNeg u),
              qAdd_assoc (qNeg u) v (qNeg v), qAdd_neg_right, qAdd_zero_right, qAdd_neg_right]
        have hs := congrArg (fun w => qAdd (qNeg (qAdd u v)) w) hz
        rw [← qAdd_assoc, qAdd_neg_left, qAdd_zero_left, qAdd_zero_right] at hs
        exact hs.symm
      have hneg_neg : ∀ u : SnGaussRat, qNeg (qNeg u) = u := by
        intro u
        have hz : qAdd (qNeg u) u = qZero := qAdd_neg_left u
        have hs := congrArg (fun w => qAdd (qNeg (qNeg u)) w) hz
        rw [← qAdd_assoc, qAdd_neg_left, qAdd_zero_left, qAdd_zero_right] at hs
        exact hs.symm
      have hAB_sub : qMul (qAdd A (qNeg B)) (qAdd A (qNeg B)) =
                     qAdd (qAdd (qMul A A) (qMul B B)) (qNeg (qMul qTwo (qMul A B))) := by
        rw [qMul_distrib_left, qMul_distrib_right, qMul_distrib_right,
            hqNeg_mul_right A B, hqNeg_mul_left B A, hqNeg_mul_left B (qNeg B),
            hqNeg_mul_right B B, hneg_neg, qMul_comm B A]
        calc
          qAdd (qAdd (qMul A A) (qNeg (qMul A B))) (qAdd (qNeg (qMul A B)) (qMul B B))
              = qAdd (qMul A A) (qAdd (qNeg (qMul A B)) (qAdd (qNeg (qMul A B)) (qMul B B))) := qAdd_assoc _ _ _
          _   = qAdd (qMul A A) (qAdd (qMul B B) (qAdd (qNeg (qMul A B)) (qNeg (qMul A B)))) := by
                  rw [← qAdd_assoc (qNeg (qMul A B)) (qNeg (qMul A B)) (qMul B B),
                      qAdd_comm (qAdd (qNeg (qMul A B)) (qNeg (qMul A B))) (qMul B B)]
          _   = qAdd (qAdd (qMul A A) (qMul B B)) (qAdd (qNeg (qMul A B)) (qNeg (qMul A B))) :=
                  (qAdd_assoc _ _ _).symm
          _   = qAdd (qAdd (qMul A A) (qMul B B)) (qNeg (qMul qTwo (qMul A B))) := by
                  rw [← hneg_add (qMul A B) (qMul A B), hAB_2AB]
      rw [hAB_add, hD_22, hneg_add, qAdd_assoc, qAdd_assoc,
          ← qAdd_assoc (qMul qTwo (qMul A B)) (qNeg (qMul qTwo (qMul A B))) _,
          qAdd_neg_right, qAdd_zero_left, ← qAdd_assoc, hAB_sub]
    have hmid : qMul qTwo (qMul D (qMul x x)) = qMul D (qMul (qMul x x) qTwo) := by
      rw [qMul_comm qTwo (qMul D (qMul x x)), qMul_assoc D (qMul x x) qTwo]
    rw [qMul_distrib_right, hqNeg_mul_left, hLHS, hmid]
    exact hsub_sq (qMul x x) qTwo
  have hinv_den : qMul (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x))
                       (qInv (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x))) = qOne :=
    qMul_inv_right _ hden_ne
  calc
    qAdd (qMul (qMul qHalf (qAdd x (qMul qTwo (qInv x)))) (qMul qHalf (qAdd x (qMul qTwo (qInv x))))) (qNeg qTwo)
        = qMul (qAdd (qMul (qMul qHalf (qAdd x (qMul qTwo (qInv x)))) (qMul qHalf (qAdd x (qMul qTwo (qInv x))))) (qNeg qTwo)) qOne :=
            (qMul_one_right _).symm
    _   = qMul (qAdd (qMul (qMul qHalf (qAdd x (qMul qTwo (qInv x)))) (qMul qHalf (qAdd x (qMul qTwo (qInv x))))) (qNeg qTwo))
               (qMul (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x))
                     (qInv (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x)))) := by
            rw [hinv_den]
    _   = qMul (qMul (qAdd (qMul x x) (qNeg qTwo)) (qAdd (qMul x x) (qNeg qTwo)))
               (qInv (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x))) := by
            rw [← qMul_assoc, hclear]

/-! ## Consolidated Heron non-contraction controls (from `0.1.5.6.0.HeronControls`) -/

private theorem embedInt_intToBalInt_ne_gZero {k : Int} (hk : k ≠ 0) :
    embedInt (intToBalInt k) ≠ gZero := by
  intro h
  have h1 := congrArg (fun z => balIntToInt z.re) h
  change balIntToInt (intToBalInt k) = balIntToInt bZero at h1
  rw [balIntToInt_intToBalInt] at h1
  exact hk h1

/-- Exact rational non-contraction witness for `heronStep` at `x = 1/2` in `SnGaussRat`:
`|x² - 2| = 7/4 = 28/16`, whereas `|heronStep(1/2)² - 2| = |(9/4)² - 2| = 49/16 > 28/16`. -/
theorem heron_non_contraction_half :
    let x := qHalf
    let fx := heronStep x
    let r7_4 := qMk (embedInt (intToBalInt 7)) (embedInt (intToBalInt 4))
      (embedInt_intToBalInt_ne_gZero (by omega))
    let r49_16 := qMk (embedInt (intToBalInt 49)) (embedInt (intToBalInt 16))
      (embedInt_intToBalInt_ne_gZero (by omega))
    x ≠ qZero ∧
    qSub (qMul x x) qTwo = qNeg r7_4 ∧
    qSub (qMul fx fx) qTwo = r49_16 ∧
    (7 * 16 < 49 * 4) := by
  have hxNe : qHalf ≠ qZero := by
    intro h
    have hmul := congrArg (fun u => qMul qTwo u) h
    rw [snGaussRat_resolves_half, qMul_zero_right] at hmul
    exact gOne_ne_gZero (embedGauss_inj hmul)
  have hInvHalf : qInv qHalf = qTwo := by
    have h1 : qInv qHalf = qMul (qInv qHalf) qOne := (qMul_one_right _).symm
    rw [h1, ← snGaussRat_resolves_half, ← qMul_assoc,
      qMul_comm (qInv qHalf) qTwo, qMul_assoc, qMul_inv_left _ hxNe, qMul_one_right]
  have hQuad : qSub (qMul qHalf qHalf) qTwo =
      qNeg (qMk (embedInt (intToBalInt 7)) (embedInt (intToBalInt 4))
        (embedInt_intToBalInt_ne_gZero (by omega))) := by
    dsimp only [qHalf, qTwo, qNeg, qSub]
    apply qMk_sound
    apply snGauss_ext
    · apply balIntToInt_injective
      simp [gMul, gAdd, gNeg, bSub, embedInt, bTwo,
        balIntToInt_add, balIntToInt_neg, balIntToInt_mul, balIntToInt_intToBalInt]
      rfl
    · apply balIntToInt_injective
      simp [gMul, gAdd, gNeg, bSub, embedInt, bTwo,
        balIntToInt_add, balIntToInt_neg, balIntToInt_mul, balIntToInt_intToBalInt]
      rfl
  have hFxEq : heronStep qHalf =
      qMk (embedInt (intToBalInt 9)) (embedInt (intToBalInt 4))
        (embedInt_intToBalInt_ne_gZero (by omega)) := by
    dsimp only [heronStep, qDiv]
    rw [hInvHalf]
    dsimp only [qHalf, qTwo]
    apply qMk_sound
    apply snGauss_ext
    · apply balIntToInt_injective
      simp [gMul, gAdd, bSub, embedInt, bTwo,
        balIntToInt_add, balIntToInt_neg, balIntToInt_mul, balIntToInt_intToBalInt]
      rfl
    · apply balIntToInt_injective
      simp [gMul, gAdd, bSub, embedInt, bTwo,
        balIntToInt_add, balIntToInt_neg, balIntToInt_mul, balIntToInt_intToBalInt]
      rfl
  have hHeronQuad : qSub (qMul (heronStep qHalf) (heronStep qHalf)) qTwo =
      qMk (embedInt (intToBalInt 49)) (embedInt (intToBalInt 16))
        (embedInt_intToBalInt_ne_gZero (by omega)) := by
    rw [hFxEq]
    dsimp only [qSub, qTwo, qNeg]
    apply qMk_sound
    apply snGauss_ext
    · apply balIntToInt_injective
      simp [gMul, gAdd, gNeg, bSub, embedInt, bTwo,
        balIntToInt_add, balIntToInt_neg, balIntToInt_mul, balIntToInt_intToBalInt]
      rfl
    · apply balIntToInt_injective
      simp [gMul, gAdd, gNeg, bSub, embedInt, bTwo,
        balIntToInt_add, balIntToInt_neg, balIntToInt_mul, balIntToInt_intToBalInt]
      rfl
  refine ⟨hxNe, hQuad, hHeronQuad, by decide⟩

/-- Exact integer residual check for `x = 1/10`: `|x² - 2| = 199/100 < 39601/400 = |heronStep(1/10)² - 2|`. -/
theorem heron_non_contraction_one_tenth_nat :
    let xNum := 1
    let xDen := 10
    let hxNum := xNum * xNum + 2 * xDen * xDen
    let hxDen := 2 * xNum * xDen
    (hxNum = 201 ∧ hxDen = 20) ∧
    (2 * xDen * xDen - xNum * xNum = 199) ∧
    (hxNum * hxNum - 2 * hxDen * hxDen = 39601) ∧
    (199 * 4 < 39601) := by
  decide

end Aleph.Arithmetic.GaussianFractions

/-! ## Public theorem axiom census -/

#print axioms Aleph.Arithmetic.GaussianFractions.bGaussRat_sufficient
#print axioms Aleph.Arithmetic.GaussianFractions.canonToGaussRat_gaussRatToCanon
#print axioms Aleph.Arithmetic.GaussianFractions.cm_qrat_drop_gen_prod
#print axioms Aleph.Arithmetic.GaussianFractions.cm_qrat_drop_hom_swapped
#print axioms Aleph.Arithmetic.GaussianFractions.cm_qrat_drop_inj_zero_ring
#print axioms Aleph.Arithmetic.GaussianFractions.cm_qrat_drop_inv_gauss
#print axioms Aleph.Arithmetic.GaussianFractions.cm_zero_divisor_localization_trans_fails
#print axioms Aleph.Arithmetic.GaussianFractions.embedGauss_add
#print axioms Aleph.Arithmetic.GaussianFractions.embedGauss_inj
#print axioms Aleph.Arithmetic.GaussianFractions.embedGauss_mul
#print axioms Aleph.Arithmetic.GaussianFractions.embedGauss_neg
#print axioms Aleph.Arithmetic.GaussianFractions.embedGauss_one
#print axioms Aleph.Arithmetic.GaussianFractions.embedGauss_zero
#print axioms Aleph.Arithmetic.GaussianFractions.encodePairGaussRat_inj
#print axioms Aleph.Arithmetic.GaussianFractions.encodeSignedGaussRat_inj
#print axioms Aleph.Arithmetic.GaussianFractions.gConj_eq_zero_iff
#print axioms Aleph.Arithmetic.GaussianFractions.gMul_cancel_right
#print axioms Aleph.Arithmetic.GaussianFractions.gMul_ne_zero
#print axioms Aleph.Arithmetic.GaussianFractions.gNorm_toInt_pos
#print axioms Aleph.Arithmetic.GaussianFractions.gOne_ne_gZero
#print axioms Aleph.Arithmetic.GaussianFractions.gTwo_ne_gZero
#print axioms Aleph.Arithmetic.GaussianFractions.gaussRatCanonTuple_respects
#print axioms Aleph.Arithmetic.GaussianFractions.gaussRatToCanon_inj
#print axioms Aleph.Arithmetic.GaussianFractions.half_not_in_gaussian_integer_image
#print axioms Aleph.Arithmetic.GaussianFractions.heron_non_contraction_half
#print axioms Aleph.Arithmetic.GaussianFractions.heron_non_contraction_one_tenth_nat
#print axioms Aleph.Arithmetic.GaussianFractions.heron_step_residual
#print axioms Aleph.Arithmetic.GaussianFractions.map_toGaussRatGlyph_prefix_free
#print axioms Aleph.Arithmetic.GaussianFractions.nat_no_sqrt_two
#print axioms Aleph.Arithmetic.GaussianFractions.qAdd_assoc
#print axioms Aleph.Arithmetic.GaussianFractions.qAdd_comm
#print axioms Aleph.Arithmetic.GaussianFractions.qAdd_neg_left
#print axioms Aleph.Arithmetic.GaussianFractions.qAdd_neg_right
#print axioms Aleph.Arithmetic.GaussianFractions.qAdd_zero_left
#print axioms Aleph.Arithmetic.GaussianFractions.qAdd_zero_right
#print axioms Aleph.Arithmetic.GaussianFractions.qConj_add
#print axioms Aleph.Arithmetic.GaussianFractions.qConj_involutive
#print axioms Aleph.Arithmetic.GaussianFractions.qConj_mul
#print axioms Aleph.Arithmetic.GaussianFractions.qEqBool_iff
#print axioms Aleph.Arithmetic.GaussianFractions.qEquiv_refl
#print axioms Aleph.Arithmetic.GaussianFractions.qEquiv_symm
#print axioms Aleph.Arithmetic.GaussianFractions.qEquiv_trans
#print axioms Aleph.Arithmetic.GaussianFractions.qI_sq_add_one
#print axioms Aleph.Arithmetic.GaussianFractions.qMk_sound
#print axioms Aleph.Arithmetic.GaussianFractions.qMul_assoc
#print axioms Aleph.Arithmetic.GaussianFractions.qMul_comm
#print axioms Aleph.Arithmetic.GaussianFractions.qMul_conj_eq_norm
#print axioms Aleph.Arithmetic.GaussianFractions.qMul_distrib_left
#print axioms Aleph.Arithmetic.GaussianFractions.qMul_distrib_right
#print axioms Aleph.Arithmetic.GaussianFractions.qMul_inv_left
#print axioms Aleph.Arithmetic.GaussianFractions.qMul_inv_right
#print axioms Aleph.Arithmetic.GaussianFractions.qMul_one_left
#print axioms Aleph.Arithmetic.GaussianFractions.qMul_one_right
#print axioms Aleph.Arithmetic.GaussianFractions.qMul_zero_left
#print axioms Aleph.Arithmetic.GaussianFractions.qMul_zero_right
#print axioms Aleph.Arithmetic.GaussianFractions.qNorm_eq_zero_iff
#print axioms Aleph.Arithmetic.GaussianFractions.qNorm_mul
#print axioms Aleph.Arithmetic.GaussianFractions.qOne_ne_qZero
#print axioms Aleph.Arithmetic.GaussianFractions.qRat_real_den_rep
#print axioms Aleph.Arithmetic.GaussianFractions.qRecord_distinct_same_ratio
#print axioms Aleph.Arithmetic.GaussianFractions.snGaussRat_ne_isApart
#print axioms Aleph.Arithmetic.GaussianFractions.snGaussRat_no_sqrt_two
#print axioms Aleph.Arithmetic.GaussianFractions.snGaussRat_no_zero_divisors
#print axioms Aleph.Arithmetic.GaussianFractions.snGaussRat_resolves_half
#print axioms Aleph.Arithmetic.GaussianFractions.snGaussRat_solves_all_nonzero_div
#print axioms Aleph.Arithmetic.GaussianFractions.snGaussRat_universal_property
#print axioms Aleph.Arithmetic.GaussianFractions.swapGaussOneNegOne_involutive
#print axioms Aleph.Arithmetic.GaussianFractions.swapGaussOneNegOne_ne_zero
