def bornNum (x : Nat) : Nat :=
  x * x

def l1Prob (w W : Nat) : Rat :=
  (w : Rat) / (W : Rat)

theorem l1_total_is_sum_of_born_values :
    l1Prob (bornNum 3) (bornNum 3 + bornNum 4) = (9/25 : Rat) ∧
      l1Prob (bornNum 4) (bornNum 3 + bornNum 4) = (16/25 : Rat) ∧
        l1Prob (bornNum 3) (bornNum 3 + bornNum 4) +
          l1Prob (bornNum 4) (bornNum 3 + bornNum 4) = (1 : Rat) := by
  native_decide

theorem born_value_reencoding_3_4 :
    bornNum 3 = 9 ∧ bornNum 4 = 16 ∧ bornNum 3 + bornNum 4 = 25 := by
  decide

structure Lift where
  amp0 : Int
  amp1 : Int
  phase0 : Int
  phase1 : Int

def bornPair (l : Lift) : Nat × Nat :=
  (l.amp0.natAbs * l.amp0.natAbs, l.amp1.natAbs * l.amp1.natAbs)

theorem phase_invisible_to_born (a0 a1 p q p' q' : Int) :
    bornPair ⟨a0, a1, p, q⟩ = bornPair ⟨a0, a1, p', q'⟩ := by
  rfl

def sqI (x : Int) : Int :=
  x * x

theorem interference_not_l1 :
    sqI (1 + 1) ≠ sqI 1 + sqI 1 ∧
      sqI (1 + -1) ≠ sqI 1 + sqI (-1) ∧
        sqI 1 + sqI 1 = sqI 1 + sqI (-1) := by
  decide

def mask2 (s0 s1 : Bool) (w0 w1 : Nat) : Nat × Nat :=
  (if s0 then w0 else 0, if s1 then w1 else 0)

theorem conditioning_mask_idempotent (s0 s1 : Bool) (w0 w1 : Nat) :
    mask2 s0 s1 (mask2 s0 s1 w0 w1).1 (mask2 s0 s1 w0 w1).2 =
      mask2 s0 s1 w0 w1 := by
  cases s0 <;> cases s1 <;> rfl

def det2 (a b c d : Int) : Int :=
  a * d - b * c

theorem product_factors_and_bell_does_not :
    det2 1 1 0 0 = 0 ∧ det2 1 0 0 1 ≠ 0 := by
  decide

def kernelStep (k00 k01 k10 k11 v0 v1 : Int) : Int × Int :=
  (k00 * v0 + k01 * v1, k10 * v0 + k11 * v1)

def pathStep (k00 k01 k10 k11 v0 v1 : Int) : Int × Int :=
  (k00 * v0 + k01 * v1, k10 * v0 + k11 * v1)

theorem path_sum_step_eq_kernel (k00 k01 k10 k11 v0 v1 : Int) :
    pathStep k00 k01 k10 k11 v0 v1 = kernelStep k00 k01 k10 k11 v0 v1 ∧
      pathStep 0 1 1 0 1 0 = (0, 1) := by
  constructor
  · rfl
  · decide

def ampSq (z : Int) : Nat :=
  z.natAbs * z.natAbs

structure Kraus2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int

def krausCols (k : Kraus2) : (Nat × Nat) × (Nat × Nat) :=
  ((ampSq k.a00, ampSq k.a10), (ampSq k.a01, ampSq k.a11))

def addCols (x y : (Nat × Nat) × (Nat × Nat)) : (Nat × Nat) × (Nat × Nat) :=
  ((x.1.1 + y.1.1, x.1.2 + y.1.2), (x.2.1 + y.2.1, x.2.2 + y.2.2))

def shadowCols : List Kraus2 → (Nat × Nat) × (Nat × Nat)
  | [] => ((0, 0), (0, 0))
  | k :: ks => addCols (krausCols k) (shadowCols ks)

def identityKraus : List Kraus2 :=
  [⟨1, 0, 0, 1⟩]

def swapKraus : List Kraus2 :=
  [⟨0, 1, 1, 0⟩]

theorem population_shadow_columns :
    shadowCols identityKraus = ((1, 0), (0, 1)) ∧
      shadowCols swapKraus = ((0, 1), (1, 0)) ∧
        (shadowCols identityKraus).1.1 + (shadowCols identityKraus).1.2 = 1 ∧
          (shadowCols identityKraus).2.1 + (shadowCols identityKraus).2.2 = 1 ∧
            (shadowCols swapKraus).1.1 + (shadowCols swapKraus).1.2 = 1 ∧
              (shadowCols swapKraus).2.1 + (shadowCols swapKraus).2.2 = 1 := by
  decide

def rowParity (a b c : Bool) : Bool :=
  a.xor (b.xor c)

def syndrome (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Bool) :
    Bool × Bool × Bool × Bool × Bool × Bool :=
  ( rowParity x0 x1 x2
  , rowParity x3 x4 x5
  , rowParity x6 x7 x8
  , rowParity x0 x3 x6
  , rowParity x1 x4 x7
  , rowParity x2 x5 x8 )

def parity6 (y : Bool × Bool × Bool × Bool × Bool × Bool) : Bool :=
  y.1.xor (y.2.1.xor (y.2.2.1.xor (y.2.2.2.1.xor (y.2.2.2.2.1.xor y.2.2.2.2.2))))

theorem incidence_even (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Bool) :
    parity6 (syndrome x0 x1 x2 x3 x4 x5 x6 x7 x8) = false := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;>
    cases x5 <;> cases x6 <;> cases x7 <;> cases x8 <;> rfl

theorem no_noncontextual_assignment
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Bool)
    (h : syndrome x0 x1 x2 x3 x4 x5 x6 x7 x8 =
      (false, false, false, false, false, true)) : False := by
  have hEven := incidence_even x0 x1 x2 x3 x4 x5 x6 x7 x8
  rw [h] at hEven
  have hOdd : parity6 (false, false, false, false, false, true) = true := by rfl
  rw [hOdd] at hEven
  cases hEven

structure HilbertRep where
  dimension : Nat

def hilbertRepresentationMarker : String :=
  "stated:hilbert-representation"

structure StructureCert where
  claimId : String
  derived : Bool

inductive AuthorityToken where
  | minted

def authorityFromStructure (_s : StructureCert) : Option AuthorityToken :=
  none

theorem structure_does_not_mint_authority (s : StructureCert) :
    authorityFromStructure s = none := by
  rfl

structure Sec where
  ar : Int
  ai : Int
  br : Int
  bi : Int

def addSec (u v : Sec) : Sec :=
  ⟨u.ar + v.ar, u.ai + v.ai, u.br + v.br, u.bi + v.bi⟩

def bornSec (u : Sec) : Int :=
  u.ar * u.ar + u.ai * u.ai + u.br * u.br + u.bi * u.bi

def iabs (x : Int) : Int :=
  (x.natAbs : Int)

def imax (x y : Int) : Int :=
  if x ≥ y then x else y

def compSec (u : Sec) : Int :=
  let q1 := 2 * (u.ar * u.br + u.ai * u.bi)
  let q2 := 2 * (u.ar * u.bi - u.ai * u.br)
  let q3 := (u.ar * u.ar + u.ai * u.ai) - (u.br * u.br + u.bi * u.bi)
  imax (imax (iabs q1) (iabs q2)) (iabs q3)

def i3Sec (f : Sec → Int) (x y z : Sec) : Int :=
  f (addSec (addSec x y) z) - f (addSec x y) - f (addSec x z) - f (addSec y z) + f x + f y + f z

def pathX : Sec :=
  ⟨1, 0, 0, 0⟩

def pathY : Sec :=
  ⟨0, 0, 1, 0⟩

def pathZ : Sec :=
  ⟨0, 0, 0, 1⟩

theorem seven_readings :
    bornSec pathX = 1 ∧ bornSec pathY = 1 ∧ bornSec pathZ = 1 ∧
      bornSec (addSec pathX pathY) = 2 ∧
        bornSec (addSec pathX pathZ) = 2 ∧
          bornSec (addSec pathY pathZ) = 2 ∧
            bornSec (addSec (addSec pathX pathY) pathZ) = 3 ∧
              i3Sec bornSec pathX pathY pathZ = 0 ∧
                compSec pathX = 1 ∧ compSec pathY = 1 ∧ compSec pathZ = 1 ∧
                  compSec (addSec pathX pathY) = 2 ∧
                    compSec (addSec pathX pathZ) = 2 ∧
                      compSec (addSec pathY pathZ) = 2 ∧
                        compSec (addSec (addSec pathX pathY) pathZ) = 2 ∧
                          i3Sec compSec pathX pathY pathZ = -1 := by
  decide

def q1c (p q r s : Int) : Int :=
  2 * (p * r + q * s)

def q2c (p q r s : Int) : Int :=
  2 * (p * s - q * r)

def q3c (p q r s : Int) : Int :=
  (p * p + q * q) - (r * r + s * s)

theorem mixer_permutes_triple (p q r s : Int) :
    q1c (p + r) (q + s) (p - r) (q - s) = 2 * q3c p q r s ∧
      q2c (p + r) (q + s) (p - r) (q - s) = -2 * q2c p q r s ∧
        q3c (p + r) (q + s) (p - r) (q - s) = 2 * q1c p q r s := by
  unfold q1c q2c q3c
  grind

theorem quarter_permutes_triple (p q r s : Int) :
    q1c p q (-s) r = -q2c p q r s ∧
      q2c p q (-s) r = q1c p q r s ∧
        q3c p q (-s) r = q3c p q r s := by
  unfold q1c q2c q3c
  grind

def colSum (top bot : Int) : Nat :=
  top.natAbs * top.natAbs + bot.natAbs * bot.natAbs

def gramOff (a00 a01 a10 a11 : Int) : Int :=
  a00 * a01 + a10 * a11

def gramDiag (top bot : Int) : Int :=
  top * top + bot * bot

theorem column_sums_do_not_resolve_identity :
    colSum (⟨1, 1, 0, 0⟩ : Kraus2).a00 (⟨1, 1, 0, 0⟩ : Kraus2).a10 = 1 ∧
      colSum (⟨1, 1, 0, 0⟩ : Kraus2).a01 (⟨1, 1, 0, 0⟩ : Kraus2).a11 = 1 ∧
        gramOff (⟨1, 1, 0, 0⟩ : Kraus2).a00 (⟨1, 1, 0, 0⟩ : Kraus2).a01
          (⟨1, 1, 0, 0⟩ : Kraus2).a10 (⟨1, 1, 0, 0⟩ : Kraus2).a11 = 1 ∧
            gramDiag (⟨1, 0, 0, 1⟩ : Kraus2).a00 (⟨1, 0, 0, 1⟩ : Kraus2).a10 = 1 ∧
              gramDiag (⟨1, 0, 0, 1⟩ : Kraus2).a01 (⟨1, 0, 0, 1⟩ : Kraus2).a11 = 1 ∧
                gramOff (⟨1, 0, 0, 1⟩ : Kraus2).a00 (⟨1, 0, 0, 1⟩ : Kraus2).a01
                  (⟨1, 0, 0, 1⟩ : Kraus2).a10 (⟨1, 0, 0, 1⟩ : Kraus2).a11 = 0 := by
  decide

inductive ReadRole where
  | pureAmplitude
  | populationTable

def detOnRole (role : ReadRole) (a b c d : Int) : Option Int :=
  match role with
  | ReadRole.pureAmplitude => some (a * d - b * c)
  | ReadRole.populationTable => none

def bellPopulation : Nat × Nat × Nat × Nat :=
  (1 * 1, 0 * 0, 0 * 0, 1 * 1)

def mixturePopulation : Nat × Nat × Nat × Nat :=
  (1, 0, 0, 1)

theorem population_table_is_not_an_amplitude_test :
    bellPopulation = mixturePopulation ∧
      detOnRole ReadRole.pureAmplitude 1 0 0 1 = some 1 ∧
        detOnRole ReadRole.populationTable 1 0 0 1 = none ∧
          detOnRole ReadRole.pureAmplitude 1 1 0 0 = some 0 := by
  decide
