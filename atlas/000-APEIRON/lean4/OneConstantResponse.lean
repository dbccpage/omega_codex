/-!
# OneConstantResponse — 000-APEIRON

Distilled from the uploaded QM/GR + One-Constant package (2027-01-01).
Core Lean only (no Mathlib, no imports). AuthorityEffect: None.

The `Party` machinery below is the same core-only port of the supplied
Mathlib `OneConstant.lean` no-composition content used in
`atlas/ANA-000-ALEPH/lean4/OneConstantResponse.lean` (plain functions
plus law fields, carrier `Int`, additive steps by `omega` over opaque
atoms), included here so this program's file is standalone. The new
content for APEIRON is at the end: the distinct-constants
contradiction, the classical-pair theorem, and reversible preservation
of classicality in generic function form.

## Claims mechanized here (evidence class per claim)

1. Distinct constants contradict — PROVED (this file), finite form of
   the CHECKED Python result (`convergence_check.py`, 23/23 PASS,
   re-run 2027-01-01: constants (0,1) give 144 contradictory index
   choices out of 729; (1,1) and (0,0) give 0): if one party obeys
   both `0` and `1` via reaching conjugate pairs, every double
   response is `0`; a single nonzero double response (witness value
   `5` in the corollary) is therefore impossible.
2. Classical pair makes all classical — PROVED (this file; supplied
   Lean `classical_pair_makes_all_classical`, ported core-only): one
   classical conjugate pair whose bracket reaches everything makes
   comparing order-free for the whole party.
3. Reversible preservation of classicality — PROVED (this file,
   generic function form, no algebra): a bijection preserving `cmp`
   sends order-free comparisons to order-free comparisons. The
   measure-and-write operation of the Python suite escapes this
   precisely because it is irreversible (CHECKED, convergence suite).

## Does NOT establish

- No derivation of QM or GR; no claim that a physical system *is* a
  `Party` here. The contradiction is inside one party with both
  constants obeyed and a reaching pair for each.
- REFUTED in the source package and excluded: the mixed commutator
  selecting gravity; `C_rel` deriving GR or QM; continuum recovery.
  Named as fences only.
-/

namespace ApeironOneConstant

/-- A party of comparisons and responses, with plain functions and
their laws as fields. `cmp` is the comparison product, `rsp` the
response bracket; bilinearity in each argument is spelled out. -/
structure Party where
  cmp : Int → Int → Int
  rsp : Int → Int → Int
  cmp_comm : ∀ a b, cmp a b = cmp b a
  rsp_anti : ∀ a b, rsp a b = -rsp b a
  leibniz : ∀ a b c, rsp a (cmp b c) = cmp (rsp a b) c + cmp b (rsp a c)
  cmp_add_l : ∀ a b c, cmp (a + b) c = cmp a c + cmp b c
  cmp_add_r : ∀ a b c, cmp a (b + c) = cmp a b + cmp a c
  cmp_neg_l : ∀ a b, cmp (-a) b = -cmp a b
  cmp_neg_r : ∀ a b, cmp a (-b) = -cmp a b
  cmp_zero_l : ∀ b, cmp 0 b = 0
  cmp_smul_l : ∀ (l a b : Int), cmp (l * a) b = l * cmp a b
  cmp_smul_r : ∀ (l a b : Int), cmp a (l * b) = l * cmp a b
  rsp_add_l : ∀ a b c, rsp (a + b) c = rsp a c + rsp b c
  rsp_add_r : ∀ a b c, rsp a (b + c) = rsp a b + rsp a c
  rsp_neg_l : ∀ a b, rsp (-a) b = -rsp a b
  rsp_neg_r : ∀ a b, rsp a (-b) = -rsp a b
  rsp_smul_l : ∀ (l a b : Int), rsp (l * a) b = l * rsp a b
  rsp_smul_r : ∀ (l a b : Int), rsp a (l * b) = l * rsp a b

namespace Party

/-- Order-dependence of comparing: compare with `a` then `c`, minus
`c` then `a`. -/
def loop (P : Party) (c a x : Int) : Int :=
  P.cmp c (P.cmp a x) - P.cmp a (P.cmp c x)

/-- How far the pair `x, d` is from obeying the constant `l`, on `y`. -/
def defect (P : Party) (l x d y : Int) : Int :=
  P.loop x d y + l * P.rsp (P.rsp x d) y

/-- `z` obeys the constant `l` against every comparison of the party.
For `l = 0` this says comparing with `z` is order-free: `z` is classical. -/
def Obeys (P : Party) (l z : Int) : Prop :=
  ∀ x y, P.defect l z x y = 0

/-- Jacobi, weighted by `l`, so it is no condition at all when `l = 0`. -/
def JacobiAt (P : Party) (l : Int) : Prop :=
  ∀ a b c, l * (P.rsp (P.rsp a b) c + P.rsp (P.rsp b c) a + P.rsp (P.rsp c a) b) = 0

theorem rsp_cmp (P : Party) (c d y : Int) :
    P.rsp (P.cmp c d) y = P.cmp d (P.rsp c y) + P.cmp c (P.rsp d y) := by
  have h1 : P.rsp (P.cmp c d) y = -P.rsp y (P.cmp c d) := P.rsp_anti _ _
  have h2 : P.rsp y (P.cmp c d) = P.cmp (P.rsp y c) d + P.cmp c (P.rsp y d) := P.leibniz _ _ _
  have h3 : P.cmp (P.rsp y c) d = -P.cmp (P.rsp c y) d := by
    have a : P.rsp y c = -P.rsp c y := P.rsp_anti _ _
    rw [a]; exact P.cmp_neg_l _ _
  have h4 : P.cmp c (P.rsp y d) = -P.cmp c (P.rsp d y) := by
    have a : P.rsp y d = -P.rsp d y := P.rsp_anti _ _
    rw [a]; exact P.cmp_neg_r _ _
  have h5 : P.cmp (P.rsp c y) d = P.cmp d (P.rsp c y) := P.cmp_comm _ _
  omega

/-- The exchange identity inside ANY party. No subsystems occur in it. -/
theorem exchange_internal (P : Party) (c d v x : Int) :
    P.loop x d (P.rsp c v) + P.loop x c (P.rsp d v)
      = P.loop d v (P.rsp c x) + P.loop c v (P.rsp d x) := by
  have h := P.leibniz (P.cmp c d) v x
  rw [P.rsp_cmp, P.rsp_cmp, P.rsp_cmp] at h
  rw [P.leibniz, P.leibniz] at h
  simp only [P.cmp_add_l, P.cmp_add_r] at h
  have e1 : P.cmp (P.rsp c v) x = P.cmp x (P.rsp c v) := P.cmp_comm _ _
  have e2 : P.cmp (P.rsp d v) x = P.cmp x (P.rsp d v) := P.cmp_comm _ _
  have e1' : P.cmp d (P.cmp (P.rsp c v) x) = P.cmp d (P.cmp x (P.rsp c v)) := congrArg _ e1
  have e2' : P.cmp c (P.cmp (P.rsp d v) x) = P.cmp c (P.cmp x (P.rsp d v)) := congrArg _ e2
  have e3 : P.cmp (P.cmp d (P.rsp c v)) x = P.cmp x (P.cmp d (P.rsp c v)) := P.cmp_comm _ _
  have e4 : P.cmp (P.cmp c (P.rsp d v)) x = P.cmp x (P.cmp c (P.rsp d v)) := P.cmp_comm _ _
  unfold loop at *
  omega

theorem defect_anti (P : Party) (l x d y : Int) :
    P.defect l x d y = -P.defect l d x y := by
  have h2 : P.rsp (P.rsp x d) y = -P.rsp (P.rsp d x) y := by
    have a : P.rsp x d = -P.rsp d x := P.rsp_anti _ _
    rw [a]; exact P.rsp_neg_l _ _
  have h3 : l * P.rsp (P.rsp x d) y = -(l * P.rsp (P.rsp d x) y) := by
    rw [h2, Int.mul_neg]
  unfold defect loop
  omega

/-- The exchange identity survives subtraction of any constant. -/
theorem exchange_defect (P : Party) (l c d v x : Int) :
    P.defect l x d (P.rsp c v) + P.defect l x c (P.rsp d v)
      = P.defect l d v (P.rsp c x) + P.defect l c v (P.rsp d x) := by
  have h := P.exchange_internal c d v x
  have h1 : P.rsp (P.rsp c v) (P.rsp d x) = P.rsp (P.rsp x d) (P.rsp c v) := by
    have a1 : P.rsp (P.rsp c v) (P.rsp d x) = -P.rsp (P.rsp d x) (P.rsp c v) := P.rsp_anti _ _
    have b : P.rsp (P.rsp d x) (P.rsp c v) = -P.rsp (P.rsp x d) (P.rsp c v) := by
      have a2 : P.rsp d x = -P.rsp x d := P.rsp_anti _ _
      rw [a2]; exact P.rsp_neg_l _ _
    omega
  have h2 : P.rsp (P.rsp d v) (P.rsp c x) = P.rsp (P.rsp x c) (P.rsp d v) := by
    have a1 : P.rsp (P.rsp d v) (P.rsp c x) = -P.rsp (P.rsp c x) (P.rsp d v) := P.rsp_anti _ _
    have b : P.rsp (P.rsp c x) (P.rsp d v) = -P.rsp (P.rsp x c) (P.rsp d v) := by
      have a2 : P.rsp c x = -P.rsp x c := P.rsp_anti _ _
      rw [a2]; exact P.rsp_neg_l _ _
    omega
  have h1' : l * P.rsp (P.rsp c v) (P.rsp d x) = l * P.rsp (P.rsp x d) (P.rsp c v) :=
    congrArg (fun t => l * t) h1
  have h2' : l * P.rsp (P.rsp d v) (P.rsp c x) = l * P.rsp (P.rsp x c) (P.rsp d v) :=
    congrArg (fun t => l * t) h2
  unfold defect
  omega

/-- The response generated by an obeying element is cyclic. -/
theorem cyclic (P : Party) {l z : Int} (hz : P.Obeys l z) (x d v : Int) :
    P.defect l x d (P.rsp z v) = P.defect l d v (P.rsp z x) := by
  have h := P.exchange_defect l z d v x
  have a1 : P.defect l z x (P.rsp d v) = 0 := hz _ _
  have a2 : P.defect l z v (P.rsp d x) = 0 := hz _ _
  have a3 : P.defect l x z (P.rsp d v) = -P.defect l z x (P.rsp d v) := P.defect_anti _ _ _ _
  omega

theorem swap (P : Party) {l z : Int} (hz : P.Obeys l z) (x d v : Int) :
    P.defect l x d (P.rsp z v) = -P.defect l x v (P.rsp z d) := by
  have h1 := P.cyclic hz x d v
  have h2 := P.cyclic hz d v x
  have h3 : P.defect l v x (P.rsp z d) = -P.defect l x v (P.rsp z d) := P.defect_anti _ _ _ _
  omega

/-- Moving an obeying element through a comparison. -/
theorem through (P : Party) {l m : Int} (hm : P.Obeys l m) (x y : Int) :
    P.cmp x (P.cmp m y) = P.cmp m (P.cmp x y) + l * P.rsp (P.rsp m x) y := by
  have h := hm x y
  unfold defect loop at h
  omega

/-- Comparing with an obeying element commutes with every defect. -/
theorem defect_cmp (P : Party) {l : Int} (hJ : P.JacobiAt l) {m : Int} (hm : P.Obeys l m)
    (x d y : Int) :
    P.defect l x d (P.cmp m y) = P.cmp m (P.defect l x d y) := by
  have j1 : l * P.cmp (P.rsp (P.rsp m x) d) y + l * P.cmp (P.rsp (P.rsp x d) m) y
      + l * P.cmp (P.rsp (P.rsp d m) x) y = 0 := by
    have h0 := hJ m x d
    have h1 : P.cmp (l * (P.rsp (P.rsp m x) d + P.rsp (P.rsp x d) m + P.rsp (P.rsp d m) x)) y
        = l * P.cmp (P.rsp (P.rsp m x) d) y + l * P.cmp (P.rsp (P.rsp x d) m) y
          + l * P.cmp (P.rsp (P.rsp d m) x) y := by
      rw [P.cmp_smul_l, P.cmp_add_l, P.cmp_add_l, Int.mul_add, Int.mul_add]
    rw [h0] at h1
    have hz : P.cmp (0 : Int) y = 0 := P.cmp_zero_l _
    omega
  have e : P.rsp (P.rsp m d) x = -P.rsp (P.rsp d m) x := by
    have a1 : P.rsp m d = -P.rsp d m := P.rsp_anti _ _
    rw [a1]; exact P.rsp_neg_l _ _
  have e' : l * P.cmp (P.rsp (P.rsp m d) x) y = -(l * P.cmp (P.rsp (P.rsp d m) x) y) := by
    have b : P.cmp (P.rsp (P.rsp m d) x) y = -P.cmp (P.rsp (P.rsp d m) x) y := by
      rw [e]; exact P.cmp_neg_l _ _
    have h := congrArg (fun t => l * t) b
    rwa [Int.mul_neg] at h
  have x1 : P.cmp x (P.cmp d (P.cmp m y))
      = P.cmp x (P.cmp m (P.cmp d y)) + l * P.cmp x (P.rsp (P.rsp m d) y) := by
    rw [P.through hm d y, P.cmp_add_r, P.cmp_smul_r]
  have x2 : P.cmp d (P.cmp x (P.cmp m y))
      = P.cmp d (P.cmp m (P.cmp x y)) + l * P.cmp d (P.rsp (P.rsp m x) y) := by
    rw [P.through hm x y, P.cmp_add_r, P.cmp_smul_r]
  have x3 : P.cmp x (P.cmp m (P.cmp d y))
      = P.cmp m (P.cmp x (P.cmp d y)) + l * P.rsp (P.rsp m x) (P.cmp d y) :=
    P.through hm x (P.cmp d y)
  have x4 : P.cmp d (P.cmp m (P.cmp x y))
      = P.cmp m (P.cmp d (P.cmp x y)) + l * P.rsp (P.rsp m d) (P.cmp x y) :=
    P.through hm d (P.cmp x y)
  have l1' : l * P.rsp (P.rsp x d) (P.cmp m y)
      = l * P.cmp (P.rsp (P.rsp x d) m) y + l * P.cmp m (P.rsp (P.rsp x d) y) := by
    rw [P.leibniz, Int.mul_add]
  have l2' : l * P.rsp (P.rsp m x) (P.cmp d y)
      = l * P.cmp (P.rsp (P.rsp m x) d) y + l * P.cmp d (P.rsp (P.rsp m x) y) := by
    rw [P.leibniz, Int.mul_add]
  have l3' : l * P.rsp (P.rsp m d) (P.cmp x y)
      = l * P.cmp (P.rsp (P.rsp m d) x) y + l * P.cmp x (P.rsp (P.rsp m d) y) := by
    rw [P.leibniz, Int.mul_add]
  have a1 : P.cmp m (P.cmp x (P.cmp d y) - P.cmp d (P.cmp x y) + l * P.rsp (P.rsp x d) y)
      = P.cmp m (P.cmp x (P.cmp d y)) - P.cmp m (P.cmp d (P.cmp x y))
        + P.cmp m (l * P.rsp (P.rsp x d) y) := by
    have s1 : P.cmp x (P.cmp d y) - P.cmp d (P.cmp x y) + l * P.rsp (P.rsp x d) y
        = (P.cmp x (P.cmp d y) + -(P.cmp d (P.cmp x y))) + l * P.rsp (P.rsp x d) y := by omega
    rw [s1, P.cmp_add_r, P.cmp_add_r, P.cmp_neg_r]
    omega
  have a2 : P.cmp m (l * P.rsp (P.rsp x d) y) = l * P.cmp m (P.rsp (P.rsp x d) y) :=
    P.cmp_smul_r _ _ _
  unfold defect loop at *
  omega

/-- An obeying factor comes out of a defect. -/
theorem defect_mul (P : Party) {l m : Int} (hm : P.Obeys l m) (x v y : Int) :
    P.defect l x (P.cmp m v) y = P.cmp m (P.defect l x v y) := by
  have o : ∀ t, P.cmp (P.cmp m v) t = P.cmp m (P.cmp v t) + l * P.rsp (P.rsp m t) v := by
    intro t
    have h1 : P.cmp (P.cmp m v) t = P.cmp t (P.cmp m v) := P.cmp_comm _ _
    have h2 := P.through hm t v
    have h3 : P.cmp m (P.cmp t v) = P.cmp m (P.cmp v t) := by rw [P.cmp_comm t v]
    omega
  have ox : P.cmp x (P.cmp (P.cmp m v) y)
      = P.cmp x (P.cmp m (P.cmp v y)) + l * P.cmp x (P.rsp (P.rsp m y) v) := by
    rw [o y, P.cmp_add_r, P.cmp_smul_r]
  have oy := o (P.cmp x y)
  have t1 : P.cmp x (P.cmp m (P.cmp v y))
      = P.cmp m (P.cmp x (P.cmp v y)) + l * P.rsp (P.rsp m x) (P.cmp v y) :=
    P.through hm x (P.cmp v y)
  have l1' : l * P.rsp (P.rsp m x) (P.cmp v y)
      = l * P.cmp (P.rsp (P.rsp m x) v) y + l * P.cmp v (P.rsp (P.rsp m x) y) := by
    rw [P.leibniz, Int.mul_add]
  have s_rsp : l * P.rsp (P.rsp x (P.cmp m v)) y
      = (l * P.cmp v (P.rsp (P.rsp x m) y) + l * P.cmp (P.rsp x m) (P.rsp v y))
        + (l * P.cmp (P.rsp x v) (P.rsp m y) + l * P.cmp m (P.rsp (P.rsp x v) y)) := by
    rw [P.leibniz, P.rsp_add_l, P.rsp_cmp, P.rsp_cmp, Int.mul_add, Int.mul_add, Int.mul_add]
  have s_oy : l * P.rsp (P.rsp m (P.cmp x y)) v
      = (l * P.cmp y (P.rsp (P.rsp m x) v) + l * P.cmp (P.rsp m x) (P.rsp y v))
        + (l * P.cmp (P.rsp m y) (P.rsp x v) + l * P.cmp x (P.rsp (P.rsp m y) v)) := by
    rw [P.leibniz, P.rsp_add_l, P.rsp_cmp, P.rsp_cmp, Int.mul_add, Int.mul_add, Int.mul_add]
  have e1a : P.cmp v (P.rsp (P.rsp x m) y) = -P.cmp v (P.rsp (P.rsp m x) y) := by
    have a1 : P.rsp (P.rsp x m) y = -P.rsp (P.rsp m x) y := by
      have b1 : P.rsp x m = -P.rsp m x := P.rsp_anti _ _
      rw [b1]; exact P.rsp_neg_l _ _
    rw [a1]; exact P.cmp_neg_r _ _
  have e1a' : l * P.cmp v (P.rsp (P.rsp x m) y) = -(l * P.cmp v (P.rsp (P.rsp m x) y)) := by
    have h := congrArg (fun t => l * t) e1a
    rwa [Int.mul_neg] at h
  have e1b : P.cmp (P.rsp x m) (P.rsp v y) = P.cmp (P.rsp m x) (P.rsp y v) := by
    have a1 : P.cmp (P.rsp x m) (P.rsp v y) = -P.cmp (P.rsp m x) (P.rsp v y) := by
      have b1 : P.rsp x m = -P.rsp m x := P.rsp_anti _ _
      rw [b1]; exact P.cmp_neg_l _ _
    have a2 : P.rsp v y = -P.rsp y v := P.rsp_anti _ _
    have a3 : P.cmp (P.rsp m x) (P.rsp v y) = -P.cmp (P.rsp m x) (P.rsp y v) := by
      rw [a2]; exact P.cmp_neg_r _ _
    omega
  have e1b' : l * P.cmp (P.rsp x m) (P.rsp v y) = l * P.cmp (P.rsp m x) (P.rsp y v) :=
    congrArg (fun t => l * t) e1b
  have e6 : P.cmp (P.rsp x v) (P.rsp m y) = P.cmp (P.rsp m y) (P.rsp x v) := P.cmp_comm _ _
  have e6' : l * P.cmp (P.rsp x v) (P.rsp m y) = l * P.cmp (P.rsp m y) (P.rsp x v) :=
    congrArg (fun t => l * t) e6
  have e7 : P.cmp (P.rsp (P.rsp m x) v) y = P.cmp y (P.rsp (P.rsp m x) v) := P.cmp_comm _ _
  have e7' : l * P.cmp (P.rsp (P.rsp m x) v) y = l * P.cmp y (P.rsp (P.rsp m x) v) :=
    congrArg (fun t => l * t) e7
  have a1 : P.cmp m (P.cmp x (P.cmp v y) - P.cmp v (P.cmp x y) + l * P.rsp (P.rsp x v) y)
      = P.cmp m (P.cmp x (P.cmp v y)) - P.cmp m (P.cmp v (P.cmp x y))
        + P.cmp m (l * P.rsp (P.rsp x v) y) := by
    have s1 : P.cmp x (P.cmp v y) - P.cmp v (P.cmp x y) + l * P.rsp (P.rsp x v) y
        = (P.cmp x (P.cmp v y) + -(P.cmp v (P.cmp x y))) + l * P.rsp (P.rsp x v) y := by omega
    rw [s1, P.cmp_add_r, P.cmp_add_r, P.cmp_neg_r]
    omega
  have a2 : P.cmp m (l * P.rsp (P.rsp x v) y) = l * P.cmp m (P.rsp (P.rsp x v) y) :=
    P.cmp_smul_r _ _ _
  unfold defect loop at *
  omega

/-- **One conjugate pair fixes the constant.** If `n` and `m` obey `l`
against everything, then `{n, m}` annihilates the defect of every
other pair. No subsystems are assumed. -/
theorem pair_kills_defect (P : Party) {l : Int} (hJ : P.JacobiAt l) {n m : Int}
    (hn : P.Obeys l n) (hm : P.Obeys l m) (x d v : Int) :
    P.defect l x d (P.cmp (P.rsp n m) v) = 0 := by
  have hadd : ∀ s t, P.defect l x d (s + t) = P.defect l x d s + P.defect l x d t := by
    intro s t
    have s1 : P.cmp d (s + t) = P.cmp d s + P.cmp d t := P.cmp_add_r _ _ _
    have s2 : P.cmp x (P.cmp d (s + t)) = P.cmp x (P.cmp d s) + P.cmp x (P.cmp d t) := by
      rw [s1]; exact P.cmp_add_r _ _ _
    have s4 : P.cmp x (s + t) = P.cmp x s + P.cmp x t := P.cmp_add_r _ _ _
    have s5 : P.cmp d (P.cmp x (s + t)) = P.cmp d (P.cmp x s) + P.cmp d (P.cmp x t) := by
      rw [s4]; exact P.cmp_add_r _ _ _
    have s3 : P.rsp (P.rsp x d) (s + t) = P.rsp (P.rsp x d) s + P.rsp (P.rsp x d) t :=
      P.rsp_add_r _ _ _
    have s3' : l * P.rsp (P.rsp x d) (s + t) = l * P.rsp (P.rsp x d) s + l * P.rsp (P.rsp x d) t := by
      rw [s3, Int.mul_add]
    unfold defect loop
    omega
  have h := P.swap hn x d (P.cmp m v)
  have l1 : P.rsp n (P.cmp m v) = P.cmp (P.rsp n m) v + P.cmp m (P.rsp n v) := P.leibniz _ _ _
  rw [l1, hadd] at h
  have dc : P.defect l x d (P.cmp m (P.rsp n v)) = P.cmp m (P.defect l x d (P.rsp n v)) :=
    P.defect_cmp hJ hm x d (P.rsp n v)
  have dm : P.defect l x (P.cmp m v) (P.rsp n d) = P.cmp m (P.defect l x v (P.rsp n d)) :=
    P.defect_mul hm x v (P.rsp n d)
  have sw : P.defect l x d (P.rsp n v) = -P.defect l x v (P.rsp n d) := P.swap hn x d v
  have cmsw : P.cmp m (P.defect l x d (P.rsp n v)) = P.cmp m (-P.defect l x v (P.rsp n d)) :=
    congrArg _ sw
  have neg1 : P.cmp m (-P.defect l x v (P.rsp n d)) = -P.cmp m (P.defect l x v (P.rsp n d)) :=
    P.cmp_neg_r _ _
  omega

/-- If every comparison is reached by comparing with `{n, m}` (for
instance `{n, m} = 1` acting invertibly), the whole party obeys `l`. -/
theorem whole_party_obeys (P : Party) {l : Int} (hJ : P.JacobiAt l) {n m : Int}
    (hn : P.Obeys l n) (hm : P.Obeys l m)
    (hs : ∀ y, ∃ v, P.cmp (P.rsp n m) v = y) (z : Int) : P.Obeys l z := by
  intro x y
  obtain ⟨v, rfl⟩ := hs y
  exact P.pair_kills_defect hJ hn hm z x v

/-- Two constants in one party: if one pair obeys `l` and another
obeys `l'`, and both brackets reach everything, the difference of the
constants kills every double response. -/
theorem constants_agree (P : Party) {l l' : Int} (hJ : P.JacobiAt l) (hJ' : P.JacobiAt l')
    {n m n' m' : Int}
    (hn : P.Obeys l n) (hm : P.Obeys l m) (hs : ∀ y, ∃ v, P.cmp (P.rsp n m) v = y)
    (hn' : P.Obeys l' n') (hm' : P.Obeys l' m') (hs' : ∀ y, ∃ v, P.cmp (P.rsp n' m') v = y)
    (a b c : Int) : (l - l') * P.rsp (P.rsp a b) c = 0 := by
  have h := P.whole_party_obeys hJ hn hm hs a b c
  have h' := P.whole_party_obeys hJ' hn' hm' hs' a b c
  unfold defect at h h'
  rw [Int.sub_mul]
  omega

end Party
/-- `Obeys 0` is exactly order-freedom of comparing. -/
theorem obeys_zero_iff (P : Party) (z : Int) :
    P.Obeys 0 z ↔ ∀ x y, P.loop z x y = 0 := by
  constructor
  · intro h x y
    have := h x y
    unfold Party.defect at this
    omega
  · intro h x y
    have hz := h x y
    unfold Party.defect
    omega

/-- Classical case, with no Jacobi premise: one classical conjugate
pair makes comparing order-free for everything in the same party. -/
theorem classical_pair_makes_all_classical (P : Party) {n m : Int}
    (hn : ∀ x y, P.loop n x y = 0) (hm : ∀ x y, P.loop m x y = 0)
    (hs : ∀ y, ∃ v, P.cmp (P.rsp n m) v = y) (z x y : Int) :
    P.loop z x y = 0 := by
  have hJ : P.JacobiAt 0 := fun a b c => Int.zero_mul _
  have h := P.whole_party_obeys hJ ((obeys_zero_iff P n).mpr hn) ((obeys_zero_iff P m).mpr hm) hs z
  exact (obeys_zero_iff P z).mp h x y

/-- Distinct constants in one party contradict a nonzero double
response: the difference `0 - 1` kills every double response, so a
party obeying both constants has none. -/
theorem distinct_constants_contradiction (P : Party)
    (hJ0 : P.JacobiAt 0) (hJ1 : P.JacobiAt 1)
    {n m n' m' : Int}
    (hn : P.Obeys 0 n) (hm : P.Obeys 0 m) (hs : ∀ y, ∃ v, P.cmp (P.rsp n m) v = y)
    (hn' : P.Obeys 1 n') (hm' : P.Obeys 1 m') (hs' : ∀ y, ∃ v, P.cmp (P.rsp n' m') v = y)
    (a b c : Int) (hD : P.rsp (P.rsp a b) c ≠ 0) : False := by
  have h := P.constants_agree hJ0 hJ1 hn hm hs hn' hm' hs' a b c
  have h2 : (0 - 1 : Int) * P.rsp (P.rsp a b) c = -P.rsp (P.rsp a b) c := by omega
  rw [h2] at h
  omega

/-- The same contradiction with the exhibited nonzero witness value
`5`: no party as above can have `rsp (rsp a b) c = 5`. -/
theorem distinct_constants_witness_five (P : Party)
    (hJ0 : P.JacobiAt 0) (hJ1 : P.JacobiAt 1)
    {n m n' m' : Int}
    (hn : P.Obeys 0 n) (hm : P.Obeys 0 m) (hs : ∀ y, ∃ v, P.cmp (P.rsp n m) v = y)
    (hn' : P.Obeys 1 n') (hm' : P.Obeys 1 m') (hs' : ∀ y, ∃ v, P.cmp (P.rsp n' m') v = y)
    (a b c : Int) (hD : P.rsp (P.rsp a b) c = 5) : False :=
  distinct_constants_contradiction P hJ0 hJ1 hn hm hs hn' hm' hs' a b c (by rw [hD]; decide)

end ApeironOneConstant

/-- Reversible preservation of classicality, generic function form.
No algebra: classicality of `z` is the equation
`cmp z (cmp x y) = cmp x (cmp z y)`. A bijection `f` with inverse `g`
that preserves `cmp` sends classical elements to classical elements.
Irreversible maps (measure-and-write) are not covered — that is the
point of the hypothesis. -/
theorem reversible_preserves_classical {α : Type} (cmp : α → α → α)
    (f g : α → α) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (hf : ∀ a b, f (cmp a b) = cmp (f a) (f b))
    {z : α} (hz : ∀ x y, cmp z (cmp x y) = cmp x (cmp z y)) (x y : α) :
    cmp (f z) (cmp x y) = cmp x (cmp (f z) y) := by
  have e1 : cmp (f z) (cmp x y) = f (cmp z (cmp (g x) (g y))) := by
    have s1 : cmp x y = cmp (f (g x)) (f (g y)) := by rw [hfg, hfg]
    have s2 : cmp (f (g x)) (f (g y)) = f (cmp (g x) (g y)) := (hf _ _).symm
    have s3 : cmp (f z) (f (cmp (g x) (g y))) = f (cmp z (cmp (g x) (g y))) := (hf _ _).symm
    calc cmp (f z) (cmp x y) = cmp (f z) (cmp (f (g x)) (f (g y))) := by rw [s1]
      _ = cmp (f z) (f (cmp (g x) (g y))) := by rw [s2]
      _ = f (cmp z (cmp (g x) (g y))) := s3
  have e2 : cmp x (cmp (f z) y) = f (cmp (g x) (cmp z (g y))) := by
    calc cmp x (cmp (f z) y) = cmp (f (g x)) (cmp (f z) (f (g y))) := by rw [hfg, hfg]
      _ = cmp (f (g x)) (f (cmp z (g y))) := by rw [← hf z (g y)]
      _ = f (cmp (g x) (cmp z (g y))) := (hf _ _).symm
  rw [e1, e2, hz]

#print axioms ApeironOneConstant.classical_pair_makes_all_classical
#print axioms ApeironOneConstant.distinct_constants_contradiction
#print axioms ApeironOneConstant.distinct_constants_witness_five
#print axioms reversible_preserves_classical
