/-!
# OneConstantResponse — ANA-000-ALEPH (new lean4 folder for this program)

Distilled from the uploaded QM/GR + One-Constant package (2027-01-01).
Core Lean only (no Mathlib, no imports). AuthorityEffect: None.

Note: `atlas/ANA-000-ALEPH/` had no `lean4/` folder at main
`ad443409d61f83d196e49357496927c5d11412d1`; this PR creates it.

## What is ported, and how

The supplied `OneConstant.lean` is a Mathlib file (linear maps, tensor
products). Its *no-composition* content is ported here as plain
functions plus explicit law fields: a `Party` is two functions
`cmp rsp : Int → Int → Int` with commutativity / antisymmetry /
Leibniz and bilinearity in each argument stated as equations. The
carrier is presented as `Int` so that the additive rearrangements of
the original `abel` steps are closed by `omega` over opaque
`cmp`/`rsp` atoms; no linear-map library, no tensor product, and no
subsystem decomposition is used anywhere. The scalar action of a
constant `l` is Int multiplication `l * ·`.

## Claims mechanized here (evidence class per claim)

1. Exchange identity inside any party, and its defect form —
   PROVED (this file; content supplied as Lean in `OneConstant.lean`,
   ported core-only).
2. One conjugate pair kills every defect (`pair_kills_defect`); if the
   pair's bracket reaches every comparison, the whole party obeys the
   one constant (`whole_party_obeys`) — PROVED (this file).
3. `constants_agree` — PROVED (this file): two constants obeyed in one
   party differ by a scalar annihilating every double response.
4. Contextual congruence / future-faithful refinement criterion —
   PROVED (this file, fully generic, no algebra): for an equivalence
   relation `D`, `ker p ⊆ D` iff every `D`-respecting observable is
   constant on the fibres of `p`.

## Does NOT establish

- No tensor-product / two-subsystem `one_constant` theorem is claimed
  here: that part of the supplied file is Mathlib-only and is fenced,
  not ported. No subsystems are assumed or concluded.
- REFUTED in the source package and excluded: `C_rel` deriving GR or
  QM; all `d ≥ 5` moduli claims; dynamical halting; continuum /
  Lorentz / GR recovery. Named as fences only.
-/

namespace AlephOneConstant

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

/-- Contextual congruence criterion (future-faithful refinement), fully
generic. For an equivalence relation `D` (the demand congruence):
`ker p ⊆ D` iff every `D`-respecting observable is constant on the
fibres of the report `p`. The separating observable is `x ↦ D · x`. -/
theorem future_faithful_criterion {α β : Type} (p : α → β) (D : α → α → Prop)
    (hrefl : ∀ x, D x x) (hsymm : ∀ x y, D x y → D y x)
    (htrans : ∀ x y z, D x y → D y z → D x z) :
    (∀ x y, p x = p y → D x y) ↔
    (∀ (obs : α → (α → Prop)), (∀ x y, D x y → obs x = obs y) →
      ∀ x y, p x = p y → obs x = obs y) := by
  constructor
  · intro h obs hobs x y hxy
    exact hobs x y (h x y hxy)
  · intro h x y hxy
    have key := h (fun a b => D b a) (fun a b hab => funext fun c => propext (Iff.intro
      (fun hc => htrans c a b hc hab)
      (fun hc => htrans c b a hc (hsymm a b hab)))) x y hxy
    have hcc := congrFun key x
    exact Eq.mp hcc (hrefl x)

end AlephOneConstant

#print axioms AlephOneConstant.Party.pair_kills_defect
#print axioms AlephOneConstant.Party.whole_party_obeys
#print axioms AlephOneConstant.Party.constants_agree
#print axioms AlephOneConstant.Party.exchange_defect
#print axioms AlephOneConstant.future_faithful_criterion
