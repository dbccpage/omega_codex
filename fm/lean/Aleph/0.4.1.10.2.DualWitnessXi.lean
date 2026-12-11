import Aleph.«0.4.1.10.1.ConditionalDensityLift»

/-! # Finite alignment checks

Connect the source arithmetic to a supplied finite residual/witness pair.
Saturation here means equality in the norm pairing. It does not supply
membership in an affine residual class or annihilation of an operator image.
-/

namespace Aleph.ConditionalDensity

theorem slack_eq_mass_sub_dot (phi h : List Int) (hlen : phi.length = h.length) :
    slack phi h = (mass h : Int) - dotp phi h := by
  induction phi generalizing h with
  | nil =>
    cases h with
    | nil => rfl
    | cons x xs => simp at hlen
  | cons p ps ih =>
    cases h with
    | nil => simp at hlen
    | cons x xs =>
      have ht : ps.length = xs.length := by simpa using hlen
      simp only [slack, term, dotp, mass, Int.natCast_add, ih xs ht]
      omega

/-- The terms for an integer, coordinatewise dual-saturation receipt. -/
structure Saturation (phi h : List Int) : Prop where
  sameLength : phi.length = h.length
  unitBound : linfOk phi
  pairing : dotp phi h = (mass h : Int)

theorem Saturation.zeroSlack {phi h : List Int} (s : Saturation phi h) :
    slack phi h = 0 := by
  rw [slack_eq_mass_sub_dot _ _ s.sameLength, s.pairing, Int.sub_self]

/-- Nonzero residual coordinates must pair with their own sign. -/
theorem Saturation.signAt {phi h : List Int} (s : Saturation phi h)
    (i : Nat) (hi : i < h.length) (hp : i < phi.length) (hx : h[i] ≠ 0) :
    phi[i] = (if h[i] < 0 then -1 else 1) := by
  have go : ∀ (ps xs : List Int) (hl : ps.length = xs.length),
      linfOk ps → slack ps xs = 0 →
      ∀ (j : Nat) (hj : j < xs.length) (hk : j < ps.length), xs[j] ≠ 0 →
        ps[j] = (if xs[j] < 0 then -1 else 1) := by
    intro ps
    induction ps with
    | nil =>
      intro xs hl hu hz j hj hk
      simp at hk
    | cons p ps ih =>
      intro xs hl hu hz j hj hk
      cases xs with
      | nil => simp at hj
      | cons x xs =>
        have hl' : ps.length = xs.length := by simpa using hl
        have hz' : term p x = 0 ∧ slack ps xs = 0 :=
          add_nonneg_pair (term_nonneg p x hu.1) (slack_nonneg ps xs hl' hu.2) hz
        cases j with
        | zero => exact forced_sign p x hu.1 hz'.1
        | succ j =>
          exact ih xs hl' hu.2 hz'.2 j (by simpa using hj) (by simpa using hk)
  exact go phi h s.sameLength s.unitBound s.zeroSlack i hi hp hx

theorem mass_le_length (phi : List Int) (h : linfOk phi) : mass phi ≤ phi.length := by
  induction phi with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have h₁ := h.1
    have h₂ := ih h.2
    simp only [mass, List.length_cons]
    omega

/-- Discrete form of the witness mass bounds in Theorem 4.1. -/
theorem Saturation.dualMassBounds {phi h : List Int} (s : Saturation phi h)
    (hpos : 0 < mass h) : 1 ≤ mass phi ∧ mass phi ≤ h.length := by
  refine ⟨dual_mass_at_least_one phi h s.sameLength s.unitBound s.zeroSlack hpos, ?_⟩
  simpa only [s.sameLength] using mass_le_length phi s.unitBound

/-- Squared projector distance for supplied nonzero integer amplitude vectors.
Normalization is implicit. Inputs are amplitudes, not raw signed masses. -/
def squaredRayDistance? (u v : List Int) : Option Rat :=
  if u.length = v.length ∧ sumSq u ≠ 0 ∧ sumSq v ≠ 0 then
    some ((sumSq u * sumSq v - dotp u v * dotp u v : Int) /
      (sumSq u * sumSq v : Int) : Rat)
  else none

theorem squaredRayDistance?_bounds {u v : List Int} {q : Rat}
    (h : squaredRayDistance? u v = some q) : 0 ≤ q ∧ q ≤ 1 := by
  unfold squaredRayDistance? at h
  split at h
  next ht =>
    have hpos : 0 < sumSq u * sumSq v :=
      Int.mul_pos (by have := sumSq_nonneg u; omega) (by have := sumSq_nonneg v; omega)
    have hgap := cauchy_gap_nonneg u v ht.1
    have hd := sq_nonneg (dotp u v)
    have htop : sumSq u * sumSq v - dotp u v * dotp u v ≤ sumSq u * sumSq v := by omega
    injection h with hq
    rw [← hq]
    have hden : (0 : Rat) < ((sumSq u * sumSq v : Int) : Rat) := by exact_mod_cast hpos
    have hnum : (0 : Rat) ≤ ((sumSq u * sumSq v - dotp u v * dotp u v : Int) : Rat) := by
      exact_mod_cast hgap
    have hle : ((sumSq u * sumSq v - dotp u v * dotp u v : Int) : Rat) ≤
        ((sumSq u * sumSq v : Int) : Rat) := by exact_mod_cast htop
    have hinv := Rat.le_of_lt (Rat.inv_pos.mpr hden)
    rw [Rat.div_def]
    refine ⟨Rat.mul_nonneg hnum hinv, ?_⟩
    have hb := Rat.mul_le_mul_of_nonneg_right hle hinv
    rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt hden)] at hb
  next => contradiction

/-- Cross products of entries at distinct positions, in lexicographic pair order. -/
def pairProducts : List Nat → List Nat
  | [] => []
  | n :: ns => ns.map (n * ·) ++ pairProducts ns

/-- A symbolic squared distance: the offset minus twice the sum of square
roots of the listed radicands. -/
structure SquaredXi where
  offset : Rat
  radicands : List Rat
  deriving DecidableEq, Repr

/-- Exact radical expression for a supplied saturated pair with nonzero residual.
The overlap terms have one sign. The diagonal of their square contributes
`1/N`, where `N` is the witness mass. The remaining terms come in pairs. -/
def Saturation.squaredXi {phi h : List Int} (_s : Saturation phi h)
    (_hpos : 0 < mass h) : SquaredXi :=
  let N : Rat := mass phi
  let scale : Rat := (mass h : Rat) * N
  ⟨1 - 1 / N, (pairProducts (h.map Int.natAbs)).map
    (fun n : Nat => (n : Rat) / (scale * scale))⟩

/-- A conditional interpretation, requiring the caller to supply the root
values. This does not compute irrational roots in `Rat`. -/
def SquaredXi.eval (x : SquaredXi) (root : Rat → Rat) : Rat :=
  x.offset - 2 * (x.radicands.map root).sum

private theorem rootSum_nonneg (xs : List Rat) (root : Rat → Rat)
    (hr : ∀ x ∈ xs, 0 ≤ root x) : 0 ≤ (xs.map root).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    exact Rat.add_nonneg (hr x (by simp)) (ih (fun y hy => hr y (by simp [hy])))

/-- Strict upper bound on the symbolic squared distance under any nonnegative
root interpretation. It uses the witness mass bound, not numerical tolerances. -/
theorem Saturation.squaredXi_upper {phi h : List Int} (s : Saturation phi h)
    (hpos : 0 < mass h) (root : Rat → Rat)
    (hr : ∀ x ∈ (s.squaredXi hpos).radicands, 0 ≤ root x) :
    (s.squaredXi hpos).eval root ≤ 1 - 1 / (mass phi : Rat) ∧
      (1 - 1 / (mass phi : Rat)) < 1 := by
  have hN : (0 : Rat) < (mass phi : Rat) := by
    exact_mod_cast (show 0 < mass phi from s.dualMassBounds hpos |>.1)
  have hinv : 0 < (1 : Rat) / (mass phi : Rat) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr hN
  have hs := rootSum_nonneg _ root hr
  have htwo := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hs
  constructor
  · change _ - _ ≤ _
    have hle : (s.squaredXi hpos).eval root ≤ (s.squaredXi hpos).offset := by
      unfold SquaredXi.eval
      grind only [Rat.le_antisymm]
    exact hle
  · grind only [Rat.le_antisymm]

end Aleph.ConditionalDensity
