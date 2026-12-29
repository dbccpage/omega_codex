/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignOrbits.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-!
# Fermion sign on finite graphs: the two summation steps

Core Lean 4 only (no Mathlib). Two steps that earlier records left in prose:

1. `involution_sum_zero`: on a finite list of configurations that a map `tau`
   permutes, if `tau` reverses the signed weight, the signed sum is zero.
2. `meron_reduction`: summing the per-orbit identity over a finite list of
   breakup graphs, each with a positive orbit weight `w` and meron flags,
   leaves only the meron-free graphs, each contributing `w * 2^k`, and the
   total is nonnegative.

Check with `lean FermionSignOrbits.lean` (Lean 4.35.0).
-/

namespace FermionSignOrbits

/-- Signed orbit of one breakup graph with cluster flags (true = meron). -/
def orbitSigns : List Bool → List Int
  | [] => [1]
  | meron :: rest =>
    orbitSigns rest ++ (orbitSigns rest).map (fun s => if meron then -s else s)

theorem sum_neg (xs : List Int) : (xs.map (fun x => -x)).sum = -xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem orbit_sum (flags : List Bool) :
    (orbitSigns flags).sum = if true ∈ flags then 0 else (2 : Int) ^ flags.length := by
  induction flags with
  | nil => simp [orbitSigns]
  | cons f rest ih =>
    cases f with
    | true =>
      simp only [orbitSigns, ite_true, List.sum_append]
      have : (List.map (fun s => -s) (orbitSigns rest)).sum = -(orbitSigns rest).sum :=
        sum_neg _
      simp [this]
      omega
    | false =>
      simp only [orbitSigns, Bool.false_eq_true, ite_false, List.sum_append, List.map_id']
      rw [ih]
      by_cases h : true ∈ rest
      · simp [h]
      · simp [h, List.length_cons, Int.pow_succ]; omega

theorem perm_sum {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => omega

/-- Step 1. A sign-reversing map that permutes a finite list cancels its signed sum. -/
theorem involution_sum_zero {α : Type} (cs : List α) (f : α → Int) (tau : α → α)
    (hperm : (cs.map tau).Perm cs) (hrev : ∀ c, f (tau c) = - f c) :
    (cs.map f).sum = 0 := by
  have h1 : ((cs.map tau).map f).sum = (cs.map f).sum := perm_sum (hperm.map f)
  have h2 : ((cs.map tau).map f).sum = - (cs.map f).sum := by
    rw [List.map_map]
    have : (cs.map (f ∘ tau)) = (cs.map f).map (fun x => -x) := by
      rw [List.map_map]; congr 1; funext c; simp [Function.comp, hrev]
    rw [this, sum_neg]
  omega

/-- A breakup graph: a positive orbit weight and one flag per cluster. -/
structure BreakupGraph where
  weight : Nat
  flags : List Bool

/-- Signed partition sum: every configuration of a graph carries the graph weight. -/
def signedSum (gs : List BreakupGraph) : Int :=
  (gs.map fun g => (g.weight : Int) * (orbitSigns g.flags).sum).sum

/-- Reduced sum over the meron-free graphs only. -/
def reducedSum (gs : List BreakupGraph) : Int :=
  (gs.map fun g => if true ∈ g.flags then 0 else (g.weight : Int) * 2 ^ g.flags.length).sum

/-- Step 2. Summing over graphs leaves the meron-free orbits. -/
theorem meron_reduction (gs : List BreakupGraph) : signedSum gs = reducedSum gs := by
  unfold signedSum reducedSum
  congr 1
  apply List.map_congr_left
  intro g _
  rw [orbit_sum]
  by_cases h : true ∈ g.flags <;> simp [h]

theorem reduced_nonneg (gs : List BreakupGraph) : 0 ≤ reducedSum gs := by
  unfold reducedSum
  induction gs with
  | nil => simp
  | cons g rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have : 0 ≤ (if true ∈ g.flags then 0 else (g.weight : Int) * 2 ^ g.flags.length) := by
      split
      · exact Int.le_refl 0
      · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by decide))
    omega

theorem signed_sum_nonneg (gs : List BreakupGraph) : 0 ≤ signedSum gs := by
  rw [meron_reduction]; exact reduced_nonneg gs

/-- Zero signed sum does not need such a map: +2, -1, -1. -/
theorem unequal_cancellation : ([2, -1, -1] : List Int).sum = 0 := by decide

#print axioms involution_sum_zero
#print axioms meron_reduction
#print axioms signed_sum_nonneg

end FermionSignOrbits
