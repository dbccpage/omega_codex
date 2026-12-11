/-!
# Replica additivity on characteristic masks

Source: `atlas/papers/003_projection_obstruction/010_projection_obstruction`
(PO-000 claims D2, D3, and D5; `po000_l001_replica_hierarchy.lean` and the
singleton half of `po000_l005_weighted_hierarchy.lean`).

A mask is a finite list of Booleans. `true` means the edge is included.
`ReplicaAdditive` is additivity on disjoint masks of equal length. It forces
the value of a mask to be the sum of its one-hot masks. Calibration replaces
each one-hot value by a supplied local value. The natural-number aggregator
lemma is the singleton linearity step of D3 when a gauge-one vector is supplied.
No real vector space, continuity, or quantum hypothesis is used.

AuthorityEffect: None.

Terms: `ReplicaAdditive` and the local gauge laws are supplied.
-/

namespace Aleph.ReplicaAdditivity

abbrev Mask := List Bool

def union (s t : Mask) : Mask :=
  List.zipWith Bool.or s t

def disjoint (s t : Mask) : Prop :=
  s.length = t.length ∧ ∀ i, i < s.length → s.getD i false = false ∨ t.getD i false = false

def ReplicaAdditive (J : Mask → Nat) : Prop :=
  ∀ s t, disjoint s t → J (union s t) = J s + J t

def zeros (n : Nat) : Mask :=
  List.replicate n false

def headMask (b : Bool) (n : Nat) : Mask :=
  b :: zeros n

def restMask (bs : Mask) : Mask :=
  false :: bs

def singletonSum (J : Mask → Nat) : Mask → Nat
  | [] => 0
  | b :: bs =>
    (if b then J (headMask true bs.length) else 0) +
      singletonSum (fun t => J (false :: t)) bs

theorem zeros_getD (n i : Nat) : (zeros n).getD i false = false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [zeros, List.replicate_succ]
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getD_cons_succ, ← zeros]
      exact ih i

theorem union_cons (a b : Bool) (s t : Mask) :
    union (a :: s) (b :: t) = Bool.or a b :: union s t := by
  rfl

theorem union_zeros (n : Nat) : union (zeros n) (zeros n) = zeros n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show zeros (n + 1) = false :: zeros n by simp [zeros, List.replicate_succ]]
    rw [union_cons, ih]
    rfl

theorem additive_on_zeros (J : Mask → Nat) (hJ : ReplicaAdditive J) (n : Nat) :
    J (zeros n) = 0 := by
  have hdis : disjoint (zeros n) (zeros n) := by
    refine ⟨rfl, ?_⟩
    intro i _
    left
    exact zeros_getD n i
  have h := hJ (zeros n) (zeros n) hdis
  rw [union_zeros] at h
  omega

theorem zip_or_zeros (s : Mask) : union (zeros s.length) s = s := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons]
    rw [show zeros (bs.length + 1) = false :: zeros bs.length by simp [zeros, List.replicate_succ]]
    rw [union_cons, ih]
    rfl

theorem disjoint_head_rest (b : Bool) (bs : Mask) :
    disjoint (headMask b bs.length) (restMask bs) := by
  refine ⟨by simp [headMask, restMask, zeros], ?_⟩
  intro i hi
  cases i with
  | zero =>
    right
    simp [restMask]
  | succ i =>
    left
    rw [headMask, List.getD_cons_succ]
    exact zeros_getD bs.length i

theorem union_head_rest (b : Bool) (bs : Mask) :
    union (headMask b bs.length) (restMask bs) = b :: bs := by
  rw [headMask, restMask, union_cons]
  have hb : Bool.or b false = b := by cases b <;> rfl
  rw [hb, zip_or_zeros]

theorem shifted_additive (J : Mask → Nat) (hJ : ReplicaAdditive J) :
    ReplicaAdditive (fun t => J (false :: t)) := by
  intro s t hdis
  have hdis' : disjoint (false :: s) (false :: t) := by
    refine ⟨by simp [hdis.1], ?_⟩
    intro i hi
    cases i with
    | zero =>
      left
      rfl
    | succ i =>
      have hi' : i < s.length := by
        simp at hi
        omega
      simpa using hdis.2 i hi'
  have hunion : union (false :: s) (false :: t) = false :: union s t := by
    simp [union_cons]
  have h := hJ (false :: s) (false :: t) hdis'
  simpa [hunion] using h

/-- PO-000 D2. Disjoint-replica additivity decomposes a mask into one-hot values. -/
theorem replica_sum (J : Mask → Nat) (hJ : ReplicaAdditive J) (s : Mask) :
    J s = singletonSum J s := by
  match s with
  | [] =>
    simpa [singletonSum, zeros] using additive_on_zeros J hJ 0
  | b :: bs =>
    have hsplit : J (b :: bs) = J (headMask b bs.length) + J (restMask bs) := by
      have h := hJ _ _ (disjoint_head_rest b bs)
      rwa [union_head_rest] at h
    have hhead : J (headMask b bs.length) =
        if b then J (headMask true bs.length) else 0 := by
      cases b with
      | true => rfl
      | false =>
        have hz : headMask false bs.length = zeros (bs.length + 1) := by
          simp [headMask, zeros, List.replicate_succ]
        rw [hz]
        exact additive_on_zeros J hJ (bs.length + 1)
    have htail : J (restMask bs) = singletonSum (fun t => J (false :: t)) bs := by
      rw [restMask]
      exact replica_sum (fun t => J (false :: t)) (shifted_additive J hJ) bs
    simp [singletonSum, hsplit, hhead, htail]

/-- PO-000 D5 on two edges: calibration of the two one-hot masks gives their sum. -/
theorem two_edge_calibration (J : Mask → Nat) (hJ : ReplicaAdditive J) (j0 j1 : Nat)
    (h0 : J [true, false] = j0) (h1 : J [false, true] = j1) :
    J [true, true] = j0 + j1 := by
  have h := replica_sum J hJ [true, true]
  simp [singletonSum, headMask, zeros, List.replicate_succ, h0, h1] at h
  exact h

/-- PO-000 D3 on `Nat`. A supplied gauge-one vector makes the aggregator linear on `Nat`. -/
theorem nat_aggregator_linear (j J : Nat → Nat) (A : Nat → Nat)
    (hj : ∀ c v, j (c * v) = c * j v)
    (hJ : ∀ c v, J (c * v) = c * J v)
    (hfactor : ∀ v, J v = A (j v))
    (v0 : Nat) (hv0 : j v0 = 1) (u : Nat) :
    A u = A 1 * u := by
  have hjuv : j (u * v0) = u := by
    rw [hj, hv0, Nat.mul_one]
  have hJuv : J (u * v0) = u * J v0 := hJ u v0
  have hA : A u = J (u * v0) := by
    have hfac : J (u * v0) = A u := by
      rw [hfactor, hjuv]
    exact hfac.symm
  have h1 : J v0 = A 1 := by
    rw [hfactor, hv0]
  rw [hA, hJuv, h1]
  exact Nat.mul_comm u (A 1)

/-- Faithfulness and a gauge-one vector force the singleton weight to be positive. -/
theorem nat_weight_pos (j J : Nat → Nat) (A : Nat → Nat)
    (hj : ∀ c v, j (c * v) = c * j v)
    (hfactor : ∀ v, J v = A (j v))
    (faithful : ∀ v, J v = 0 → v = 0)
    (v0 : Nat) (hv0 : j v0 = 1) :
    0 < A 1 := by
  have hzero : j 0 = 0 := by
    simpa using hj 0 0
  have hv0ne : v0 ≠ 0 := by
    intro hv
    have : j 0 = 1 := by simpa [hv] using hv0
    omega
  have hJ : J v0 = A 1 := by rw [hfactor, hv0]
  have hne : J v0 ≠ 0 := fun h0 => hv0ne (faithful v0 h0)
  omega

#print axioms replica_sum
#print axioms two_edge_calibration
#print axioms nat_aggregator_linear
#print axioms nat_weight_pos

end Aleph.ReplicaAdditivity
