import Aleph.«0.4.2.3.0.SignedCutProducts»
import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Signed cut moment parity

Source: PO-000 §6.6.1, claim V6926-SIGNED-CYCLE-ONSET.

Terms: an ordered list of edge occurrences, endpoint indices, and integer
signs squaring to one. For the product of the local spin moments, the vertex
list enumerates the independent differences. The local numerator uses
multiplicities 1, 2, 1 at -2, 0, 2 and denominator 4.

The cycle comparison takes a supplied partition of the odd edges. The graph
decomposition and the identification of the resulting moments with quantum
purity are further obligations.

AuthorityEffect: None.
-/

namespace Aleph.SignedCutProducts

set_option autoImplicit false

/-- Keep one copy of each edge with odd multiplicity. -/
def oddEdges : List Nat → List Nat
  | [] => []
  | e :: rest =>
    let odd := oddEdges rest
    if e ∈ odd then odd.erase e else e :: odd

theorem oddEdges_nodup (edges : List Nat) : (oddEdges edges).Nodup := by
  induction edges with
  | nil => exact List.nodup_nil
  | cons e rest ih =>
    by_cases h : e ∈ oddEdges rest
    · simpa [oddEdges, h] using ih.erase e
    · simp [oddEdges, h, ih]

private theorem perm_pull_occurrence {e : Nat} {xs : List Nat} (h : e ∈ xs) :
    xs.Perm (e :: xs.erase e) := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    by_cases eq : e = a
    · subst a
      simp
    · rw [List.erase_cons_tail (by simpa using Ne.symm eq)]
      exact (List.Perm.cons a (ih ((List.mem_cons.mp h).resolve_left eq))).trans
        (List.Perm.swap e a _)

theorem mem_oddEdges_iff (e : Nat) (edges : List Nat) :
    e ∈ oddEdges edges ↔ edges.count e % 2 = 1 := by
  induction edges with
  | nil => simp [oddEdges]
  | cons a rest ih =>
    by_cases h : a ∈ oddEdges rest
    · rw [oddEdges, if_pos h]
      have perm := perm_pull_occurrence h
      by_cases eq : e = a
      · subst a
        have nd := perm.nodup_iff.mp (oddEdges_nodup rest)
        have no := (List.nodup_cons.mp nd).1
        have odd := ih.mp h
        simp only [no, List.count_cons_self, false_iff]
        omega
      · have mem := perm.mem_iff (a := e)
        simp only [List.mem_cons, eq, false_or] at mem
        simpa only [List.count_cons_of_ne (Ne.symm eq), ← mem] using ih
    · rw [oddEdges, if_neg h]
      by_cases eq : e = a
      · subst a
        have even : rest.count e % 2 = 0 := by
          have := mt ih.mpr h
          omega
        simp only [List.mem_cons_self, List.count_cons_self, true_iff]
        omega
      · simpa only [List.mem_cons, eq, false_or, List.count_cons_of_ne (Ne.symm eq)] using ih

theorem oddEdges_length_le (edges : List Nat) : (oddEdges edges).length ≤ edges.length := by
  induction edges with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    by_cases h : a ∈ oddEdges rest
    · rw [oddEdges, if_pos h]
      exact Nat.le_trans List.length_erase_le (Nat.le_trans ih (Nat.le_succ _))
    · simpa [oddEdges, h] using Nat.succ_le_succ ih

private theorem signProduct_perm (signs : Nat → Int) {a b : List Nat} (perm : a.Perm b) :
    signProduct signs a = signProduct signs b := by
  apply perm.foldr_eq'
  intro x _ y _ z
  exact Int.mul_left_comm (signs y) (signs x) z

private theorem product_erase (signs : Nat → Int) {e : Nat} {xs : List Nat}
    (h : e ∈ xs) : signProduct signs xs = signs e * signProduct signs (xs.erase e) :=
  signProduct_perm signs (perm_pull_occurrence h)

/-- Each removed pair contributes the unit factor. -/
theorem signProduct_oddEdges (signs : Nat → Int)
    (unit : ∀ e, signs e * signs e = 1) (edges : List Nat) :
    signProduct signs edges = signProduct signs (oddEdges edges) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    change signs e * signProduct signs rest = _
    rw [ih]
    by_cases h : e ∈ oddEdges rest
    · rw [oddEdges, if_pos h, product_erase signs h, ← Int.mul_assoc, unit, Int.one_mul]
    · simp [oddEdges, h, signProduct]

/-- Four times the moment of a single uniform spin difference.
The convention at exponent zero is the zeroth moment 1 before scaling. -/
def spinMomentNumerator (k : Nat) : Int := (-2 : Int) ^ k + 2 * (0 : Int) ^ k + 2 ^ k

theorem spinMomentNumerator_odd {k : Nat} (odd : k % 2 = 1) :
    spinMomentNumerator k = 0 := by
  have hk : k ≠ 0 := by omega
  unfold spinMomentNumerator
  rw [show (-2 : Int) = -(2 : Int) by rfl, Int.neg_pow, odd]
  simpa [Int.zero_pow hk] using Int.add_left_neg ((2 : Int) ^ k)

/-- Each endpoint of each edge occurrence counts once. -/
def vertexMultiplicity (left right : Nat → Nat) (edges : List Nat) (v : Nat) : Nat :=
  (edges.map left).count v + (edges.map right).count v

private theorem projected_count_parity (endpoint : Nat → Nat) (v : Nat) (edges : List Nat) :
    ((oddEdges edges).map endpoint).count v % 2 = (edges.map endpoint).count v % 2 := by
  induction edges with
  | nil => rfl
  | cons a edges ih =>
    by_cases h : a ∈ oddEdges edges
    · have hc := ((perm_pull_occurrence h).map endpoint).count_eq v
      rw [oddEdges, if_pos h]
      by_cases eq : endpoint a = v
      · simp only [List.map_cons, eq, List.count_cons_self] at hc ⊢
        omega
      · simp only [List.map_cons, List.count_cons_of_ne eq] at hc ⊢
        omega
    · rw [oddEdges, if_neg h]
      by_cases eq : endpoint a = v
      · simp only [List.map_cons, eq, List.count_cons_self]
        omega
      · simpa only [List.map_cons, List.count_cons_of_ne eq] using ih

/-- Removing paired occurrences preserves the parity at both endpoints. -/
theorem vertexMultiplicity_oddEdges (left right : Nat → Nat) (edges : List Nat) (v : Nat) :
    vertexMultiplicity left right (oddEdges edges) v % 2 =
      vertexMultiplicity left right edges v % 2 := by
  unfold vertexMultiplicity
  have hl := projected_count_parity left v edges
  have hr := projected_count_parity right v edges
  omega

/-- Numerator of the product of normalized local moments on the specified vertices. -/
def momentNumerator (left right : Nat → Nat) (edges vertices : List Nat) : Int :=
  signProduct (fun v => spinMomentNumerator (vertexMultiplicity left right edges v)) vertices

theorem momentNumerator_eq_zero_of_odd (left right : Nat → Nat) (edges : List Nat)
    {vertices : List Nat} {v : Nat} (hv : v ∈ vertices)
    (odd : vertexMultiplicity left right edges v % 2 = 1) :
    momentNumerator left right edges vertices = 0 := by
  unfold momentNumerator
  rw [product_erase _ hv, spinMomentNumerator_odd odd, Int.zero_mul]

private theorem length_le_join {cycles : List (List Nat)} {c : List Nat}
    (h : c ∈ cycles) : c.length ≤ (joinEdges cycles).length := by
  induction cycles with
  | nil => cases h
  | cons cycle tail ih =>
    rw [joinEdges, List.length_append]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih hm) (Nat.le_add_left ..)

/-- Every cycle in a supplied decomposition of the odd edges is bounded by the
moment order. Matching the cycle signs up to that order matches this term's
sign, even when the original term has repeated edges. -/
theorem signProduct_eq_of_cycle_agreement (s t : Nat → Int)
    (hs : ∀ e, s e * s e = 1) (ht : ∀ e, t e * t e = 1)
    (edges : List Nat) (cycles : List (List Nat)) (isCycle : List Nat → Prop)
    (partition : (oddEdges edges).Perm (joinEdges cycles))
    (valid : ∀ c ∈ cycles, isCycle c)
    (agree : ∀ c, isCycle c → c.length ≤ edges.length → signProduct s c = signProduct t c) :
    signProduct s edges = signProduct t edges := by
  rw [signProduct_oddEdges s hs, signProduct_oddEdges t ht,
    signProduct_perm s partition, signProduct_perm t partition]
  apply agreementBelowShortestChangedCycle s t isCycle cycles edges.length ?_ agree
  intro c hc
  exact ⟨valid c hc, Nat.le_trans (length_le_join hc) (partition.length_eq ▸ oddEdges_length_le edges)⟩

/-- The ordered tuples supplied by a moment expansion can be summed with a
common denominator of `4 ^ vertices.length`. Each tuple contributes its
fixed magnitude product, signing, and local moment numerator. -/
def expandedMomentNumerator (left right : Nat → Nat) (vertices : List Nat)
    (magnitudes signs : Nat → Int) (tuples : List (List Nat)) : Int :=
  (tuples.map fun edges =>
    signProduct magnitudes edges * signProduct signs edges *
      momentNumerator left right edges vertices).sum

/-- Below the first changed cycle, odd-vertex terms vanish and every
remaining term agrees whenever its odd-edge cycle partition is supplied. -/
theorem expandedMomentNumerator_eq_of_cycle_agreement
    (left right : Nat → Nat) (vertices : List Nat)
    (magnitudes s t : Nat → Int) (hs : ∀ e, s e * s e = 1) (ht : ∀ e, t e * t e = 1)
    (tuples : List (List Nat)) (order : Nat) (isCycle : List Nat → Prop)
    (bounded : ∀ edges ∈ tuples, edges.length ≤ order)
    (terms : ∀ edges ∈ tuples,
      (∃ v ∈ vertices, vertexMultiplicity left right edges v % 2 = 1) ∨
      (∃ cycles, (oddEdges edges).Perm (joinEdges cycles) ∧ ∀ c ∈ cycles, isCycle c))
    (agree : ∀ c, isCycle c → c.length ≤ order → signProduct s c = signProduct t c) :
    expandedMomentNumerator left right vertices magnitudes s tuples =
      expandedMomentNumerator left right vertices magnitudes t tuples := by
  unfold expandedMomentNumerator
  apply congrArg List.sum
  apply List.map_congr_left
  intro edges member
  rcases terms edges member with ⟨v, hv, odd⟩ | ⟨cycles, partition, valid⟩
  · simp [momentNumerator_eq_zero_of_odd left right edges hv odd]
  · rw [signProduct_eq_of_cycle_agreement s t hs ht edges cycles isCycle partition valid
      (fun c hc short => agree c hc (Nat.le_trans short (bounded edges member)))]

namespace Square

private def tuples : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => [0, 1, 2, 3].flatMap fun e => (tuples n).map (e :: ·)

/-- Complete the ordered edge-tuple sum on the square. The two sides are
vertices 0, 1 and vertices 2, 3, with one edge for each cross pair.
The common denominator is 256. The Boolean flips just the first sign. -/
def numerator (order : Nat) (flip : Bool) : Int :=
  expandedMomentNumerator (fun e => e / 2) (fun e => 2 + e % 2)
    [0, 1, 2, 3] (fun _ => 1) (fun e => if flip && e == 0 then -1 else 1) (tuples order)

theorem quadratic_eq : numerator 2 false = numerator 2 true := by decide

set_option maxRecDepth 4096 in
theorem quartic_difference : numerator 4 false - numerator 4 true = 256 * 768 := by decide

/-- The quadratic report identifies these signings, but the quartic demand
separates them. -/
theorem quadratic_report_blocks_quartic :
    Aleph.Obstruction.O (numerator 2) (numerator 4) false true := by
  refine ⟨quadratic_eq, ?_⟩
  intro eq
  have gap := quartic_difference
  rw [eq, Int.sub_self] at gap
  exact (by decide : (0 : Int) ≠ 256 * 768) gap

#print axioms quadratic_report_blocks_quartic

end Square

#print axioms mem_oddEdges_iff
#print axioms signProduct_oddEdges
#print axioms vertexMultiplicity_oddEdges
#print axioms momentNumerator_eq_zero_of_odd
#print axioms signProduct_eq_of_cycle_agreement
#print axioms expandedMomentNumerator_eq_of_cycle_agreement

end Aleph.SignedCutProducts
