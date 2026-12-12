/-!
# Contractive observers

Source: PO-000 H3 and H5. Each observer reads a list of edge norms through a
map that does not increase the norm. The sum of the observed values is at most
the raw sum. The three-axis family of `ProjectionVisibility` is the concrete
case in which every observed sum is zero while the raw total is `6 * lam`.

AuthorityEffect: None.

Terms: the raw norms and the contractive readings are supplied.
-/

namespace Aleph.ContractiveObservers

def sumList : List Nat → Nat
  | [] => 0
  | a :: as => a + sumList as

theorem sum_le {a b : List Nat} (h : ∀ i, i < a.length → a.getD i 0 ≤ b.getD i 0)
    (hlen : a.length = b.length) : sumList a ≤ sumList b := by
  induction a generalizing b with
  | nil =>
    simp [sumList]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp at hlen
    | cons y ys =>
      have hxy : x ≤ y := by
        simpa using h 0 (by simp)
      have htail : ∀ i, i < xs.length → xs.getD i 0 ≤ ys.getD i 0 := by
        intro i hi
        simpa [List.getD_cons_succ] using h (i + 1) (by simp [hi])
      have ih' := ih htail (by simp at hlen; omega)
      simp [sumList]
      omega

theorem tally_le_raw (raw observed : List Nat) (hlen : observed.length = raw.length)
    (hcontr : ∀ i, i < observed.length → observed.getD i 0 ≤ raw.getD i 0) :
    sumList observed ≤ sumList raw :=
  sum_le hcontr hlen

/-- Both edges carry the same pair. The two observers see complementary coordinates. -/
def coupledRaw (v : Int × Int) : Nat :=
  2 * (v.1.natAbs + v.2.natAbs)

def coupledReading (edge : Bool) (v : Int × Int) : Int :=
  if edge then v.1 else v.2

theorem coupled_local_kernel_nontrivial (edge : Bool) :
    ∃ v : Int × Int, v ≠ (0, 0) ∧ coupledReading edge v = 0 := by
  cases edge
  · exact ⟨(1, 0), by decide, rfl⟩
  · exact ⟨(0, 1), by decide, rfl⟩

theorem coupled_all_green_forces_zero (v : Int × Int)
    (green : ∀ e, coupledReading e v = 0) : coupledRaw v = 0 := by
  have h₁ : v.1 = 0 := green true
  have h₂ : v.2 = 0 := green false
  simp [coupledRaw, h₁, h₂]

/-- The counting step in a density estimate, for supplied nonnegative raw
edge tallies. Repeated entries contribute independently to the sum. -/
theorem tally_lower_of_active_edges {E : Type} (edges : List E) (active : E → Bool)
    (raw : E → Nat) (floor : Nat)
    (bound : ∀ e ∈ edges, active e = true → floor ≤ raw e) :
    (edges.filter active).length * floor ≤ sumList (edges.map raw) := by
  induction edges with
  | nil => simp [sumList]
  | cons e edges ih =>
    have tail := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    have head := bound e (List.mem_cons_self)
    cases h : active e
    · simp [h, sumList]
      omega
    · have hfloor : floor ≤ raw e := head h
      simp only [List.filter_cons, h, ↓reduceIte, List.length_cons,
        List.map_cons, sumList, Nat.succ_mul]
      omega

#print axioms tally_le_raw

end Aleph.ContractiveObservers
