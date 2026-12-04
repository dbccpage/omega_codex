/-!
# Booked-phase Round 0: the certificate-given branch kernel

Core Lean only (no Mathlib). Intended axioms: at most `propext` and `Quot.sound`.

Scope of this file (what is closed here):
* the exact signed phase sum `amp` of a Boolean phase presentation (affine support rows over F2,
  Z4 multilinear phase), valued in Z[i] carried as `Int × Int`;
* `branch_decomposition`: booking the first `k` coordinates splits `amp` into `2^k` restricted
  sums, with infeasible branches retained as exact zeros;
* `bookedAQ_sound`: a syntactic, single-pass certificate check implies every branch is AQ;
* `kernel`: for ANY evaluator `E` that is exact on AQ presentations, the booked branch sum with a
  valid certificate equals `amp`, using exactly `2^k` calls of `E`, each on a presentation no
  larger than the input;
* CCZ, controlled-S, zero-support, cancellation fixtures, and necessity counterexamples.

(Rebuilt 2026-11-16 after the research folder was deleted; content as of Round 22.)
-/

namespace BookedPhase.Kernel

/-! ## Gaussian integers as pairs -/

abbrev GI := Int × Int

def gadd (a b : GI) : GI := (a.1 + b.1, a.2 + b.2)
def gzero : GI := (0, 0)

theorem gadd_zero (a : GI) : gadd a gzero = a := by
  cases a; simp [gadd, gzero]

theorem gadd_assoc (a b c : GI) : gadd (gadd a b) c = gadd a (gadd b c) := by
  simp [gadd, Int.add_assoc]

/-- `i ^ k` in Z[i]. -/
def ipow (k : Nat) : GI :=
  match k % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

def gsum {α : Type} : List α → (α → GI) → GI
  | [], _ => gzero
  | a :: as, f => gadd (f a) (gsum as f)

theorem gsum_append {α : Type} (l1 l2 : List α) (f : α → GI) :
    gsum (l1 ++ l2) f = gadd (gsum l1 f) (gsum l2 f) := by
  induction l1 with
  | nil => cases h : gsum l2 f; simp [gsum, gadd, gzero, h]
  | cons a as ih => simp [gsum, ih, gadd_assoc]

theorem gsum_map {α β : Type} (l : List α) (g : α → β) (f : β → GI) :
    gsum (l.map g) f = gsum l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [gsum, ih]

theorem gsum_congr {α : Type} (l : List α) (f g : α → GI) (h : ∀ a, a ∈ l → f a = g a) :
    gsum l f = gsum l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [gsum]
    rw [h a (List.mem_cons_self), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-! ## Boolean vectors -/

def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).map (false :: ·) ++ (allVecs n).map (true :: ·)

theorem length_allVecs (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allVecs, ih, Nat.pow_succ]; omega

theorem length_of_mem_allVecs : ∀ (n : Nat) (v : List Bool), v ∈ allVecs n → v.length = n
  | 0, v, h => by simp [allVecs] at h; simp [h]
  | n + 1, v, h => by
    simp only [allVecs, List.mem_append, List.mem_map] at h
    rcases h with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> simp [length_of_mem_allVecs n w hw]

/-- Booking a prefix of length `k`: the full sum is the sum over the `2^k` branches. -/
theorem gsum_allVecs_add (k m : Nat) (f : List Bool → GI) :
    gsum (allVecs (k + m)) f =
      gsum (allVecs k) (fun s => gsum (allVecs m) (fun y => f (s ++ y))) := by
  induction k generalizing f with
  | zero =>
    simp only [Nat.zero_add, allVecs, gsum, gadd_zero, List.nil_append]
  | succ k ih =>
    have e : k + 1 + m = (k + m) + 1 := by omega
    rw [e]
    simp only [allVecs, gsum_append, gsum_map]
    rw [ih (fun x => f (false :: x)), ih (fun x => f (true :: x))]
    rfl

/-! ## Presentations -/

def getB (x : List Bool) (i : Nat) : Bool := x.getD i false

/-- A monomial is a list of variable indices; its value is the conjunction. -/
def monoVal (x : List Bool) (m : List Nat) : Bool := m.all (fun i => getB x i)

/-- A Z4 multilinear phase: coefficient (read mod 4) and monomial. -/
abbrev Poly := List (Nat × List Nat)

def peval (p : Poly) (x : List Bool) : Nat :=
  p.foldr (fun t acc => (if monoVal x t.2 then t.1 else 0) + acc) 0

/-- A support row: parity of the listed coordinates must equal the bit. -/
abbrev Row := List Nat × Bool

def parity (x : List Bool) (idx : List Nat) : Bool :=
  idx.foldr (fun i acc => xor (getB x i) acc) false

def supp (rows : List Row) (x : List Bool) : Bool :=
  rows.all (fun r => parity x r.1 == r.2)

structure Pres where
  n : Nat
  rows : List Row
  phase : Poly

def term (P : Pres) (x : List Bool) : GI :=
  if supp P.rows x then ipow (peval P.phase x) else gzero

/-- The exact unnormalised amplitude `Σ_{x : Ax = b} i^{q(x)}` in Z[i]. -/
def amp (P : Pres) : GI := gsum (allVecs P.n) (term P)

/-! ## Restriction of a booked prefix -/

theorem getB_append (s y : List Bool) (i : Nat) :
    getB (s ++ y) i = if i < s.length then getB s i else getB y (i - s.length) := by
  unfold getB
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by assumption)]
  · rw [List.getElem?_append_right (by omega)]

def isFree (k : Nat) (i : Nat) : Bool := !(decide (i < k))

def restrictMono (k : Nat) (s : List Bool) (m : List Nat) : Bool × List Nat :=
  (m.all (fun i => isFree k i || getB s i), (m.filter (isFree k)).map (· - k))

def restrictPoly (k : Nat) (s : List Bool) (p : Poly) : Poly :=
  p.map (fun t => (if (restrictMono k s t.2).1 then t.1 else 0, (restrictMono k s t.2).2))

def restrictRow (k : Nat) (s : List Bool) (r : Row) : Row :=
  ((r.1.filter (isFree k)).map (· - k), xor r.2 (parity s (r.1.filter (fun i => !isFree k i))))

def restrict (k m : Nat) (s : List Bool) (P : Pres) : Pres :=
  ⟨m, P.rows.map (restrictRow k s), restrictPoly k s P.phase⟩

theorem monoVal_restrict (s y : List Bool) (m : List Nat) :
    monoVal (s ++ y) m =
      ((restrictMono s.length s m).1 && monoVal y (restrictMono s.length s m).2) := by
  induction m with
  | nil => rfl
  | cons i rest ih =>
    simp only [restrictMono, monoVal] at ih ⊢
    rw [List.all_cons, List.all_cons, ih, getB_append]
    by_cases h : i < s.length
    · simp [isFree, h]
      cases getB s i <;> simp
    · simp [isFree, h, List.filter_cons]
      cases getB y (i - s.length) <;>
        cases (rest.all fun i => !decide (i < s.length) || getB s i) <;> simp

theorem peval_restrict (s y : List Bool) (p : Poly) :
    peval p (s ++ y) = peval (restrictPoly s.length s p) y := by
  induction p with
  | nil => rfl
  | cons t rest ih =>
    simp only [peval, restrictPoly, List.foldr_cons, List.map_cons] at ih ⊢
    rw [ih, monoVal_restrict]
    cases (restrictMono s.length s t.2).1 <;>
      cases monoVal y (restrictMono s.length s t.2).2 <;> simp

theorem parity_restrict (s y : List Bool) (idx : List Nat) :
    parity (s ++ y) idx =
      xor (parity s (idx.filter (fun i => !isFree s.length i)))
          (parity y ((idx.filter (isFree s.length)).map (· - s.length))) := by
  induction idx with
  | nil => rfl
  | cons i rest ih =>
    simp only [parity, List.foldr_cons] at ih ⊢
    rw [ih, getB_append]
    by_cases h : i < s.length
    · simp [isFree, h, List.filter_cons, parity, Bool.xor_assoc]
    · simp [isFree, h, List.filter_cons, parity]
      cases getB y (i - s.length) <;>
        cases (List.foldr (fun i acc => getB s i ^^ acc) false
          (List.filter (fun i => decide (i < s.length)) rest)) <;> simp

theorem supp_restrict (s y : List Bool) (rows : List Row) :
    supp rows (s ++ y) = supp (rows.map (restrictRow s.length s)) y := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    simp only [supp, List.all_cons, List.map_cons] at ih ⊢
    rw [ih, parity_restrict]
    simp only [restrictRow]
    cases parity s (r.1.filter (fun i => !isFree s.length i)) <;>
      cases parity y ((r.1.filter (isFree s.length)).map (· - s.length)) <;>
      cases r.2 <;> simp

theorem term_restrict (s y : List Bool) (m : Nat) (P : Pres) :
    term P (s ++ y) = term (restrict s.length m s P) y := by
  unfold term restrict
  rw [supp_restrict, peval_restrict]

/-- Exact branch decomposition. Infeasible branches contribute their exact value `0`. -/
theorem branch_decomposition (k m : Nat) (P : Pres) (h : P.n = k + m) :
    amp P = gsum (allVecs k) (fun s => amp (restrict k m s P)) := by
  unfold amp
  rw [h, gsum_allVecs_add]
  apply gsum_congr
  intro s hs
  have hl := length_of_mem_allVecs k s hs
  apply gsum_congr
  intro y _
  rw [← hl, term_restrict]

/-! ## The AQ class and the booked certificate -/

/-- Conservative syntactic AQ test on one term. -/
def monoAQ (t : Nat × List Nat) : Bool :=
  match t.2 with
  | [] => true
  | [_] => true
  | [i, j] => i == j || t.1 % 2 == 0
  | _ => t.1 % 4 == 0

def isAQ (P : Pres) : Bool := P.phase.all monoAQ

theorem monoAQ_zero (l : List Nat) : monoAQ (0, l) = true := by
  match l with
  | [] => rfl
  | [_] => rfl
  | [i, j] => show (i == j || 0 % 2 == 0) = true; cases (i == j) <;> rfl
  | _ :: _ :: _ :: _ => rfl

/-- Single-pass certificate check: every term, after deleting booked indices, is AQ. -/
def bookedAQ (k : Nat) (P : Pres) : Bool :=
  P.phase.all (fun t => monoAQ (t.1, (t.2.filter (isFree k)).map (· - k)))

theorem bookedAQ_sound (k m : Nat) (s : List Bool) (P : Pres) (hc : bookedAQ k P = true) :
    isAQ (restrict k m s P) = true := by
  simp only [bookedAQ, List.all_eq_true] at hc
  simp only [isAQ, restrict, restrictPoly, List.all_eq_true, List.mem_map]
  rintro _ ⟨t, ht, rfl⟩
  have key : ∀ b : Bool,
      monoAQ (if b = true then t.1 else 0, (restrictMono k s t.2).2) = true := by
    intro b
    cases b
    · exact monoAQ_zero _
    · exact hc t ht
  exact key _

/-- The booked branch algorithm, relative to an AQ evaluator `E`. -/
def bookedEval (E : Pres → GI) (k m : Nat) (P : Pres) : GI :=
  gsum (allVecs k) (fun s => E (restrict k m s P))

/-- The evaluator calls the branch algorithm makes. -/
def calls (k m : Nat) (P : Pres) : List Pres := (allVecs k).map (fun s => restrict k m s P)

/-- KERNEL. For any evaluator exact on AQ presentations, a valid booked certificate gives the
exact amplitude. -/
theorem kernel (E : Pres → GI) (hE : ∀ Q, isAQ Q = true → E Q = amp Q)
    (k m : Nat) (P : Pres) (hn : P.n = k + m) (hc : bookedAQ k P = true) :
    bookedEval E k m P = amp P := by
  rw [branch_decomposition k m P hn]
  apply gsum_congr
  intro s _
  exact hE _ (bookedAQ_sound k m s P hc)

/-! ## Well-formedness (referee repair): every index is below `n` -/

def idxOK (n : Nat) (l : List Nat) : Bool := l.all (fun i => decide (i < n))

def wf (P : Pres) : Bool :=
  P.rows.all (fun r => idxOK P.n r.1) && P.phase.all (fun t => idxOK P.n t.2)

theorem idxOK_restrict (k m : Nat) (l : List Nat) (h : idxOK (k + m) l = true) :
    idxOK m ((l.filter (isFree k)).map (· - k)) = true := by
  simp only [idxOK, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro x hx
  simp only [List.mem_map, List.mem_filter, isFree, Bool.not_eq_true',
    decide_eq_false_iff_not] at hx
  obtain ⟨i, ⟨hi, hk⟩, rfl⟩ := hx
  have := h i hi
  omega

theorem wf_restrict (k m : Nat) (s : List Bool) (P : Pres) (hn : P.n = k + m)
    (hw : wf P = true) : wf (restrict k m s P) = true := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true] at hw ⊢
  obtain ⟨hr, hp⟩ := hw
  rw [hn] at hr hp
  refine ⟨?_, ?_⟩
  · intro r hr'
    simp only [restrict, List.mem_map] at hr'
    obtain ⟨r0, h0, rfl⟩ := hr'
    exact idxOK_restrict k m _ (hr r0 h0)
  · intro t ht
    simp only [restrict, restrictPoly, List.mem_map] at ht
    obtain ⟨t0, h0, rfl⟩ := ht
    exact idxOK_restrict k m _ (hp t0 h0)

/-- KERNEL, well-formed version: `E` need only be exact on well-formed AQ presentations. -/
theorem kernel_wf (E : Pres → GI) (hE : ∀ Q, wf Q = true → isAQ Q = true → E Q = amp Q)
    (k m : Nat) (P : Pres) (hn : P.n = k + m) (hw : wf P = true) (hc : bookedAQ k P = true) :
    bookedEval E k m P = amp P := by
  rw [branch_decomposition k m P hn]
  apply gsum_congr
  intro s _
  exact hE _ (wf_restrict k m s P hn hw) (bookedAQ_sound k m s P hc)

/-- Cost accounting relative to `E`: exactly `2^k` calls. -/
theorem calls_length (k m : Nat) (P : Pres) : (calls k m P).length = 2 ^ k := by
  simp [calls, length_allVecs]

/-- Each call is on a presentation with the same number of rows and terms, and no term gets
longer. -/
theorem calls_size (k m : Nat) (P Q : Pres) (hQ : Q ∈ calls k m P) :
    Q.n = m ∧ Q.rows.length = P.rows.length ∧ Q.phase.length = P.phase.length ∧
    (∀ t, t ∈ Q.phase → ∃ u, u ∈ P.phase ∧ t.2.length ≤ u.2.length) := by
  simp only [calls, List.mem_map] at hQ
  obtain ⟨s, _, rfl⟩ := hQ
  refine ⟨rfl, by simp [restrict], by simp [restrict, restrictPoly], ?_⟩
  intro t ht
  simp only [restrict, restrictPoly, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  refine ⟨u, hu, ?_⟩
  simp only [restrictMono, List.length_map]
  exact List.length_filter_le _ _

/-! ## Fixtures (decided by evaluation) -/

def ccz : Pres := ⟨3, [], [(2, [0, 1, 2])]⟩

theorem ccz_amp : amp ccz = (6, 0) := by decide
theorem ccz_not_AQ : isAQ ccz = false := by decide
theorem ccz_booked_one : bookedAQ 1 ccz = true := by decide
theorem ccz_branch_values :
    amp (restrict 1 2 [false] ccz) = (4, 0) ∧ amp (restrict 1 2 [true] ccz) = (2, 0) := by decide
theorem ccz_branch_is_cz : (restrict 1 2 [true] ccz).phase = [(2, [0, 1])] := by decide

def cs : Pres := ⟨2, [], [(1, [0, 1])]⟩

theorem cs_amp : amp cs = (3, 1) := by decide
theorem cs_not_AQ : isAQ cs = false := by decide
theorem cs_booked_one : bookedAQ 1 cs = true := by decide

def zeroSupp : Pres := ⟨2, [([0], false), ([0], true)], [(2, [0, 1])]⟩
theorem zeroSupp_amp : amp zeroSupp = (0, 0) := by decide

def cancel : Pres := ⟨2, [], [(2, [0])]⟩
theorem cancel_amp : amp cancel = (0, 0) := by decide

def cczPinned : Pres := ⟨3, [([0], true)], [(2, [0, 1, 2])]⟩
theorem cczPinned_amp : amp cczPinned = (2, 0) := by decide
theorem cczPinned_zero_branch : amp (restrict 1 2 [false] cczPinned) = (0, 0) := by decide

/-! ## Necessity of the hypotheses -/

def E0 (Q : Pres) : GI := if isAQ Q then amp Q else gzero

theorem E0_exact_on_AQ : ∀ Q, isAQ Q = true → E0 Q = amp Q := by
  intro Q h; simp [E0, h]

theorem needs_certificate : bookedAQ 0 ccz = false ∧ bookedEval E0 0 3 ccz ≠ amp ccz := by
  decide

theorem needs_dimension : bookedAQ 1 ccz = true ∧ bookedEval E0 1 1 ccz ≠ amp ccz := by
  decide

end BookedPhase.Kernel
