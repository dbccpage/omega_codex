import FromU0ToComputation.AlgebrizationQueryEvasion

namespace ComputationReview.AlgebraicQueries

open FromU0ToComputation.AlgebrizationQueryEvasion

inductive Reader (Point Answer : Type) where
  | stop (value : Bool)
  | ask (point : Point) (next : Answer → Reader Point Answer)

def run (oracle : P → A) : Reader P A → List P × Bool
  | .stop value => ([], value)
  | .ask point next =>
    let rest := run oracle (next (oracle point))
    (point :: rest.1, rest.2)

theorem same_transcript (reader : Reader P A) (first second : P → A)
    (agree : ∀ p ∈ (run first reader).1, second p = first p) :
    run second reader = run first reader := by
  induction reader with
  | stop => rfl
  | ask p next ih =>
    have atHead := agree p (List.mem_cons_self ..)
    have atTail : ∀ q ∈ (run first (next (first p))).1, second q = first q :=
      fun q hq => agree q (List.mem_cons_of_mem p hq)
    simp only [run, atHead, ih (first p) atTail]

section AnyField
variable {F : Type} [DecField F] {n : Nat}

def correctOR (reader : Reader (Fin n → F) F) : Prop :=
  ∀ p : PolyExpr n F, (∀ i, degOf i p ≤ 2) →
    (∀ z, evalPoly (cubePt z) p = DecField.zero ∨ evalPoly (cubePt z) p = DecField.one) →
    ((run (fun x => evalPoly x p) reader).2 = true ↔ ∃ z, evalPoly (cubePt z) p = DecField.one)

theorem zero_rejected {reader : Reader (Fin n → F) F} (ok : correctOR reader) :
    (run (fun _ => DecField.zero) reader).2 ≠ true := by
  intro h
  have iff := ok (.const DecField.zero) (fun _ => Nat.zero_le _) (fun _ => Or.inl rfl)
  obtain ⟨_, impossible⟩ := iff.mp h
  exact DecField.zero_ne_one impossible

theorem covered_indicator {reader : Reader (Fin n → F) F} (ok : correctOR reader)
    (w : Fin n → Bool) (p : PolyExpr n F) (deg : ∀ i, degOf i p ≤ 2)
    (indicator : ∀ z, evalPoly (cubePt z) p = if z = w then DecField.one else DecField.zero) :
    ¬ (∀ x ∈ (run (fun _ => DecField.zero) reader).1, evalPoly x p = DecField.zero) := by
  intro vanish
  have ir := same_transcript reader (fun _ => DecField.zero) (fun x => evalPoly x p) vanish
  have range : ∀ z, evalPoly (cubePt z) p = DecField.zero ∨ evalPoly (cubePt z) p = DecField.one := by
    intro z
    rw [indicator z]
    split <;> simp
  have hits : ∃ z, evalPoly (cubePt z) p = DecField.one := ⟨w, by simp [indicator]⟩
  have yes := (ok p deg range).mpr hits
  rw [ir] at yes
  exact zero_rejected ok yes

theorem zero_path_lower_bound {reader : Reader (Fin n → F) F} (ok : correctOR reader) :
    2 ^ n ≤ (run (fun _ => DecField.zero) reader).1.length := by
  let ys := (run (fun _ => DecField.zero) reader).1
  obtain ⟨good, _, size, evade⟩ := aaronson_wigderson_query_evasion n ys
  cases hg : good with
  | nil => simpa [hg, ys] using size
  | cons w tail =>
    have hw : w ∈ good := hg ▸ List.mem_cons_self ..
    obtain ⟨p, deg, _, vanish, indicator⟩ := evade w hw
    exact False.elim ((covered_indicator ok w p deg indicator) vanish)

def scan : List (Fin n → F) → Reader (Fin n → F) F
  | [] => .stop false
  | x :: xs => .ask x (fun a => if a = DecField.one then .stop true else scan xs)

theorem scan_value (oracle : (Fin n → F) → F) (xs : List (Fin n → F)) :
    (run oracle (scan xs)).2 = true ↔ ∃ x ∈ xs, oracle x = DecField.one := by
  induction xs with
  | nil => simp [run, scan]
  | cons x xs ih =>
    by_cases h : oracle x = DecField.one
    · simp [scan, run, h]
    · simp [scan, run, h, ih]

theorem scan_cost (xs : List (Fin n → F)) (oracle : (Fin n → F) → F) :
    (run oracle (scan xs)).1.length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases h : oracle x = DecField.one
    · simp [scan, run, h]
    · simpa [scan, run, h] using Nat.succ_le_succ ih

theorem scan_zero_path (xs : List (Fin n → F)) :
    run (fun _ => DecField.zero) (scan xs) = (xs, false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scan, run, DecField.zero_ne_one, ih]

def cubeInputs (F : Type) [DecField F] (n : Nat) : List (Fin n → F) :=
  (allFin (2 ^ n)).map (fun i => cubePt (bitsOfFin n i))

theorem full_scan_correct : correctOR (scan (cubeInputs F n)) := by
  intro p _ _
  rw [scan_value]
  constructor
  · rintro ⟨x,hx,hits⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨bitsOfFin n i, hits⟩
  · rintro ⟨z,hits⟩
    refine ⟨cubePt z, List.mem_map.mpr ⟨finOfBits n z, mem_allFin _, ?_⟩, hits⟩
    simp [bitsOfFin_finOfBits]

theorem full_scan_cost (oracle : (Fin n → F) → F) :
    (run oracle (scan (cubeInputs F n))).1.length ≤ 2^n := by
  simpa [cubeInputs, allFin_length] using scan_cost (cubeInputs F n) oracle

theorem full_scan_zero_cost :
    (run (fun _ => DecField.zero) (scan (cubeInputs F n))).1.length = 2^n := by
  simp [scan_zero_path, cubeInputs, allFin_length]

end AnyField

def atCoord (i : Fin n) (bit : Bool) : PolyExpr n (Fin 3) :=
  let target : Fin 3 := if bit then 1 else 0
  let diff : PolyExpr n (Fin 3) := .add (.var i) (.const (f3Neg target))
  .add (.const 1) (.mul (.const 2) (.mul diff diff))

def pointIndicator (w : Fin n → Bool) : PolyExpr n (Fin 3) :=
  prodPoly (allFin n) (fun i => atCoord i (w i))

theorem coord_value {x : Fin n → Fin 3} (i : Fin n) (b : Bool) :
    evalPoly x (atCoord i b) = if x i = (if b then 1 else 0 : Fin 3) then 1 else 0 := by
  have check : ∀ u : Fin 3, ∀ bit : Bool,
      f3Add 1 (f3Mul 2 (f3Mul (f3Add u (f3Neg (if bit then 1 else 0)))
                               (f3Add u (f3Neg (if bit then 1 else 0)))) ) =
        (if u = (if bit then 1 else 0 : Fin 3) then 1 else 0) := by decide
  exact check (x i) b

theorem point_degree (w : Fin n → Bool) (j : Fin n) : degOf j (pointIndicator w) ≤ 2 := by
  let bounds := fun i : Fin n => if j = i then 1 else 0
  have h := degOf_prodPoly_le_sum j (allFin n) (fun i => atCoord i (w i))
    (fun i => 2 * bounds i) (by intro i _; by_cases hj : j = i <;> simp [atCoord, degOf, bounds, hj])
  have twice : ∀ l : List (Fin n),
      (l.map fun i => 2 * bounds i).foldr (· + ·) 0 = 2 * (l.map bounds).foldr (· + ·) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih => simp [ih, Nat.mul_add]
  rw [twice] at h
  have once := foldr_indicator_le_one j (allFin n) (allFin_nodup n)
  change (List.map bounds (allFin n)).foldr (· + ·) 0 ≤ 1 at once
  unfold pointIndicator
  omega

theorem point_self (w : Fin n → Bool) : evalPoly (cubePt w) (pointIndicator w) = (1 : Fin 3) := by
  rw [pointIndicator, evalPoly_prodPoly]
  apply prodList_one
  intro i _
  have he : cubePt (F := Fin 3) w i = (if w i then 1 else 0 : Fin 3) := rfl
  rw [coord_value, if_pos he]
  rfl

theorem point_other (w : Fin n → Bool) (x : Fin n → Fin 3) (hx : x ≠ cubePt w) :
    evalPoly x (pointIndicator w) = (0 : Fin 3) := by
  have hn : ¬ (∀ i, x i = cubePt w i) := fun h => hx (funext h)
  have choose : ∀ (l : List (Fin n)), (∀ i ∈ l, x i = cubePt w i) ∨ ∃ i ∈ l, x i ≠ cubePt w i := by
    intro l; induction l with
    | nil => simp
    | cons i l ih =>
      by_cases h : x i = cubePt w i
      · rcases ih with all | ⟨j,hj,diff⟩
        · exact Or.inl (fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ h) (all j))
        · exact Or.inr ⟨j,List.mem_cons_of_mem i hj,diff⟩
      · exact Or.inr ⟨i,List.mem_cons_self ..,h⟩
  rcases choose (allFin n) with all | ⟨i, hi, diff⟩
  · exact False.elim (hn fun i => all i (mem_allFin i))
  · rw [pointIndicator, evalPoly_prodPoly]
    apply prodList_eq_zero (allFin n) i _ hi
    exact (coord_value i (w i)).trans (if_neg diff)

theorem f3_cube_injective {w z : Fin n → Bool} (h : cubePt (F := Fin 3) z = cubePt w) : z = w := by
  funext i
  have hi := congrFun h i
  cases hz : z i <;> cases hw : w i <;> try rfl
  · simp [cubePt, hz, hw] at hi
    exact (DecField.zero_ne_one (F := Fin 3) hi).elim
  · simp [cubePt, hz, hw] at hi
    exact (DecField.zero_ne_one (F := Fin 3) hi.symm).elim

private def decPoints (a b : Fin n → Fin 3) : Decidable (a = b) :=
  if h : ∀ i, a i = b i then isTrue (funext h) else isFalse (fun eq => h (congrFun eq))

theorem f3_query_required {reader : Reader (Fin n → Fin 3) (Fin 3)} (ok : correctOR reader)
    (w : Fin n → Bool) : cubePt w ∈ (run (fun _ => DecField.zero) reader).1 := by
  letI : DecidableEq (Fin n → Fin 3) := decPoints
  apply Decidable.byContradiction
  intro misses
  apply covered_indicator ok w (pointIndicator w) (point_degree w)
  · intro z
    by_cases h : z = w
    · subst z; rw [if_pos rfl]; exact point_self w
    · rw [if_neg h]
      exact point_other w (cubePt z) (fun he => h (f3_cube_injective he))
  · intro x hx
    exact point_other w x (fun he => misses (he ▸ hx))

section Five

local instance fieldFive : DecField (Fin 5) where
  zero := 0
  one := 1
  add := (· + ·)
  neg a := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul := (· * ·)
  inv a := a * a * a
  decEq := inferInstance
  zero_ne_one := by decide
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

private abbrev Term := (Fin 1 → Nat) × Fin 5

private def sample (u : Fin 5) (p : PolyExpr 1 (Fin 5)) := evalPoly (fun _ => u) p

private def observation (a b : Fin 5) := a + 3 * b

private def evalTerm (u : Fin 5) (t : Term) := t.2 * fPow u (t.1 0)

private theorem mono_read (t : Term) (h : t.1 0 ≤ 2) :
    observation (evalTerm 1 t) (evalTerm 0 t) = observation (evalTerm 2 t) (evalTerm 3 t) := by
  have calcTerm : ∀ d : Fin 3, ∀ c : Fin 5,
      observation (c * fPow (1 : Fin 5) d.val) (c * fPow (0 : Fin 5) d.val) =
      observation (c * fPow (2 : Fin 5) d.val) (c * fPow (3 : Fin 5) d.val) := by decide
  exact calcTerm ⟨t.1 0, by omega⟩ t.2

private theorem term_expansion (u : Fin 5) (t : Term) :
    DecField.mul t.2 (evalMonom (fun _ => u) t.1) = evalTerm u t := by
  change t.2 * (fPow u (t.1 0) * 1) = t.2 * fPow u (t.1 0)
  rw [Fin.mul_one]

private theorem sum_read (ts : List Term) (h : ∀ t ∈ ts, t.1 0 ≤ 2) :
    observation (evalExpanded (fun _ => 1) ts) (evalExpanded (fun _ => 0) ts) =
    observation (evalExpanded (fun _ => 2) ts) (evalExpanded (fun _ => 3) ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have term := mono_read t (h t (List.mem_cons_self ..))
    have tail := ih (fun v hv => h v (List.mem_cons_of_mem t hv))
    have distribute (a b c d : Fin 5) : observation (a+c) (b+d) =
        observation a b + observation c d := by revert a b c d; decide
    simp only [evalExpanded, sumList, term_expansion] at tail ⊢
    change observation (evalTerm 1 t + _) (evalTerm 0 t + _) =
      observation (evalTerm 2 t + _) (evalTerm 3 t + _)
    rw [distribute, distribute, term, tail]

theorem two_off_cube_samples (p : PolyExpr 1 (Fin 5)) (h : degOf 0 p ≤ 2) :
    observation (sample 1 p) (sample 0 p) = observation (sample 2 p) (sample 3 p) := by
  have hsum := sum_read (expandPoly p) (fun t ht => Nat.le_trans (expandPoly_deg_le p t ht 0) h)
  simpa only [evalExpanded_expandPoly, sample] using hsum

def offCubeReader : Reader (Fin 1 → Fin 5) (Fin 5) :=
  .ask (fun _ => 2) fun a => .ask (fun _ => 3) fun b => .stop (decide (observation a b ≠ 0))

theorem off_cube_or : correctOR offCubeReader := by
  intro p deg promised
  have cell (b : Bool) : cubePt (F := Fin 5) (fun _ : Fin 1 => b) = (fun _ => if b then 1 else 0) := rfl
  have atZero := promised (fun _ => false)
  have atOne := promised (fun _ => true)
  rw [cell] at atZero atOne
  change sample 0 p = 0 ∨ sample 0 p = 1 at atZero
  change sample 1 p = 0 ∨ sample 1 p = 1 at atOne
  change (decide (observation (sample 2 p) (sample 3 p) ≠ 0) = true) ↔ _
  rw [← two_off_cube_samples p (deg 0), decide_eq_true_eq]
  have decode : ∀ a b : Fin 5, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      (observation a b ≠ 0 ↔ a = 1 ∨ b = 1) := by decide
  rw [decode _ _ atOne atZero]
  constructor
  · rintro (yes | yes)
    · exact ⟨fun _ => true, yes⟩
    · exact ⟨fun _ => false, yes⟩
  · rintro ⟨z,yes⟩
    have only : z = fun _ => z 0 := by funext i; exact congrArg z (Subsingleton.elim i 0)
    rw [only] at yes
    cases hz : z 0 <;> rw [hz] at yes
    · exact Or.inr yes
    · exact Or.inl yes

end Five

end ComputationReview.AlgebraicQueries
