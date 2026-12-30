import Lean

namespace Reasoning.AgentFour.Remainder

/-- Model A has a point and its distinction relation is empty. -/
theorem singleton_fails_c0 : ¬ (∀ x : Unit, ∃ y : Unit, (fun _ _ : Unit => False) x y) :=
  fun h => (h ()).elim (fun _ hFalse => hFalse)

def total (xs : List Nat) (w : Nat → Nat) := (xs.map w).sum
def sameProfile (xs : List Nat) (u w : Nat → Nat) :=
  ∀ x ∈ xs, u x * total xs w = w x * total xs u

theorem total_matches_source (xs : List Nat) (w : Nat → Nat) :
    total xs w = (xs.map w).foldl (· + ·) 0 := List.sum_eq_foldl ..

theorem zero_scale_unconditional (xs : List Nat) (w : Nat → Nat) :
    sameProfile xs (fun _ => 0) w ∧ total xs (fun _ => 0) = 0 ∧
      ¬ 0 < total xs (fun _ => 0) := by
  have hz : total xs (fun _ => 0) = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simpa [total] using ih
  exact ⟨fun x _ => by simp [hz], hz, by omega⟩

theorem duplicate_presentation (u w : Nat → Nat) (h : u 0 = w 0) :
    sameProfile [0, 0] u w := by
  intro x hx
  have : x = 0 := by simpa using hx
  subst x
  simp [total, h]

theorem zero_middle :
    let a := fun x : Nat => if x = 0 then 1 else 2
    let b := fun x : Nat => if x = 0 then 2 else 1
    sameProfile [0,1] a (fun _ => 0) ∧ sameProfile [0,1] (fun _ => 0) b ∧
      ¬ sameProfile [0,1] a b := by
  dsimp only
  refine ⟨fun _ _ => by simp [total], fun _ _ => by simp [total], ?_⟩
  intro h
  have z := h 0 (by decide)
  simp [total] at z

theorem nat_beq_without_choice (n : Nat) : (n == n) = true := decide_eq_true (rfl : n = n)

theorem left_projection_counterexample :
    ∃ m : Bool → Bool → Bool, (∀ x, m x x = x) ∧ m false true ≠ m true false :=
  ⟨fun x _ => x, fun _ => rfl, by decide⟩

/-- The four rules are ab → d, bc → e, dc → e, ae → e, at any position. -/
inductive Letter | a | b | c | d | e deriving DecidableEq
open Letter

def rules : List (List Letter × List Letter) :=
  [([a,b],[d]), ([b,c],[e]), ([d,c],[e]), ([a,e],[e])]

def steps : List Letter → List (List Letter)
  | [] => []
  | x :: xs =>
    rules.filterMap (fun (lhs,rhs) => if lhs.isPrefixOf (x::xs)
      then some (rhs ++ (x::xs).drop lhs.length) else none) ++ (steps xs).map (x :: ·)

inductive Reach : List Letter → List Letter → Prop
  | refl (x) : Reach x x
  | step {x y z} : y ∈ steps x → Reach y z → Reach x z

theorem normal_count_lost :
    (∀ z, Reach [a,b,c] z → steps z = [] → z = [e]) ∧ Reach [a,b,c] [e] ∧
    steps [e] = [] ∧ ([a,b,c] : List Letter).count a ≠ ([e] : List Letter).count a := by
  have eOnly {z} (h : Reach [e] z) : z = [e] := by
    cases h with
    | refl => rfl
    | step h _ => change _ ∈ ([] : List (List Letter)) at h; cases h
  have nextOnly {x z} (hs : steps x = [[e]]) (h : Reach x z) (hn : steps z = []) : z = [e] := by
    cases h with
    | refl => rw [hs] at hn; contradiction
    | step h tail => rw [hs, List.mem_singleton] at h; subst_vars; exact eOnly tail
  refine ⟨?_, .step (y := [d,c]) (by decide) (.step (y := [e]) (by decide) (.refl _)), rfl, by decide⟩
  intro z h hn
  cases h with
  | refl => contradiction
  | step h tail =>
    change _ ∈ [[d,c],[a,e]] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> subst_vars <;> exact nextOnly rfl tail hn

/-- Six overlap-to-patch arrows in the order of pilot 51. -/
def patchOf : Fin 6 → Fin 3 := fun e => match e.val with | 0 | 5 => 0 | 1 | 2 => 1 | _ => 2
def sectionValue (p c : Fin 3) : Int := if c = p then 1 else 0
def boundary (patch : Fin 3 → Fin 3 → Int) (overlap : Fin 3 → Fin 3 → Int)
    (e : Fin 6) (c : Fin 3) := patch (patchOf e) c - overlap ⟨e.val / 2, by omega⟩ c

def sameClass (u v : Fin 6 → Fin 3 → Int) :=
  ∃ s o, ∀ e c, u e c - v e c = boundary s o e c

theorem pilot_exact_and_hidden :
    let defect := boundary sectionValue (fun _ _ => 0)
    sameClass defect (fun _ _ => 0) ∧
    (∀ e c, c ≠ patchOf e → defect e c = 0) ∧
    (∀ e, defect e (patchOf e) = 1) := by
  exact ⟨⟨sectionValue, fun _ _ => 0, fun _ _ => Int.sub_zero _⟩, fun _ _ h => by simp [boundary,sectionValue,h],
    fun _ => by simp [boundary,sectionValue]⟩

theorem identifying_collision {A B : Type} {R : A → A → Prop} {x y : A}
    (h : R x y) (f : A → B) (eq : f x = f y) :
    ∃ a b, R a b ∧ f a = f x ∧ f b = f x := ⟨x,y,h,rfl,eq.symm⟩

theorem support_size_floor {A : Type} (R : A → A → Prop) (irr : ∀ x, ¬ R x x)
    {x y : A} (h : R x y) (support : List A) (hx : x ∈ support) (hy : y ∈ support) :
    2 ≤ support.length := by
  cases support with
  | nil => cases hx
  | cons z zs =>
    cases zs with
    | nil =>
      simp only [List.mem_singleton] at hx hy
      subst x; subst y; exact False.elim (irr z h)
    | cons => simp

inductive Prefix | app | angle | invalid deriving DecidableEq
def readPrefix : List Char → Prefix × List Char
  | 'o' :: 'p' :: '<' :: tail => (.app, tail)
  | '<' :: tail => (.angle, tail)
  | rest => (.invalid, rest)

theorem maximal_op_prefix (tail : List Char) :
    readPrefix ('o' :: 'p' :: '<' :: tail) = (.app, tail) := rfl

/-- For the seven registered terminal ranks, binary join is maximum. -/
theorem severity_join (a b : Fin 7) : max a.val b.val = max b.val a.val := Nat.max_comm _ _

/-- Equal sort keys preserve input order in the archived stable merge. -/
theorem stable_key_tie :
    let merge := fun (a b : Nat × Nat) => if a.1 ≤ b.1 then [a.2,b.2] else [b.2,a.2]
    merge (0,0) (0,1) = [0,1] ∧ merge (0,1) (0,0) = [1,0] := by decide


/-- A scan accepts a point only below the claimed bound, or at equality at the named peak. -/
def passesAt (num den peak : Nat) (p : Nat × Int) : Bool :=
  let left := (den : Int) * p.2 * p.2
  let right := (num : Int) * p.1
  decide (left < right ∨ (left = right ∧ p.1 = peak))

theorem scanned_bound (samples : List (Nat × Int)) {num den peak : Nat}
    (ok : samples.all (passesAt num den peak) = true) {n : Nat} {m : Int} (atN : (n,m) ∈ samples) :
    (den : Int) * m * m ≤ (num : Int) * n ∧
      ((den : Int) * m * m = (num : Int) * n → n = peak) := by
  have test := List.all_eq_true.mp ok (n,m) atN
  change decide (_ ∨ _) = true at test
  rcases of_decide_eq_true test with lt | ⟨eq,index⟩
  · exact ⟨Int.le_of_lt lt, fun eq => False.elim ((Int.ne_of_lt lt) eq)⟩
  · exact ⟨Int.le_of_eq eq, fun _ => index⟩

theorem mertens_endpoints :
    let m₁ := ([1] : List Int).sum
    let m₅ := ([1,-1,-1,0,-1] : List Int).sum
    5*m₁*m₁ > 4*1 ∧ 5*m₅*m₅ = 4*5 ∧ 1*m₁*m₁ = 1*1 := by decide

open Lean Elab Term

private def excerpt := include_str "../../../../../dag/derivations/integration/agent4_grade_one_remainder/source_excerpts.json"

elab "excerptLines% " key:str : term => do
  let value := (Json.parse excerpt).bind (·.getObjVal? key.getString)
  match key.getString with
  | "heading" =>
    match value.bind (fromJson? (α := List String)) with
    | .ok lines => return toExpr lines
    | .error err => throwError "{err}"
  | "method" =>
    match value.bind Json.getStr? with
    | .ok body => return toExpr ((body.splitOn "\n").map (·.trimAscii.toString))
    | .error err => throwError "{err}"
  | _ => throwError "unknown excerpt"

theorem assignment_heading :
    (excerptLines% "heading" : List String).head? = some "# C053: Assignment Problems with Dual Potentials" ∧
    (excerptLines% "heading" : List String)[2]? = some "> Planned as C053; the package was built as C055." := by decide

theorem literal_scorer_calls :
    let lines : List String := excerptLines% "method"
    (lines.drop 7).take 13 =
      ["self.evaluate_h1_cost_accuracy(0.40, 0.65, 0.04, 0.035, 30),",
       "self.evaluate_h2_stage_saturation({1: 0.45, 3: 0.60, 5: 0.72, 8: 0.72}),",
       "self.evaluate_h3_minor_rewrite_invariance(0.02),",
       "self.evaluate_h4_antibody_transfer(False, 0.14),",
       "self.evaluate_h5_refusal_bluffing(0.55, 0.20),",
       "self.evaluate_h6_loss_ledger_conservation(0, 0),",
       "self.evaluate_h7_licensed_context_lift(0, 0),",
       "self.evaluate_h8_curvature_refusal(0, 0),",
       "self.evaluate_h9_zero_float_law(0, 0),",
       "self.evaluate_h10_deductive_solver_invariance(0.95, 0.95),",
       "self.evaluate_h11_magma_witness(0),",
       "self.evaluate_h12_semantic_mutant_kill({\"pilot_22\": 4, \"pilot_23\": 5, \"pilot_55\": 4}),",
       "self.evaluate_h13_preflight_leak_free(0, 0),"] ∧
    lines[21]? = some "return build_evaluation_report(verdicts)" := by decide +kernel

end Reasoning.AgentFour.Remainder
