namespace WitnessedDifference.NoisyTriangleMarginals

-- Each atom describes one difference pattern around the three-edge cycle.
-- It comprises two complementary vertex assignments of equal weight.
structure Atoms where
  none : Int
  firstSecond : Int
  firstThird : Int
  secondThird : Int

def Admissible (a : Atoms) : Prop :=
  0 ≤ a.none ∧ 0 ≤ a.firstSecond ∧ 0 ≤ a.firstThird ∧ 0 ≤ a.secondThird

def Reports (a : Atoms) (d p q r : Int) : Prop :=
  a.none + a.firstSecond + a.firstThird + a.secondThird = 2*d ∧
  a.firstSecond + a.firstThird = 2*p ∧
  a.firstSecond + a.secondThird = 2*q ∧
  a.firstThird + a.secondThird = 2*r

def canonical (d p q r : Int) : Atoms :=
  ⟨2*d-p-q-r, p+q-r, p+r-q, q+r-p⟩

private theorem canonical_reports (d p q r : Int) : Reports (canonical d p q r) d p q r := by
  unfold Reports canonical
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp <;> omega

private theorem reports_determine_atoms (a : Atoms) (d p q r : Int)
    (h : Reports a d p q r) : a = canonical d p q r := by
  cases a with
  | mk a b c e =>
    rcases h with ⟨ht, hp, hq, hr⟩
    unfold canonical
    dsimp at ht hp hq hr
    congr <;> omega

theorem triangle_glues_iff (d p q r : Int) :
    (∃ a, Admissible a ∧ Reports a d p q r) ↔
      p ≤ q+r ∧ q ≤ p+r ∧ r ≤ p+q ∧ p+q+r ≤ 2*d := by
  constructor
  · rintro ⟨a, h, hr⟩
    have eq := reports_determine_atoms a d p q r hr
    rw [eq] at h
    rcases h with ⟨h0,h1,h2,h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [canonical] at * <;> omega
  · rintro ⟨h0,h1,h2,h3⟩
    refine ⟨canonical d p q r, ?_, canonical_reports d p q r⟩
    unfold Admissible canonical
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp <;> omega

theorem even_vertex_parity (x y z : Bool) :
    ((x != y) != (y != z)) = (x != z) := by
  cases x <;> cases y <;> cases z <;> decide

abbrev State := Bool × Bool × Bool
abbrev Weighted := List (State × Int)

def weight (condition : Bool) (n : Int) : Int := if condition then n else 0
def total (ws : Weighted) : Int := (ws.map Prod.snd).sum
def count (event : State → Bool) (ws : Weighted) : Int :=
  (ws.map fun a => weight (event a.1) a.2).sum
def m01 (s : State) : Bool := s.1 != s.2.1
def m12 (s : State) : Bool := s.2.1 != s.2.2
def m02 (s : State) : Bool := s.1 != s.2.2
def Positive (ws : Weighted) : Prop := ∀ e ∈ ws, 0 ≤ e.2

private theorem distribution_facets (ws : Weighted) (nonneg : Positive ws) :
    count m01 ws ≤ count m12 ws + count m02 ws ∧
    count m12 ws ≤ count m01 ws + count m02 ws ∧
    count m02 ws ≤ count m01 ws + count m12 ws ∧
    count m01 ws + count m12 ws + count m02 ws ≤ 2 * total ws := by
  induction ws with
  | nil => decide
  | cons e rest ih =>
    have he := nonneg e List.mem_cons_self
    have htail := ih (fun t ht => nonneg t (List.mem_cons_of_mem _ ht))
    rcases e with ⟨⟨a,b,c⟩,w⟩
    rcases htail with ⟨h0,h1,h2,h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [count, total, List.map_cons, List.sum_cons] at * <;>
      cases a <;> cases b <;> cases c <;>
      simp [m01, m12, m02, weight] at h0 h1 h2 h3 he ⊢ <;> omega

def expand (a : Atoms) : Weighted :=
  [((false,false,false),a.none), ((true,true,true),a.none),
   ((false,true,false),a.firstSecond), ((true,false,true),a.firstSecond),
   ((false,true,true),a.firstThird), ((true,false,false),a.firstThird),
   ((false,false,true),a.secondThird), ((true,true,false),a.secondThird)]

def FullReports (ws : Weighted) (d p q r : Int) : Prop :=
  total ws = 4*d ∧ count (fun x => x.1) ws = 2*d ∧
  count (fun x => x.2.1) ws = 2*d ∧ count (fun x => x.2.2) ws = 2*d ∧
  count m01 ws = 4*p ∧ count m12 ws = 4*q ∧ count m02 ws = 4*r

private theorem expanded_reports (a : Atoms) (d p q r : Int) (h : Reports a d p q r) :
    FullReports (expand a) d p q r := by
  rcases h with ⟨h0,h1,h2,h3⟩
  unfold FullReports
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [expand, total, count, m01, m12, m02, weight] <;> omega

private theorem expanded_positive (a : Atoms) (h : Admissible a) : Positive (expand a) := by
  rcases h with ⟨h0,h1,h2,h3⟩
  rintro e he
  simp [expand] at he
  rcases he with h | h | h | h | h | h | h | h <;> subst e <;> assumption

/-- Exact eligibility for true joint assignments with uniform one-bit margins,
    in integer numerator units over the shared denominator 4*d. -/
theorem positive_joint_iff (d p q r : Int) :
    (∃ ws, Positive ws ∧ FullReports ws d p q r) ↔
      p ≤ q+r ∧ q ≤ p+r ∧ r ≤ p+q ∧ p+q+r ≤ 2*d := by
  constructor
  · rintro ⟨ws,hp,hr⟩
    obtain ⟨a,b,c,e⟩ := distribution_facets ws hp
    obtain ⟨ht,_,_,_,h0,h1,h2⟩ := hr
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · intro h
    obtain ⟨a,hp,hr⟩ := (triangle_glues_iff d p q r).mpr h
    exact ⟨expand a, expanded_positive a hp, expanded_reports a d p q r hr⟩

theorem full_support_does_not_imply_positive_lift :
    0 < (3 : Int) ∧ (3 : Int) < 4 ∧ ¬ ∃ ws, Positive ws ∧ FullReports ws 4 3 3 3 := by
  rw [positive_joint_iff]
  decide

#print axioms triangle_glues_iff
#print axioms even_vertex_parity
#print axioms full_support_does_not_imply_positive_lift
#print axioms positive_joint_iff

end WitnessedDifference.NoisyTriangleMarginals
