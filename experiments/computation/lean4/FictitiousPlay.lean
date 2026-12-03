namespace ComputationReview.FictitiousPlay

/-- Twice the unperturbed three strategy utilities. -/
structure Scores where
  a : Int
  b : Int
  c : Int
deriving DecidableEq, Repr

inductive Action where | first | second | third
deriving DecidableEq, Repr

def winner (u : Scores) : Action :=
  if u.a ≥ u.b ∧ u.a ≥ u.c then .first
  else if u.b ≥ u.c then .second else .third

def step (u : Scores) : Scores :=
  match winner u with
  | .first => ⟨u.a, u.b + 1, u.c - 1⟩
  | .second => ⟨u.a - 1, u.b, u.c + 1⟩
  | .third => ⟨u.a + 1, u.b - 1, u.c⟩

def run (u : Scores) : Nat → Scores
  | 0 => u
  | n + 1 => step (run u n)

theorem run_add (u : Scores) (m n : Nat) : run u (m+n) = run (run u m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

def firstPhase (k j : Nat) : Scores := ⟨2*(k:Int), -4*(k:Int)+j, 2*(k:Int)-j⟩
def secondPhase (k j : Nat) : Scores := ⟨2*(k:Int)-j, 2*(k:Int)+1, -4*(k:Int)-1+j⟩
def thirdPhase (k j : Nat) : Scores := ⟨-4*(k:Int)-3+j, 2*(k:Int)+1-j, 2*(k:Int)+2⟩

theorem first_steps (k j : Nat) (h : j ≤ 6*k+1) :
    run (firstPhase k 0) j = firstPhase k j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run, ih (by omega)]
    have w : winner (firstPhase k j) = .first := by
      unfold winner; rw [if_pos (by dsimp [firstPhase]; constructor <;> omega)]
    unfold step; rw [w]; dsimp [firstPhase]
    congr 1 <;> omega

theorem second_steps (k j : Nat) (h : j ≤ 6*k+3) :
    run (secondPhase k 0) j = secondPhase k j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run, ih (by omega)]
    have w : winner (secondPhase k j) = .second := by
      unfold winner; rw [if_neg (by dsimp [secondPhase]; omega), if_pos (by dsimp [secondPhase]; omega)]
    unfold step; rw [w]; dsimp [secondPhase]
    congr 1 <;> omega

theorem third_steps (k j : Nat) (h : j ≤ 6*k+5) :
    run (thirdPhase k 0) j = thirdPhase k j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run, ih (by omega)]
    have w : winner (thirdPhase k j) = .third := by
      unfold winner; rw [if_neg (by dsimp [thirdPhase]; omega), if_neg (by dsimp [thirdPhase]; omega)]
    unfold step; rw [w]; dsimp [thirdPhase]
    congr 1 <;> omega

theorem one_cycle (k : Nat) :
    run (firstPhase k 0) ((6*k+1)+(6*k+3)+(6*k+5)) = firstPhase (k+1) 0 := by
  have endA : firstPhase k (6*k+1) = secondPhase k 0 := by
    unfold firstPhase secondPhase; congr 1 <;> omega
  have endB : secondPhase k (6*k+3) = thirdPhase k 0 := by
    unfold secondPhase thirdPhase; congr 1 <;> omega
  rw [run_add _ ((6*k+1)+(6*k+3)) (6*k+5), run_add _ (6*k+1) (6*k+3), first_steps k _ (Nat.le_refl _), endA,
      second_steps k _ (Nat.le_refl _), endB, third_steps k _ (Nat.le_refl _)]
  unfold thirdPhase firstPhase; congr 1 <;> omega

theorem square_checkpoint (k : Nat) :
    run ⟨0,0,0⟩ (9*k*k) = firstPhase k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have split : 9*(k+1)*(k+1) = 9*k*k + ((6*k+1)+(6*k+3)+(6*k+5)) := by
      simp [Nat.mul_add, Nat.add_mul]; omega
    rw [split, run_add, ih, one_cycle]

/-- Adding the ranked perturbations preserves the lexicographic winner on the integral lattice. -/
theorem strict_lift (u : Scores) :
    let a := 12*u.a+75
    let b := 12*u.b+74
    let c := 12*u.c+73
    match winner u with
    | .first => a > b ∧ a > c
    | .second => b > a ∧ b > c
    | .third => c > a ∧ c > b := by
  exact if h : u.a ≥ u.b ∧ u.a ≥ u.c then by
    simp only [winner, if_pos h]; constructor <;> omega
  else if j : u.b ≥ u.c then by
    simp only [winner, if_neg h, if_pos j]; constructor <;> omega
  else by
    simp only [winner, if_neg h, if_neg j]; constructor <;> omega

/-- At the paper's macro-cycle time, the first core strategy has largest raw score. -/
theorem macro_score (k : Nat) (hk : 1 ≤ k) :
    let u := firstPhase k 2
    winner u = .first ∧ 12*u.a+75 = 24*(k:Int)+75 := by
  dsimp only
  unfold winner; rw [if_pos (by dsimp [firstPhase]; constructor <;> omega)]
  exact ⟨rfl, by dsimp [firstPhase]; omega⟩

/-- Multiplying the source's integer matrix by the weights (0,1,1,1). -/
def payoffs (z a b c : Int) : Int × Int × Int × Int :=
  (-99*a-50*b-73*c, 99*z-12*b+12*c, 50*z+12*a-12*c, 73*z-12*a+12*b)

theorem equilibrium_payoffs : payoffs 0 1 1 1 = (-222, 0, 0, 0) := by decide

theorem shifted_payoffs (a b c : Int) :
    let u : Scores := ⟨2+c-b, -2+a-c, b-a⟩
    payoffs 1 a b c = (-99*a-50*b-73*c, 12*u.a+75, 12*u.b+74, 12*u.c+73) := by
  dsimp [payoffs]; simp only [Prod.mk.injEq]
  exact ⟨True.intro, by omega, by omega, by omega⟩

theorem restarted_checkpoint (k : Nat) (hk : 1 ≤ k) :
    run ⟨2,-2,0⟩ (9*k*k+2-11) = firstPhase k 2 := by
  have t : 9 ≤ 9*k*k := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 9 hk) hk
    simpa using h
  have start : run ⟨0,0,0⟩ 11 = ⟨2,-2,0⟩ := by decide
  calc
    _ = run ⟨0,0,0⟩ (11 + (9*k*k+2-11)) := by rw [run_add, start]
    _ = run ⟨0,0,0⟩ (9*k*k+2) := by congr 1; omega
    _ = firstPhase k 2 := by rw [run_add _ (9*k*k) 2, square_checkpoint, first_steps k 2 (by omega)]

end ComputationReview.FictitiousPlay
