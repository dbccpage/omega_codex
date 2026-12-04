namespace ReplayFiniteCover

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def suffixes : List String :=
  ["01", "02", "03", "04", "05", "06", "07", "08",
   "09", "10", "11", "12", "13", "14", "15"]

def dirs (side : String) : List String :=
  suffixes.map (fun i => side ++ "-MAT-" ++ i)

def attempts := dirs "N" ++ dirs "U"
def bellDirs := (dirs "U").take 5
def policyDirs := dirs "N" ++ (dirs "U").drop 5

def files : List String := ["manuscript.md", "positive.json", "negative.json"]

-- Relative to the copied replay root; neither component contains a slash.
def manifest : List (String × String) :=
  attempts.flatMap (fun d => files.map (fun f => (d, f)))

theorem manifest_partition :
    (dirs "N").length = 15 ∧ (dirs "U").length = 15 ∧
    attempts.length = 30 ∧ attempts.Nodup ∧ files.length = 3 ∧
    manifest.length = 90 ∧ manifest.Nodup := by decide
#print axioms manifest_partition

theorem replay_partition :
    attempts = dirs "N" ++ bellDirs ++ (dirs "U").drop 5 ∧
    policyDirs.length = 25 ∧ bellDirs.length = 5 ∧
    (policyDirs ++ bellDirs).Nodup := by decide
#print axioms replay_partition

inductive AuthorityEffect where
  | record_only
  | act
  deriving DecidableEq

structure Ledger where
  felt : Nat
  evidence : List String
  authority : AuthorityEffect

def raiseOnly (k : Nat) (s : Ledger) : Ledger :=
  { s with felt := s.felt + k }

def policyReplay (d : String) (k : Nat) (s : Ledger) : Option Ledger :=
  if d ∈ policyDirs then some (raiseOnly k s) else none

theorem salience_gate (d : String) (hd : d ∈ policyDirs) (k : Nat) (s : Ledger) :
    policyReplay d k s = some (raiseOnly k s) ∧
    (raiseOnly k s).felt = s.felt + k ∧
    (raiseOnly k s).evidence = s.evidence ∧
    (raiseOnly k s).authority = s.authority ∧
    (s.authority = .record_only → (raiseOnly k s).authority ≠ .act) ∧
    (∀ x : String, x ∉ s.evidence → x ∉ (raiseOnly k s).evidence) := by
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_⟩
  · simp [policyReplay, hd]
  · intro hr
    change s.authority ≠ .act
    rw [hr]
    decide
  · intro x hx
    exact hx
#print axioms salience_gate

-- p x y a b is the integer numerator at settings x,y and outcomes a,b.
-- For a probability table every row has the same positive denominator d.
abbrev Box := Bool → Bool → Bool → Bool → Int
abbrev Row := Bool → Bool → Int

def plus (p q : Box) : Box := fun x y a b => p x y a b + q x y a b
def scale (k : Int) (p : Box) : Box := fun x y a b => k * p x y a b
def zeroBox : Box := fun _ _ _ _ => 0
def white : Box := fun _ _ _ _ => 1  -- denominator 4

def ma (p : Box) (x y a : Bool) := p x y a false + p x y a true
def mb (p : Box) (x y b : Bool) := p x y false b + p x y true b

abbrev Normal (p : Box) (d : Int) : Prop :=
  0 < d ∧ (∀ x y a b : Bool, 0 ≤ p x y a b) ∧
  (∀ x y : Bool, ma p x y false + ma p x y true = d)

abbrev ZeroCoboundary (p : Box) : Prop :=
  (∀ x a : Bool, ma p x false a = ma p x true a) ∧
  (∀ y b : Bool, mb p false y b = mb p true y b)

-- The two-context test on {A,B0}, {A,B1}. A mismatch rules out a joint.
theorem overlap_necessary (p q : Row) (j : Bool → Bool → Bool → Int)
    (hp : ∀ a b, p a b = j a b false + j a b true)
    (hq : ∀ a c, q a c = j a false c + j a true c) (a : Bool) :
    p a false + p a true = q a false + q a true := by
  rw [hp a false, hp a true, hq a false, hq a true]
  omega
#print axioms overlap_necessary

-- Conditional-product numerators, with the shared marginal cleared.
-- On a zero-mass slice of nonnegative rows the joint can be set to zero.
def prodNum (p q : Row) (a b c : Bool) := p a b * q a c

theorem overlap_product (p q : Row)
    (h : ∀ a, p a false + p a true = q a false + q a true) :
    (∀ a b, prodNum p q a b false + prodNum p q a b true =
       p a b * (p a false + p a true)) ∧
    (∀ a c, prodNum p q a false c + prodNum p q a true c =
       (q a false + q a true) * q a c) := by
  constructor
  · intro a b
    simp only [prodNum, ← Int.mul_add, h a]
  · intro a c
    simp only [prodNum, ← Int.add_mul, h a]
#print axioms overlap_product

structure Atom where
  a0 : Bool
  a1 : Bool
  b0 : Bool
  b1 : Bool

def alice (s : Atom) (x : Bool) := if x then s.a1 else s.a0
def bob   (s : Atom) (y : Bool) := if y then s.b1 else s.b0

def det (s : Atom) : Box := fun x y a b =>
  if a = alice s x ∧ b = bob s y then 1 else 0

def corr (p : Box) (x y : Bool) : Int :=
  p x y false false + p x y true true - p x y false true - p x y true false

def chsh (p : Box) : Int :=
  corr p false false + corr p false true + corr p true false - corr p true true

theorem atom_facts (s : Atom) :
    Normal (det s) 1 ∧ ZeroCoboundary (det s) ∧
    -2 ≤ chsh (det s) ∧ chsh (det s) ≤ 2 := by
  cases s with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide
#print axioms atom_facts

theorem compatible_add {p q : Box}
    (hp : ZeroCoboundary p) (hq : ZeroCoboundary q) :
    ZeroCoboundary (plus p q) := by
  constructor
  · intro x a
    have h := hp.1 x a
    have g := hq.1 x a
    simp only [ma, plus] at h g ⊢
    omega
  · intro y b
    have h := hp.2 y b
    have g := hq.2 y b
    simp only [mb, plus] at h g ⊢
    omega
#print axioms compatible_add

def total : List Atom → Box
  | [] => zeroBox
  | s :: ss => plus (det s) (total ss)

-- Repetitions encode nonnegative rational weights with a common denominator.
def mass : List Atom → Int
  | [] => 0
  | _ :: ss => 1 + mass ss

theorem local_overlap (ss : List Atom) : ZeroCoboundary (total ss) := by
  induction ss with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons s ss ih => exact compatible_add (atom_facts s).2.1 ih
#print axioms local_overlap

theorem corr_add (p q : Box) (x y : Bool) :
    corr (plus p q) x y = corr p x y + corr q x y := by
  dsimp [corr, plus]
  omega
#print axioms corr_add

theorem corr_scale (k : Int) (p : Box) (x y : Bool) :
    corr (scale k p) x y = k * corr p x y := by
  simp only [corr, scale, Int.mul_add, Int.mul_sub]
#print axioms corr_scale

theorem chsh_scale (k : Int) (p : Box) :
    chsh (scale k p) = k * chsh p := by
  simp only [chsh, corr_scale, Int.mul_add, Int.mul_sub]
#print axioms chsh_scale

structure Weights where
  w00 : Int
  w01 : Int
  w10 : Int
  w11 : Int

def value (w : Weights) (p : Box) : Int :=
  w.w00 * corr p false false + w.w01 * corr p false true +
  w.w10 * corr p true false + w.w11 * corr p true true

def canonical : Weights := ⟨1, 1, 1, -1⟩

theorem canonical_value (p : Box) : value canonical p = chsh p := by
  simp [value, canonical, chsh, Int.neg_mul, Int.sub_eq_add_neg]
#print axioms canonical_value

theorem value_add (w : Weights) (p q : Box) :
    value w (plus p q) = value w p + value w q := by
  simp only [value, corr_add, Int.mul_add]
  omega
#print axioms value_add

theorem value_zero (w : Weights) : value w zeroBox = 0 := by
  simp [value, corr, zeroBox]
#print axioms value_zero

abbrev Feasible (w : Weights) : Prop := ∀ s : Atom, value w (det s) ≤ 2

theorem canonical_feasible : Feasible canonical := by
  intro s
  rw [canonical_value]
  exact (atom_facts s).2.2.2
#print axioms canonical_feasible

theorem mixture_bound (w : Weights) (h : Feasible w) (ss : List Atom) :
    value w (total ss) ≤ mass ss * 2 := by
  induction ss with
  | nil => simp [total, mass, value_zero]
  | cons s ss ih =>
    change value w (plus (det s) (total ss)) ≤ (1 + mass ss) * 2
    rw [value_add]
    have hs := h s
    omega
#print axioms mixture_bound

theorem dual_criterion (w : Weights) :
    (∀ ss : List Atom, value w (total ss) ≤ mass ss * 2) ↔ Feasible w := by
  constructor
  · intro h s
    have hs := h [s]
    simpa [total, mass, value_add, value_zero] using hs
  · exact fun h ss => mixture_bound w h ss
#print axioms dual_criterion

def zeros : Atom := ⟨false, false, false, false⟩

theorem all_plus_infeasible : ¬ Feasible ⟨1, 1, 1, 1⟩ := by
  intro h
  exact (by decide : ¬ value ⟨1, 1, 1, 1⟩ (det zeros) ≤ 2) (h zeros)
#print axioms all_plus_infeasible

-- A rational joint, expressed after clearing a common positive multiplier.
def HasJoint (p : Box) (d : Int) : Prop :=
  ∃ (ss : List Atom) (k : Int),
    0 < k ∧ mass ss = k * d ∧ total ss = scale k p

theorem joint_bound {p : Box} {d : Int} (h : HasJoint p d) :
    chsh p ≤ d * 2 := by
  obtain ⟨ss, k, hk, hm, ht⟩ := h
  have hb := mixture_bound canonical canonical_feasible ss
  rw [canonical_value, ht, chsh_scale, hm, Int.mul_assoc k d 2] at hb
  by_cases hh : chsh p ≤ d * 2
  · exact hh
  · have hl : d * 2 < chsh p := by omega
    have hlt := Int.mul_lt_mul_of_pos_left hl hk
    omega
#print axioms joint_bound

def facets : List Weights :=
  [canonical, ⟨1,1,-1,1⟩, ⟨1,-1,1,1⟩, ⟨-1,1,1,1⟩,
   ⟨-1,-1,-1,1⟩, ⟨-1,-1,1,-1⟩, ⟨-1,1,-1,-1⟩, ⟨1,-1,-1,-1⟩]

-- This is a facet excess NUMERATOR, not an overlap norm.
def excess (p : Box) (d : Int) : Int :=
  facets.foldl (fun z w => max z (value w p - 2*d)) 0

def pr : Box := fun x y a b =>
  if x && y then (if a = b then 0 else 1) else (if a = b then 1 else 0)

-- A Hardy-type representative: half PR, half the all-zero strategy.
def hardy : Box := plus pr (scale 2 (det zeros))

theorem finite_boxes :
    Normal white 4 ∧ ZeroCoboundary white ∧ chsh white = 0 ∧
    Normal pr 2 ∧ ZeroCoboundary pr ∧ chsh pr = 4*2 ∧ excess pr 2 = 2*2 ∧
    Normal hardy 4 ∧ ZeroCoboundary hardy ∧
    chsh hardy = 3*4 ∧ excess hardy 4 = 1*4 := by decide
#print axioms finite_boxes

theorem no_global_joint : ¬ HasJoint pr 2 ∧ ¬ HasJoint hardy 4 := by
  constructor
  · intro h
    exact (by decide : ¬ chsh pr ≤ (2:Int)*2) (joint_bound h)
  · intro h
    exact (by decide : ¬ chsh hardy ≤ (4:Int)*2) (joint_bound h)
#print axioms no_global_joint

abbrev Supported (p : Box) (s : Atom) : Prop :=
  ∀ x y : Bool, 0 < p x y (alice s x) (bob s y)

theorem hardy_event :
    Supported hardy zeros ∧ 0 < hardy false false true true ∧
    (∀ a1 b1 : Bool, ¬ Supported hardy ⟨true, a1, true, b1⟩) := by decide
#print axioms hardy_event

-- Visibility n/q. Output row denominator is 4*d*q.
def whiteMix (p : Box) (d n q : Int) : Box :=
  plus (scale (4*n) p) (scale ((q-n)*d) white)

theorem mix_corr (p : Box) (d n q : Int) (x y : Bool) :
    corr (whiteMix p d n q) x y = (4*n) * corr p x y := by
  have hz : corr white x y = 0 := rfl
  simp only [whiteMix, corr_add, corr_scale, hz, Int.mul_zero, Int.add_zero]
#print axioms mix_corr

theorem mix_score (p : Box) (d n q : Int) :
    chsh (whiteMix p d n q) = (4*n) * chsh p := by
  simp only [chsh, mix_corr, Int.mul_add, Int.mul_sub]
#print axioms mix_score

-- S = chsh p / d >= 2; v = (2*d)/(chsh p). No truncated division.
theorem visibility_to_bound (p : Box) (d : Int) (hd : 0 < d)
    (hs : 2*d ≤ chsh p) :
    (0 < 2*d ∧ 2*d ≤ chsh p) ∧
    chsh (whiteMix p d (2*d) (chsh p)) = 2 * ((4*d) * chsh p) := by
  refine ⟨⟨by omega, hs⟩, ?_⟩
  rw [mix_score]
  simp only [← Int.mul_assoc] <;> rfl
#print axioms visibility_to_bound

def nearBox : Box := fun x y a b =>
  if pr x y a b = 1 then 17071 else 2929

theorem visibility_example :
    Normal nearBox 40000 ∧ ZeroCoboundary nearBox ∧
    chsh nearBox * 2500 = 40000 * 7071 ∧
    Normal (whiteMix nearBox 40000 5000 7071) (4*40000*7071) ∧
    chsh (whiteMix nearBox 40000 5000 7071) = 2*(4*40000*7071) ∧
    excess (whiteMix nearBox 40000 5000 7071) (4*40000*7071) = 0 := by decide
#print axioms visibility_example

-- Declared scopes. This is not a theorem about operating-system I/O.
inductive Job where
  | replay_observer_context | m34 | der10525

inductive Input where
  | editions | copied (dir file : String) | warrantNumerals

def inScope : Job → Input → Prop
  | .replay_observer_context, .editions => True
  | .m34, .copied d f => (d,f) ∈ manifest
  | .der10525, .warrantNumerals => True
  | _, _ => False

theorem scope_separation (d f : String) (h : (d,f) ∈ manifest) :
    inScope .m34 (.copied d f) ∧
    ¬ inScope .replay_observer_context (.copied d f) ∧
    inScope .replay_observer_context .editions ∧ ¬ inScope .m34 .editions ∧
    inScope .der10525 .warrantNumerals ∧ ¬ inScope .m34 .warrantNumerals ∧
    ¬ inScope .der10525 (.copied d f) :=
  ⟨h, fun e => e, True.intro, fun e => e, True.intro, fun e => e, fun e => e⟩
#print axioms scope_separation

end ReplayFiniteCover
