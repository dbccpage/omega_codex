namespace DeficiencyRecoveryNotes

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/- A finite manifest. None of the following definitions performs file IO. -/

inductive LeanFile where
  | boundedLoss | weightedProfileDefect
  deriving BEq, DecidableEq

inductive Src where
  | compression | boundedLoss | supportErasure | lp | decision | least | simplex | latency
  deriving BEq, DecidableEq

inductive Suite where
  | task | latency | boundedLoss | simplex | deficiency | composition
  | decision | lp | least | primal | prior
  deriving BEq, DecidableEq

structure Note where
  dir : String
  target : LeanFile
  sources : List Src
  suite : Suite

def single (name : String) (s : Src) (t : Suite) : Note :=
  ⟨name, .boundedLoss, [s], t⟩

def notes : List Note := [
  single "balanced_erasure_recovery"       .compression .task,
  single "binary_report_deficiency"        .compression .task,
  single "bounded_loss_variation"           .boundedLoss .boundedLoss,
  single "cross_fiber_dual_bound"           .compression .task,
  single "deficiency_composition"           .boundedLoss .composition,
  single "deficiency_decision"              .decision .decision,
  single "deficiency_event_certificates"    .boundedLoss .deficiency,
  single "deficiency_lp_certificates"       .lp .lp,
  single "deficiency_primal_certificate"    .boundedLoss .primal,
  single "deficiency_simplex"               .simplex .simplex,
  single "least_favorable_erasure"          .supportErasure .task,
  single "least_favorable_prior"            .least .least,
  single "minimax_erasure_layers"           .supportErasure .task,
  single "minimax_fiber_recovery"           .compression .task,
  single "point_fiber_deficiency"           .compression .task,
  single "priced_recovery_certificate"      .compression .task,
  single "priced_recovery_columns"          .compression .task,
  single "prior_erasure_marginals"          .supportErasure .task,
  single "prior_fiber_recovery"             .compression .task,
  single "prior_point_fiber_deficiency"     .compression .task,
  single "prior_support_erasure"            .supportErasure .task,
  ⟨"prior_weighted_deficiency", .boundedLoss, [.lp, .decision], .prior⟩,
  single "recovery_directional_perturbation" .compression .task,
  single "recovery_optimal_segment"         .compression .task,
  single "recovery_optimality_conditions"   .compression .task,
  single "recovery_perturbation_bounds"     .compression .task,
  single "recovery_prior_certificate"       .compression .task,
  single "report_classification_deficiency" .compression .task,
  single "report_recovery_lower_bound"      .compression .task,
  single "report_recovery_upper_bound"      .compression .task,
  single "stochastic_risk_transfer"         .boundedLoss .boundedLoss,
  single "strongest_pair_recovery_bound"    .compression .task,
  single "task_compression_deficiency"      .compression .task,
  single "uniform_support_erasure"          .supportErasure .task,
  ⟨"weighted_profile_defect", .weightedProfileDefect, [.latency], .latency⟩]

def leanLinks := notes.map Note.target
def srcLinks := notes.flatMap Note.sources
def testLinks := notes.map Note.suite

def srcOrder : List Src :=
  [.compression, .boundedLoss, .supportErasure, .lp, .decision, .least, .simplex, .latency]
def suiteOrder : List Suite :=
  [.task, .latency, .boundedLoss, .simplex, .deficiency, .composition,
   .decision, .lp, .least, .primal, .prior]

-- Recorded case counts, not observations of a test runner in Lean.
def historicalCases : Suite → Nat
  | .task => 39
  | .latency => 28
  | .boundedLoss => 7
  | .simplex => 4
  | _ => 3

theorem lean_partition :
    notes.length = 35 ∧ (notes.map Note.dir).eraseDups.length = 35 ∧
    leanLinks.count .boundedLoss = 34 ∧ leanLinks.count .weightedProfileDefect = 1 ∧
    ((notes.filter (fun n => n.target == .weightedProfileDefect)).map Note.dir) =
      ["weighted_profile_defect"] := by decide

theorem source_partition :
    srcLinks.length = 36 ∧ srcLinks.eraseDups.length = 8 ∧
    srcOrder.map (fun s => srcLinks.count s) = [19,5,5,2,2,1,1,1] ∧
    ((notes.filter (fun n => n.sources.length != 1)).map (fun n => (n.dir, n.sources))) =
      [("prior_weighted_deficiency", [Src.lp, Src.decision])] := by decide

theorem test_partition :
    testLinks.length = 35 ∧ testLinks.eraseDups.length = 11 ∧
    suiteOrder.map (fun t => testLinks.count t) = [24,1,2,1,1,1,1,1,1,1,1] ∧
    suiteOrder.map historicalCases = [39,28,7,4,3,3,3,3,3,3,3] ∧
    (suiteOrder.map historicalCases).sum = 99 := by decide

def route : LeanFile → String
  | .boundedLoss => "DER-10576"
  | .weightedProfileDefect => "OWE-8032"

inductive Evidence where
  | reference
  | oldRun (cases : Nat)
  | readBack (pins headings bindings ports : Bool)

def noteCheck : Evidence → Bool
  | .reference | .oldRun _ => false
  | .readBack p h b t => p && h && b && t

theorem note_reference_not_check :
    route .boundedLoss = "DER-10576" ∧ route .weightedProfileDefect = "OWE-8032" ∧
    leanLinks.count .boundedLoss = 34 ∧ leanLinks.count .weightedProfileDefect = 1 ∧
    (suiteOrder.map historicalCases).sum = 99 ∧
    noteCheck .reference = false ∧
    noteCheck (.oldRun (suiteOrder.map historicalCases).sum) = false ∧
    noteCheck (.readBack true true false true) = false ∧
    noteCheck (.readBack true true true true) = true := by decide

#print axioms lean_partition
#print axioms source_partition
#print axioms test_partition
#print axioms note_reference_not_check

/- Finite sums over occurrences. Repeated indices retain their multiplicity. -/

variable {I J K V : Type}

def tot {A : Type} : List A → (A → Int) → Int
  | [], _ => 0
  | a :: t, f => f a + tot t f

theorem sCongr (xs : List I) {f g : I → Int} (h : ∀ i, f i = g i) :
    tot xs f = tot xs g := by
  induction xs with
  | nil => rfl
  | cons i t ih => change f i + tot t f = g i + tot t g; rw [h i, ih]

theorem sMono (xs : List I) (f g : I → Int) (h : ∀ i, f i ≤ g i) :
    tot xs f ≤ tot xs g := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons i t ih => exact Int.add_le_add (h i) ih

theorem sZero (xs : List I) : tot xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons i t ih => simp only [tot, ih, Int.zero_add]

theorem sNonneg (xs : List I) (f : I → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ tot xs f := by
  have v := sMono xs (fun _ => 0) f h
  rwa [sZero] at v

theorem sAdd (xs : List I) (f g : I → Int) :
    tot xs (fun i => f i + g i) = tot xs f + tot xs g := by
  induction xs with
  | nil => rfl
  | cons i t ih => simp only [tot, ih] <;> omega

theorem sSub (xs : List I) (f g : I → Int) :
    tot xs (fun i => f i - g i) = tot xs f - tot xs g := by
  induction xs with
  | nil => rfl
  | cons i t ih => simp only [tot, ih] <;> omega

theorem sR (xs : List I) (f : I → Int) (k : Int) :
    tot xs (fun i => f i * k) = tot xs f * k := by
  induction xs with
  | nil => simp only [tot, Int.zero_mul]
  | cons i t ih =>
    change f i * k + tot t (fun j => f j * k) = (f i + tot t f) * k
    rw [ih, Int.add_mul]

theorem sL (xs : List I) (k : Int) (f : I → Int) :
    tot xs (fun i => k * f i) = k * tot xs f := by
  induction xs with
  | nil => simp only [tot, Int.mul_zero]
  | cons i t ih =>
    change k * f i + tot t (fun j => k * f j) = k * (f i + tot t f)
    rw [ih, Int.mul_add]

theorem sSwap (xs : List I) (ys : List J) (f : I → J → Int) :
    tot xs (fun i => tot ys (f i)) = tot ys (fun j => tot xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (sZero ys).symm
  | cons i t ih =>
    change tot ys (f i) + tot t (fun x => tot ys (f x)) =
      tot ys (fun j => f i j + tot t (fun x => f x j))
    rw [ih, sAdd]

theorem sPos (xs : List I) (f : I → Int) (hf : ∀ i, 0 ≤ f i) :
    0 < tot xs f ↔ ∃ i ∈ xs, 0 < f i := by
  induction xs with
  | nil => simp [tot]
  | cons a t ih =>
    have ha := hf a
    have ht := sNonneg t f hf
    constructor
    · intro h
      change 0 < f a + tot t f at h
      by_cases k : 0 < f a
      · exact ⟨a, List.mem_cons_self .., k⟩
      · obtain ⟨i, hi, hp⟩ := ih.mp (by omega)
        exact ⟨i, List.mem_cons_of_mem _ hi, hp⟩
    · intro h
      obtain ⟨i, hi, hp⟩ := h
      change 0 < f a + tot t f
      rcases List.mem_cons.mp hi with same | later
      · subst i; omega
      · have k := ih.mpr ⟨i, later, hp⟩
        omega

theorem sZeroIff (xs : List I) (f : I → Int) (hf : ∀ i, 0 ≤ f i) :
    tot xs f = 0 ↔ ∀ i ∈ xs, f i = 0 := by
  constructor
  · intro h i hi
    have hn := hf i
    by_cases hp : 0 < f i
    · have bad := (sPos xs f hf).mpr ⟨i, hi, hp⟩
      omega
    · omega
  · intro h
    have hn := sNonneg xs f hf
    by_cases hp : 0 < tot xs f
    · obtain ⟨i, hi, k⟩ := (sPos xs f hf).mp hp
      have hz := h i hi
      omega
    · omega

#print axioms sCongr
#print axioms sMono
#print axioms sZero
#print axioms sNonneg
#print axioms sAdd
#print axioms sSub
#print axioms sR
#print axioms sL
#print axioms sSwap
#print axioms sPos
#print axioms sZeroIff

def pos (d : Int) := max d 0
def mag (d : Int) := max d (-d)
def pm (xs : List I) (d : I → Int) := tot xs (fun i => pos (d i))
def dot (xs : List I) (d l : I → Int) := tot xs (fun i => d i * l i)

theorem split_mass (xs : List I) (d : I → Int) :
    2 * pm xs d = tot xs d + tot xs (fun i => mag (d i)) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    change 2 * (pos (d a) + pm t d) =
      (d a + tot t d) + (mag (d a) + tot t (fun i => mag (d i)))
    have k : 2 * pos (d a) = d a + mag (d a) := by unfold pos mag; omega
    omega

theorem balanced_mass (xs : List I) (d : I → Int) (h : tot xs d = 0) :
    2 * pm xs d = tot xs (fun i => mag (d i)) := by
  simpa only [h, Int.zero_add] using split_mass xs d

theorem loss_upper (xs : List I) (d l : I → Int) (s : Int)
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ s) : dot xs d l ≤ pm xs d * s := by
  calc
    _ ≤ tot xs (fun i => pos (d i) * s) := by
      apply sMono
      intro i
      by_cases h : 0 ≤ d i
      · rw [pos, Int.max_eq_left h]
        exact Int.mul_le_mul_of_nonneg_left (hl i).2 h
      · have k : d i ≤ 0 := by omega
        rw [pos, Int.max_eq_right k, Int.zero_mul]
        exact Int.mul_nonpos_of_nonpos_of_nonneg k (hl i).1
    _ = _ := sR xs _ s

theorem bounded_loss (xs : List I) (d l : I → Int) (s : Int)
    (bal : tot xs d = 0) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ s) :
    -(s * pm xs d) ≤ dot xs d l ∧ dot xs d l ≤ s * pm xs d := by
  have u := loss_upper xs d l s hl
  have v := loss_upper xs d (fun i => s - l i) s (fun i => by
    obtain ⟨lo, hi⟩ := hl i
    constructor <;> omega)
  have e : dot xs d (fun i => s - l i) = tot xs d * s - dot xs d l := by
    simp only [dot, Int.mul_sub, sSub, sR]
  rw [e, bal, Int.zero_mul, Int.zero_sub] at v
  have low : -(pm xs d * s) ≤ dot xs d l := by omega
  simpa only [Int.mul_comm s (pm xs d)] using And.intro low u

def peak (d s : Int) := if 0 ≤ d then s else 0

theorem loss_attained (xs : List I) (d : I → Int) (s : Int) (hs : 0 ≤ s) :
    (∀ i, 0 ≤ peak (d i) s ∧ peak (d i) s ≤ s) ∧
    dot xs d (fun i => peak (d i) s) = s * pm xs d := by
  constructor
  · intro i
    unfold peak
    split <;> constructor <;> omega
  · calc
      _ = tot xs (fun i => pos (d i) * s) := by
        apply sCongr
        intro i
        by_cases h : 0 ≤ d i
        · simp only [peak, if_pos h, pos, Int.max_eq_left h]
        · have k : d i ≤ 0 := by omega
          simp only [peak, if_neg h, pos, Int.max_eq_right k, Int.mul_zero, Int.zero_mul]
      _ = pm xs d * s := sR xs _ s
      _ = _ := Int.mul_comm .. 

theorem primal_slack_iff (xs : List I) (d : I → Int) (eps : Int) (bal : tot xs d = 0) :
    pm xs d ≤ eps ↔ ∃ u : I → Int,
      (∀ i, d i ≤ u i ∧ -(d i) ≤ u i) ∧ tot xs u ≤ 2 * eps := by
  have mass := balanced_mass xs d bal
  constructor
  · intro h
    exact ⟨fun i => mag (d i), fun i => ⟨Int.le_max_left .., Int.le_max_right ..⟩,
      by omega⟩
  · intro h
    obtain ⟨u, hu, budget⟩ := h
    have k := sMono xs (fun i => mag (d i)) u (fun i => Int.max_le.mpr (hu i))
    omega

#print axioms split_mass
#print axioms balanced_mass
#print axioms loss_upper
#print axioms bounded_loss
#print axioms loss_attained
#print axioms primal_slack_iff

/- Matrix pairing. The first index of a matrix is the index being summed by push. -/

def push (xs : List I) (x : I → Int) (a : I → J → Int) (j : J) :=
  dot xs x (fun i => a i j)

theorem adjoint (xs : List I) (ys : List J) (x : I → Int) (a : I → J → Int)
    (y : J → Int) :
    dot ys (push xs x a) y = dot xs x (fun i => dot ys (a i) y) := by
  calc
    _ = tot ys (fun j => tot xs (fun i => (x i * a i j) * y j)) :=
      sCongr ys (fun j => (sR xs (fun i => x i * a i j) (y j)).symm)
    _ = tot xs (fun i => tot ys (fun j => (x i * a i j) * y j)) :=
      (sSwap xs ys (fun i j => (x i * a i j) * y j)).symm
    _ = _ := sCongr xs (fun i => by
      simpa only [dot, Int.mul_assoc] using sL ys (x i) (fun j => a i j * y j))

theorem dot_scale (xs : List I) (x c : I → Int) (q : Int) :
    dot xs x (fun j => c j * q) = dot xs x c * q := by
  simpa only [dot, Int.mul_assoc] using sR xs (fun j => x j * c j) q

structure LP (Col Row : Type) where
  cols : List Col
  rows : List Row
  a : Col → Row → Int
  b : Row → Int
  c : Col → Int

def Primal (L : LP I J) (z : I → Int) (p : Int) : Prop :=
  0 < p ∧ (∀ j, 0 ≤ z j) ∧ ∀ i, push L.cols z L.a i = L.b i * p

def Dual (L : LP I J) (y : J → Int) (q : Int) : Prop :=
  0 < q ∧ ∀ j, dot L.rows (L.a j) y ≤ L.c j * q

def reducedCost (L : LP I J) (y : J → Int) (q : Int) (j : I) :=
  L.c j * q - dot L.rows (L.a j) y

theorem dual_slack_iff (L : LP I J) (y : J → Int) (q : Int) :
    Dual L y q ↔ 0 < q ∧ ∃ u : I → Int,
      ∀ j, 0 ≤ u j ∧ dot L.rows (L.a j) y + u j = L.c j * q := by
  constructor
  · intro h
    refine ⟨h.1, reducedCost L y q, ?_⟩
    intro j
    have k := h.2 j
    unfold reducedCost
    constructor <;> omega
  · intro h
    obtain ⟨hq, u, hu⟩ := h
    refine ⟨hq, ?_⟩
    intro j
    obtain ⟨hn, he⟩ := hu j
    omega

theorem scaled_gap (L : LP I J) (z : I → Int) (p : Int) (y : J → Int) (q : Int)
    (hp : Primal L z p) :
    dot L.cols z L.c * q - dot L.rows L.b y * p = dot L.cols z (reducedCost L y q) := by
  have pair : dot L.cols z (fun j => dot L.rows (L.a j) y) = dot L.rows L.b y * p := by
    calc
      _ = dot L.rows (push L.cols z L.a) y := (adjoint L.cols L.rows z L.a y).symm
      _ = tot L.rows (fun i => (L.b i * y i) * p) := by
        apply sCongr
        intro i
        change push L.cols z L.a i * y i = (L.b i * y i) * p
        rw [hp.2.2 i]
        ac_rfl
      _ = _ := sR L.rows _ p
  calc
    _ = dot L.cols z (fun j => L.c j * q) - dot L.cols z (fun j => dot L.rows (L.a j) y) := by
      rw [dot_scale, pair]
    _ = _ := by simp only [dot, reducedCost, Int.mul_sub, sSub]

theorem product_nonneg (L : LP I J) (z : I → Int) (p : Int) (y : J → Int) (q : Int)
    (hp : Primal L z p) (hd : Dual L y q) (j : I) : 0 ≤ z j * reducedCost L y q j := by
  apply Int.mul_nonneg (hp.2.1 j)
  have h := hd.2 j
  unfold reducedCost
  omega

theorem scaled_weak_duality (L : LP I J) (z : I → Int) (p : Int) (y : J → Int) (q : Int)
    (hp : Primal L z p) (hd : Dual L y q) :
    dot L.rows L.b y * p ≤ dot L.cols z L.c * q := by
  have g := scaled_gap L z p y q hp
  have n : 0 ≤ dot L.cols z (reducedCost L y q) :=
    sNonneg L.cols _ (product_nonneg L z p y q hp hd)
  omega

theorem zero_gap_iff (L : LP I J) (z : I → Int) (p : Int) (y : J → Int) (q : Int)
    (hp : Primal L z p) (hd : Dual L y q) :
    dot L.cols z L.c * q = dot L.rows L.b y * p ↔
      ∀ j ∈ L.cols, z j * reducedCost L y q j = 0 := by
  have g := scaled_gap L z p y q hp
  have h := sZeroIff L.cols _ (product_nonneg L z p y q hp hd)
  constructor
  · intro tight
    apply h.mp
    change dot L.cols z (reducedCost L y q) = 0
    omega
  · intro hz
    have v : dot L.cols z (reducedCost L y q) = 0 := h.mpr hz
    omega

theorem cross_trans {a b c s t u : Int} (hs : 0 ≤ s) (ht : 0 < t) (hu : 0 ≤ u)
    (h : a*t ≤ b*s) (k : b*u ≤ c*t) : a*u ≤ c*s := by
  have v : (a*u)*t ≤ (c*s)*t := calc
    (a*u)*t = (a*t)*u := by ac_rfl
    _ ≤ (b*s)*u := Int.mul_le_mul_of_nonneg_right h hu
    _ = (b*u)*s := by ac_rfl
    _ ≤ (c*t)*s := Int.mul_le_mul_of_nonneg_right k hs
    _ = (c*s)*t := by ac_rfl
  exact Int.le_of_mul_le_mul_right v ht

theorem zero_gap_optimal (L : LP I J) (z : I → Int) (p : Int) (y : J → Int) (q : Int)
    (hp : Primal L z p) (hd : Dual L y q)
    (tight : dot L.cols z L.c * q = dot L.rows L.b y * p) :
    (∀ w t, Primal L w t → dot L.cols z L.c * t ≤ dot L.cols w L.c * p) ∧
    (∀ v t, Dual L v t → dot L.rows L.b v * q ≤ dot L.rows L.b y * t) := by
  have le : dot L.cols z L.c * q ≤ dot L.rows L.b y * p := by omega
  constructor
  · intro w t hw
    exact cross_trans (Int.le_of_lt hp.1) hd.1 (Int.le_of_lt hw.1) le
      (scaled_weak_duality L w t y q hw hd)
  · intro v t hv
    exact cross_trans (Int.le_of_lt hv.1) hp.1 (Int.le_of_lt hd.1)
      (scaled_weak_duality L z p v t hp hv) le

#print axioms adjoint
#print axioms dot_scale
#print axioms dual_slack_iff
#print axioms scaled_gap
#print axioms product_nonneg
#print axioms scaled_weak_duality
#print axioms zero_gap_iff
#print axioms cross_trans
#print axioms zero_gap_optimal

/- Positive mass is a lattice valuation. The composition inequality uses
   subadditivity and contraction, not a set-function minimization theorem. -/

theorem mass_lattice (xs : List I) (f g : I → Int) :
    pm xs (fun i => min (f i) (g i)) + pm xs (fun i => max (f i) (g i)) =
      pm xs f + pm xs g := by
  calc
    _ = tot xs (fun i => pos (min (f i) (g i)) + pos (max (f i) (g i))) :=
      (sAdd xs _ _).symm
    _ = tot xs (fun i => pos (f i) + pos (g i)) := sCongr xs (fun i => by
      by_cases h : f i ≤ g i
      · rw [Int.min_eq_left h, Int.max_eq_right h]
      · have k : g i ≤ f i := by omega
        rw [Int.min_eq_right k, Int.max_eq_left k, Int.add_comm])
    _ = _ := sAdd xs _ _

theorem mass_add_scaled (xs : List I) (f g : I → Int) (s : Int) (hs : 0 ≤ s) :
    pm xs (fun i => f i + g i * s) ≤ pm xs f + pm xs g * s := by
  calc
    _ ≤ tot xs (fun i => pos (f i) + pos (g i) * s) :=
      sMono xs _ _ (fun i => Int.max_le.mpr
        ⟨Int.add_le_add (Int.le_max_left ..)
            (Int.mul_le_mul_of_nonneg_right (Int.le_max_left ..) hs),
         Int.add_nonneg (Int.le_max_right ..) (Int.mul_nonneg (Int.le_max_right ..) hs)⟩)
    _ = _ := by rw [sAdd, sR]; rfl

theorem push_mass (xs : List I) (ys : List J) (x : I → Int) (a : I → J → Int)
    (s : Int) (row : ∀ i, tot ys (a i) = s) :
    tot ys (push xs x a) = tot xs x * s := by
  calc
    _ = tot xs (fun i => tot ys (fun j => x i * a i j)) :=
      (sSwap xs ys (fun i j => x i * a i j)).symm
    _ = tot xs (fun i => x i * s) := sCongr xs (fun i => by rw [sL, row i])
    _ = _ := sR xs x s

theorem push_contract (xs : List I) (ys : List J) (x : I → Int) (a : I → J → Int)
    (s : Int) (ha : ∀ i j, 0 ≤ a i j) (row : ∀ i, tot ys (a i) = s) :
    pm ys (push xs x a) ≤ pm xs x * s := by
  let u := fun i => pos (x i)
  have up (j : J) : push xs x a j ≤ push xs u a j :=
    sMono xs _ _ (fun i => Int.mul_le_mul_of_nonneg_right (Int.le_max_left ..) (ha i j))
  have nn (j : J) : 0 ≤ push xs u a j :=
    sNonneg xs _ (fun i => Int.mul_nonneg (Int.le_max_right ..) (ha i j))
  calc
    _ ≤ tot ys (push xs u a) := sMono ys _ _ (fun j => Int.max_le.mpr ⟨up j, nn j⟩)
    _ = _ := push_mass xs ys u a s row

def composeK (ys : List J) (a : I → J → Int) (b : J → K → Int) (i : I) (k : K) :=
  push ys (a i) b k

def residual (xs : List I) (x : I → Int) (a : I → J → Int) (y : J → Int)
    (s : Int) (j : J) := push xs x a j - y j * s

theorem push_comp (xs : List I) (ys : List J) (x : I → Int)
    (a : I → J → Int) (b : J → K → Int) (k : K) :
    push xs x (composeK ys a b) k = push ys (push xs x a) b k :=
  (adjoint xs ys x a (fun j => b j k)).symm

theorem residual_comp (xs : List I) (ys : List J) (x : I → Int) (y : J → Int) (z : K → Int)
    (a : I → J → Int) (b : J → K → Int) (s t : Int) (k : K) :
    residual xs x (composeK ys a b) z (s*t) k =
      push ys (residual xs x a y s) b k + residual ys y b z t k * s := by
  have lin : push ys (residual xs x a y s) b k =
      push ys (push xs x a) b k - push ys y b k * s := by
    calc
      _ = tot ys (fun j => push xs x a j * b j k - (y j * b j k) * s) := by
        apply sCongr
        intro j
        change (push xs x a j - y j * s) * b j k =
          push xs x a j * b j k - (y j * b j k) * s
        rw [Int.sub_mul]
        have e : (y j * s) * b j k = (y j * b j k) * s := by ac_rfl
        rw [e]
      _ = _ := by simp only [sSub, sR, push, dot]
  change push xs x (composeK ys a b) k - z k * (s*t) =
    push ys (residual xs x a y s) b k + (push ys y b k - z k * t) * s
  rw [push_comp, lin, Int.sub_mul]
  have e : z k * (s*t) = (z k * t) * s := by ac_rfl
  rw [e]
  omega

theorem kernel_composition (xs : List I) (ys : List J) (ks : List K)
    (x : I → Int) (y : J → Int) (z : K → Int) (a : I → J → Int) (b : J → K → Int)
    (s t e₁ e₂ : Int) (hs : 0 < s) (ht : 0 < t)
    (ha : ∀ i j, 0 ≤ a i j) (ra : ∀ i, tot ys (a i) = s)
    (hb : ∀ j k, 0 ≤ b j k) (rb : ∀ j, tot ks (b j) = t)
    (h₁ : pm ys (residual xs x a y s) ≤ e₁) (h₂ : pm ks (residual ys y b z t) ≤ e₂) :
    (∀ i k, 0 ≤ composeK ys a b i k) ∧
    (∀ i, tot ks (composeK ys a b i) = s*t) ∧
    pm ks (residual xs x (composeK ys a b) z (s*t)) ≤ e₁*t + e₂*s := by
  refine ⟨fun i k => sNonneg ys _ (fun j => Int.mul_nonneg (ha i j) (hb j k)), ?_, ?_⟩
  · intro i
    change tot ks (push ys (a i) b) = s*t
    rw [push_mass ys ks (a i) b t rb, ra i]
  · let u := residual xs x a y s
    let v := residual ys y b z t
    calc
      _ = pm ks (fun k => push ys u b k + v k * s) :=
        sCongr ks (fun k => congrArg pos (residual_comp xs ys x y z a b s t k))
      _ ≤ pm ks (push ys u b) + pm ks v * s :=
        mass_add_scaled ks _ _ s (Int.le_of_lt hs)
      _ ≤ e₁*t + e₂*s := Int.add_le_add
        (Int.le_trans (push_contract ys ks u b t hb rb)
          (Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt ht)))
        (Int.mul_le_mul_of_nonneg_right h₂ (Int.le_of_lt hs))

-- Change the two input allowances to the same error units.
theorem common_unit_bound {ec n₁ n₂ e₁ e₂ s t : Int} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : ec ≤ n₁*t + n₂*s) (h₁ : n₁ ≤ e₁*s) (h₂ : n₂ ≤ e₂*t) :
    ec ≤ (e₁+e₂)*(s*t) := by
  calc
    ec ≤ n₁*t + n₂*s := h
    _ ≤ (e₁*s)*t + (e₂*t)*s :=
      Int.add_le_add (Int.mul_le_mul_of_nonneg_right h₁ ht) (Int.mul_le_mul_of_nonneg_right h₂ hs)
    _ = _ := by rw [Int.add_mul]; ac_rfl

#print axioms mass_lattice
#print axioms mass_add_scaled
#print axioms push_mass
#print axioms push_contract
#print axioms push_comp
#print axioms residual_comp
#print axioms kernel_composition
#print axioms common_unit_bound

def charge [DecidableEq V] (active : I → Bool) (w : I → Int) (l r : I → V) (i : I) :=
  if active i = true ∧ l i ≠ r i then w i else 0

theorem weighted_indicator_pos [DecidableEq V] (xs : List I) (active : I → Bool)
    (w : I → Int) (l r : I → V) (hw : ∀ i, 0 ≤ w i) :
    0 < tot xs (charge active w l r) ↔
      ∃ i ∈ xs, active i = true ∧ w i ≠ 0 ∧ l i ≠ r i := by
  have nn (i : I) : 0 ≤ charge active w l r i := by
    unfold charge
    split
    · exact hw i
    · exact Int.le_refl 0
  have point (i : I) : 0 < charge active w l r i ↔
      active i = true ∧ w i ≠ 0 ∧ l i ≠ r i := by
    by_cases h : active i = true ∧ l i ≠ r i
    · rw [charge, if_pos h]
      have k := hw i
      constructor
      · intro p; exact ⟨h.1, by omega, h.2⟩
      · intro p; have nz := p.2.1; omega
    · rw [charge, if_neg h]
      constructor
      · intro p; omega
      · intro p; exact False.elim (h ⟨p.1, p.2.2⟩)
  constructor
  · intro h
    obtain ⟨i, hi, hp⟩ := (sPos xs _ nn).mp h
    exact ⟨i, hi, (point i).mp hp⟩
  · intro h
    obtain ⟨i, hi, hp⟩ := h
    exact (sPos xs _ nn).mpr ⟨i, hi, (point i).mpr hp⟩

#print axioms weighted_indicator_pos

end DeficiencyRecoveryNotes
