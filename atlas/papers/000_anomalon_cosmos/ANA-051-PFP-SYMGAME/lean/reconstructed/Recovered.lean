/-!
# ANA-051 Slice C: Recovered mathematics not in the 164-theorem kernel
AuthorityEffect: None. Lean core only (no imports), exact Int/Nat/Bool.
Every section header cites its source declarations. DRAFT-commented source
proofs activated here are marked ACTIVATED-DRAFT: they were inactive in the
source and are only now kernel-checked. Nothing here duplicates a kernel
theorem by statement; reuse candidates for Aleph `fm/` are noted in REPORT_C.md.
-/
namespace Ana051.Recovered

/-! ## 1. Capstones Q21-Q23
Source: Supplement.B1.SymbolGameCapstones (Supplement.lean:740-1585):
pigeonhole_noDup, binary_signature_capacity, graph_weak_duality,
cycle_lower_bound, hornFaces/boundarySimplex. ACTIVATED-DRAFT:
cycleDiff_optPot, cycleCost_optPot, optDual_mul_eq, cycle_strong_duality,
coeff_scaleChain, coeff_consChain_*, coeff_boundary_*,
boundary_boundary_simplex_zero, boundary_boundary_zero (all `-- DRAFT |`
in source). Q21 fixture + RatVal triangle checks omitted (see REPORT_C). -/
namespace Capstones
/-! ## 1. Shared Order, Exact Integer, and Pigeonhole Lemmas -/

inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

def eraseFirst [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseFirst x ys

theorem eraseFirst_length [DecidableEq α] (x : α) (ys : List α) (h : x ∈ ys) :
    (eraseFirst x ys).length + 1 = ys.length := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    simp only [eraseFirst]
    by_cases hyx : y = x
    · rw [if_pos hyx]
      rfl
    · rw [if_neg hyx]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hyx
      · have hlen := ih hmem
        simp only [List.length_cons]
        omega

theorem mem_eraseFirst_of_ne [DecidableEq α] {x y : α} {ys : List α}
    (hne : y ≠ x) (hmem : y ∈ ys) : y ∈ eraseFirst x ys := by
  induction ys with
  | nil => cases hmem
  | cons z zs ih =>
    simp only [eraseFirst]
    by_cases hzx : z = x
    · rw [if_pos hzx]
      rcases List.mem_cons.mp hmem with rfl | hz
      · exact absurd hzx hne
      · exact hz
    · rw [if_neg hzx]
      rcases List.mem_cons.mp hmem with rfl | hz
      · exact List.Mem.head _
      · exact List.Mem.tail _ (ih hz)

/-  Finite Pigeonhole Principle: any duplicate-free list drawn from `ys`
    has length at most `ys.length`. -/
theorem pigeonhole_noDup [DecidableEq α] (xs ys : List α)
    (hnd : NoDup xs) (hsub : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction hnd generalizing ys with
  | nil => exact Nat.zero_le _
  | @cons x xs hnotin _ ih =>
    have hx : x ∈ ys := hsub x (List.Mem.head _)
    have hsub' : ∀ y, y ∈ xs → y ∈ eraseFirst x ys := by
      intro y hy
      have hne : y ≠ x := fun heq => hnotin (heq ▸ hy)
      exact mem_eraseFirst_of_ne hne (hsub y (List.Mem.tail _ hy))
    have hle := ih (eraseFirst x ys) hsub'
    have hlen := eraseFirst_length x ys hx
    simp only [List.length_cons]
    omega

def absInt (x : Int) : Int :=
  if x < 0 then -x else x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  unfold absInt; split <;> omega

theorem absInt_zero : absInt 0 = 0 := rfl

theorem absInt_add_le (x y : Int) : absInt (x + y) ≤ absInt x + absInt y := by
  unfold absInt; split <;> split <;> split <;> omega

theorem mul_le_mul_of_nonneg_right' {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) hc
  rw [Int.sub_mul] at h
  omega

theorem mul_le_mul_of_nonneg_left' {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := Int.mul_nonneg hc (by omega)
  rw [Int.mul_sub] at h
  omega

theorem mul_le_abs_mul_abs (a b : Int) : a * b ≤ absInt a * absInt b := by
  unfold absInt
  split
  · split
    · rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      exact Int.le_refl _
    · exact mul_le_mul_of_nonneg_right' (by omega) (by omega)
  · split
    · exact mul_le_mul_of_nonneg_left' (by omega) (by omega)
    · exact Int.le_refl _

/-! ## 2. Capstone Q21: Tied Minimum Separators and 2^k Binary Capacity -/

def binaryProfiles : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let prev := binaryProfiles k
    prev.map (false :: ·) ++ prev.map (true :: ·)

theorem binaryProfiles_length (k : Nat) : (binaryProfiles k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [binaryProfiles, ih, Nat.pow_succ]
    omega

theorem mem_binaryProfiles (k : Nat) (sig : List Bool) (hlen : sig.length = k) :
    sig ∈ binaryProfiles k := by
  induction k generalizing sig with
  | zero =>
    cases sig with
    | nil => exact List.Mem.head _
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases sig with
    | nil => simp at hlen
    | cons b bs =>
      have hbs : bs.length = k := by simpa using hlen
      have hmem : bs ∈ binaryProfiles k := ih bs hbs
      simp only [binaryProfiles]
      cases b with
      | false =>
        exact List.mem_append_left _ (List.mem_map_of_mem (f := (false :: ·)) hmem)
      | true =>
        exact List.mem_append_right _ (List.mem_map_of_mem (f := (true :: ·)) hmem)

/-  Capacity bound (Q21): any duplicate-free list of length-`k` binary profiles
    has at most `2^k` marks. -/
theorem binary_signature_capacity (k : Nat) (sigs : List (List Bool))
    (hnd : NoDup sigs) (hlen : ∀ s, s ∈ sigs → s.length = k) :
    sigs.length ≤ 2 ^ k := by
  have hle := pigeonhole_noDup sigs (binaryProfiles k) hnd
    (fun s hs => mem_binaryProfiles k s (hlen s hs))
  rwa [binaryProfiles_length] at hle

/-  Five marks cannot receive five distinct 2-bit observation profiles (Q21). -/
theorem five_marks_cannot_have_distinct_two_bit_profiles
    (sigs : List (List Bool)) (h5 : sigs.length = 5)
    (hlen : ∀ s, s ∈ sigs → s.length = 2) : ¬ NoDup sigs := by
  intro hnd
  have hcap := binary_signature_capacity 2 sigs hnd hlen
  omega

/-  Q21 declared observation matrix on carrier `[a, b, c, d]`. -/
/-! ## 3. Capstone Q22: Exact Primal-Dual Graph & Cycle Theorems -/

/-! ### 3a. General Finite-Graph Weak Duality (Exact Common-Denominator Arithmetic) -/

structure DirectedEdge where
  src : Nat
  dst : Nat
  report : Int
  weight : Int
  deriving DecidableEq, Repr

def vertexDiv (flows : List (DirectedEdge × Int)) (v : Nat) : Int :=
  match flows with
  | [] => 0
  | (e, lam) :: rest =>
    (if e.dst = v then lam else 0) - (if e.src = v then lam else 0) + vertexDiv rest v

def dotReport (flows : List (DirectedEdge × Int)) : Int :=
  match flows with
  | [] => 0
  | (e, lam) :: rest => lam * e.report + dotReport rest

def dotDiff (flows : List (DirectedEdge × Int)) (f : Nat → Int) : Int :=
  match flows with
  | [] => 0
  | (e, lam) :: rest => lam * (f e.dst - f e.src) + dotDiff rest f

def dotResidual (flows : List (DirectedEdge × Int)) (f : Nat → Int) : Int :=
  match flows with
  | [] => 0
  | (e, lam) :: rest => lam * (e.report - (f e.dst - f e.src)) + dotResidual rest f

def costFlows (flows : List (DirectedEdge × Int)) (f : Nat → Int) : Int :=
  match flows with
  | [] => 0
  | (e, _) :: rest => e.weight * absInt (e.report - (f e.dst - f e.src)) + costFlows rest f

def sumOver (verts : List Nat) (g : Nat → Int) : Int :=
  match verts with
  | [] => 0
  | v :: vs => g v + sumOver vs g

theorem sumOver_congr (verts : List Nat) (g h : Nat → Int) (heq : ∀ v, v ∈ verts → g v = h v) :
    sumOver verts g = sumOver verts h := by
  induction verts with
  | nil => rfl
  | cons v vs ih =>
    simp only [sumOver]
    rw [heq v (List.Mem.head _), ih (fun u hu => heq u (List.Mem.tail _ hu))]

theorem sumOver_add (verts : List Nat) (g h : Nat → Int) :
    sumOver verts (fun v => g v + h v) = sumOver verts g + sumOver verts h := by
  induction verts with
  | nil => rfl
  | cons v vs ih => simp only [sumOver, ih]; omega

theorem sumOver_sub (verts : List Nat) (g h : Nat → Int) :
    sumOver verts (fun v => g v - h v) = sumOver verts g - sumOver verts h := by
  induction verts with
  | nil => rfl
  | cons v vs ih => simp only [sumOver, ih]; omega

theorem sumOver_zero (verts : List Nat) : sumOver verts (fun _ => 0) = 0 := by
  induction verts with
  | nil => rfl
  | cons v vs ih => simp only [sumOver, ih]; omega

theorem sumOver_ite_not_mem (verts : List Nat) (u : Nat) (k : Int) (f : Nat → Int)
    (hnotin : u ∉ verts) :
    sumOver verts (fun v => (if u = v then k else 0) * f v) = 0 := by
  induction verts with
  | nil => rfl
  | cons v vs ih =>
    have huv : u ≠ v := fun h => hnotin (h ▸ List.Mem.head _)
    have hrest : u ∉ vs := fun h => hnotin (List.Mem.tail _ h)
    simp only [sumOver]
    rw [if_neg huv, Int.zero_mul, ih hrest]
    omega

theorem sumOver_ite_eq (verts : List Nat) (u : Nat) (k : Int) (f : Nat → Int)
    (hnd : NoDup verts) (hmem : u ∈ verts) :
    sumOver verts (fun v => (if u = v then k else 0) * f v) = k * f u := by
  induction hnd with
  | nil => cases hmem
  | @cons v vs hnotin _ ih =>
    simp only [sumOver]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, sumOver_ite_not_mem vs u k f hnotin]
      omega
    · rw [if_neg huv, Int.zero_mul]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact absurd rfl huv
      · rw [ih hmem']
        omega

/-  Integration by parts on any finite directed graph:
    `λ · df = ∑_v div(λ, v) · f(v)`. -/
theorem dotDiff_eq_sumOver_div (verts : List Nat) (flows : List (DirectedEdge × Int))
    (f : Nat → Int) (hnd : NoDup verts)
    (hend : ∀ p, p ∈ flows → p.1.src ∈ verts ∧ p.1.dst ∈ verts) :
    dotDiff flows f = sumOver verts (fun v => vertexDiv flows v * f v) := by
  induction flows with
  | nil =>
    simp only [dotDiff, vertexDiv, Int.zero_mul]
    exact (sumOver_zero verts).symm
  | cons head rest ih =>
    rcases head with ⟨e, lam⟩
    have hhead := hend (e, lam) (List.Mem.head _)
    have hrest : ∀ p, p ∈ rest → p.1.src ∈ verts ∧ p.1.dst ∈ verts :=
      fun p hp => hend p (List.Mem.tail _ hp)
    have hsplit : ∀ v,
        vertexDiv ((e, lam) :: rest) v * f v =
        ((if e.dst = v then lam else 0) * f v - (if e.src = v then lam else 0) * f v) +
        vertexDiv rest v * f v := by
      intro v
      simp only [vertexDiv, Int.add_mul, Int.sub_mul]
    rw [sumOver_congr verts _ _ (fun v _ => hsplit v), sumOver_add, sumOver_sub,
        sumOver_ite_eq verts e.dst lam f hnd hhead.2,
        sumOver_ite_eq verts e.src lam f hnd hhead.1,
        ← ih hrest]
    simp only [dotDiff, Int.mul_sub]

theorem dotReport_eq_dotResidual_add_dotDiff (flows : List (DirectedEdge × Int)) (f : Nat → Int) :
    dotReport flows = dotResidual flows f + dotDiff flows f := by
  induction flows with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨e, lam⟩
    simp only [dotReport, dotResidual, dotDiff, ih]
    have hterm : lam * e.report = lam * (e.report - (f e.dst - f e.src)) + lam * (f e.dst - f e.src) := by
      rw [← Int.mul_add]
      congr 1
      omega
    omega

theorem dotResidual_le_costFlows (flows : List (DirectedEdge × Int)) (f : Nat → Int)
    (hcap : ∀ p, p ∈ flows → absInt p.2 ≤ p.1.weight) :
    dotResidual flows f ≤ costFlows flows f := by
  induction flows with
  | nil => exact Int.le_refl _
  | cons head rest ih =>
    rcases head with ⟨e, lam⟩
    have h1 : absInt lam ≤ e.weight := hcap (e, lam) (List.Mem.head _)
    have h2 : dotResidual rest f ≤ costFlows rest f :=
      ih (fun p hp => hcap p (List.Mem.tail _ hp))
    have hterm1 : lam * (e.report - (f e.dst - f e.src)) ≤
                  absInt lam * absInt (e.report - (f e.dst - f e.src)) :=
      mul_le_abs_mul_abs lam (e.report - (f e.dst - f e.src))
    have hterm2 : absInt lam * absInt (e.report - (f e.dst - f e.src)) ≤
                  e.weight * absInt (e.report - (f e.dst - f e.src)) :=
      mul_le_mul_of_nonneg_right' h1 (absInt_nonneg _)
    simp only [dotResidual, costFlows]
    omega

/-  Weak duality (Q22) on any finite directed graph: every zero-divergence,
    capacity-feasible circulation lower-bounds `C(f)` for every potential `f`. -/
theorem graph_weak_duality (verts : List Nat) (flows : List (DirectedEdge × Int))
    (f : Nat → Int) (hnd : NoDup verts)
    (hend : ∀ p, p ∈ flows → p.1.src ∈ verts ∧ p.1.dst ∈ verts)
    (hdiv : ∀ v, v ∈ verts → vertexDiv flows v = 0)
    (hcap : ∀ p, p ∈ flows → absInt p.2 ≤ p.1.weight) :
    dotReport flows ≤ costFlows flows f := by
  have hzero : dotDiff flows f = 0 := by
    rw [dotDiff_eq_sumOver_div verts flows f hnd hend]
    rw [sumOver_congr verts _ (fun _ => 0) (fun v hv => by rw [hdiv v hv, Int.zero_mul])]
    exact sumOver_zero verts
  rw [dotReport_eq_dotResidual_add_dotDiff flows f, hzero]
  have hle := dotResidual_le_costFlows flows f hcap
  omega

/-! ### 3b. Strong Duality on Any Single Oriented `n`-Cycle (`n ≥ 1`) -/

def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, g => sumN k g + g k

theorem sumN_congr (k : Nat) (f g : Nat → Int) (h : ∀ i, i < k → f i = g i) :
    sumN k f = sumN k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumN_sub (k : Nat) (f g : Nat → Int) :
    sumN k (fun i => f i - g i) = sumN k f - sumN k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumN, ih]; omega

theorem sumN_mul_left (k : Nat) (a : Int) (f : Nat → Int) :
    sumN k (fun i => a * f i) = a * sumN k f := by
  induction k with
  | zero => simp [sumN]
  | succ k ih => simp only [sumN, ih, Int.mul_add]

theorem sumN_le (k : Nat) (f g : Nat → Int) (h : ∀ i, i < k → f i ≤ g i) :
    sumN k f ≤ sumN k g := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    simp only [sumN]
    omega

theorem absInt_sumN_le (k : Nat) (f : Nat → Int) :
    absInt (sumN k f) ≤ sumN k (fun i => absInt (f i)) := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    simp only [sumN]
    have h := absInt_add_le (sumN k f) (f k)
    omega

theorem sumN_single (k idx : Nat) (val : Int) :
    sumN k (fun i => if i = idx then val else 0) = if idx < k then val else 0 := by
  induction k with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN, ih]
    by_cases h1 : k = idx
    · subst h1
      have hlt1 : ¬ (k < k) := by omega
      have hlt2 : k < k + 1 := by omega
      rw [if_pos rfl, if_neg hlt1, if_pos hlt2]
      omega
    · have h2 : idx < k ↔ idx < k + 1 := by omega
      rw [if_neg h1]
      by_cases hlt : idx < k
      · rw [if_pos hlt, if_pos (h2.mp hlt)]; omega
      · rw [if_neg hlt, if_neg (fun h => hlt (h2.mpr h))]; omega

/-  Edge `i` on the oriented `n`-cycle connects vertex `i` to `(i + 1) mod n`. -/
def cycleDiff (n : Nat) (f : Nat → Int) (i : Nat) : Int :=
  if i + 1 < n then f (i + 1) - f i else f 0 - f i

def cycleResidual (n : Nat) (c f : Nat → Int) (i : Nat) : Int :=
  c i - cycleDiff n f i

def cycleCost (n : Nat) (w c f : Nat → Int) : Int :=
  sumN n (fun i => w i * absInt (cycleResidual n c f i))

theorem sumN_cycleDiff_prefix (n k : Nat) (f : Nat → Int) (hk : k < n) :
    sumN k (cycleDiff n f) = f k - f 0 := by
  induction k with
  | zero => simp [sumN]
  | succ k ih =>
    have hlt : k + 1 < n := hk
    have hprev := ih (by omega)
    simp only [sumN, hprev, cycleDiff]
    rw [if_pos hlt]
    omega

/-  Edge differences telescope to 0 around any oriented cycle of length `n ≥ 1`. -/
theorem sumN_cycleDiff_zero (n : Nat) (hn : 0 < n) (f : Nat → Int) :
    sumN n (cycleDiff n f) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have hpre := sumN_cycleDiff_prefix (m + 1) m f (by omega)
    simp only [sumN, hpre, cycleDiff]
    have hnot : ¬ (m + 1 < m + 1) := by omega
    rw [if_neg hnot]
    omega

/-  Cycle lower bound: every potential `f` obeys `C(f) ≥ m · |H|`. -/
theorem cycle_lower_bound (n : Nat) (hn : 0 < n) (w c f : Nat → Int) (m : Int)
    (hm : 0 ≤ m) (hmin : ∀ i, i < n → m ≤ w i) :
    m * absInt (sumN n c) ≤ cycleCost n w c f := by
  have hres_sum : sumN n (cycleResidual n c f) = sumN n c := by
    unfold cycleResidual
    rw [sumN_sub, sumN_cycleDiff_zero n hn f]
    omega
  have habs : absInt (sumN n c) ≤ sumN n (fun i => absInt (cycleResidual n c f i)) := by
    rw [← hres_sum]
    exact absInt_sumN_le n (cycleResidual n c f)
  have h1 : m * absInt (sumN n c) ≤
            sumN n (fun i => m * absInt (cycleResidual n c f i)) := by
    rw [sumN_mul_left]
    exact mul_le_mul_of_nonneg_left' habs hm
  have h2 : sumN n (fun i => m * absInt (cycleResidual n c f i)) ≤ cycleCost n w c f := by
    unfold cycleCost
    exact sumN_le n _ _ (fun i hi => mul_le_mul_of_nonneg_right' (hmin i hi) (absInt_nonneg _))
  omega

/-  Optimal primal potential: put all residual `H = sumN n c` on a least-weight
    edge `eStar` and integrate the zero-sum differences around the cycle. -/
def optTargetDiff (n eStar : Nat) (c : Nat → Int) (i : Nat) : Int :=
  c i - (if i = eStar then sumN n c else 0)

def optPot (n eStar : Nat) (c : Nat → Int) (k : Nat) : Int :=
  sumN k (optTargetDiff n eStar c)

theorem sumN_optTargetDiff_zero (n eStar : Nat) (he : eStar < n) (c : Nat → Int) :
    sumN n (optTargetDiff n eStar c) = 0 := by
  unfold optTargetDiff
  rw [sumN_sub, sumN_single, if_pos he]
  omega

theorem cycleDiff_optPot (n eStar : Nat) (he : eStar < n) (c : Nat → Int)
    (i : Nat) (hi : i < n) :
    cycleDiff n (optPot n eStar c) i = optTargetDiff n eStar c i := by
  unfold cycleDiff
  have hstep : optPot n eStar c (i + 1) =
      optPot n eStar c i + optTargetDiff n eStar c i := rfl
  by_cases hnext : i + 1 < n
  · rw [if_pos hnext, hstep]; omega
  · rw [if_neg hnext]
    have hni : i + 1 = n := by omega
    have htot := sumN_optTargetDiff_zero n eStar he c
    have hpot0 : optPot n eStar c 0 = 0 := rfl
    have hpotn : optPot n eStar c n = 0 := htot
    have hpot1 : optPot n eStar c (i + 1) = 0 := by rw [hni]; exact hpotn
    omega

theorem cycleCost_optPot (n eStar : Nat) (he : eStar < n) (w c : Nat → Int) :
    cycleCost n w c (optPot n eStar c) = w eStar * absInt (sumN n c) := by
  unfold cycleCost
  have hterm : ∀ i, i < n →
      w i * absInt (cycleResidual n c (optPot n eStar c) i) =
      if i = eStar then w eStar * absInt (sumN n c) else 0 := by
    intro i hi
    unfold cycleResidual
    rw [cycleDiff_optPot n eStar he c i hi]
    unfold optTargetDiff
    by_cases hie : i = eStar
    · subst hie
      rw [if_pos rfl, if_pos rfl]
      congr 2
      omega
    · rw [if_neg hie, if_neg hie]
      have hz : c i - (c i - 0) = 0 := by omega
      rw [hz, absInt_zero, Int.mul_zero]
  rw [sumN_congr n _ _ hterm, sumN_single, if_pos he]

/-  Optimal constant circulation `λ* = m · sign(H)` covering `H > 0`, `H < 0`, `H = 0`. -/
def optDual (m H : Int) : Int :=
  if 0 < H then m else if H < 0 then -m else 0

theorem optDual_abs_le (m H : Int) (hm : 0 ≤ m) : absInt (optDual m H) ≤ m := by
  unfold optDual absInt
  split
  · split <;> omega
  · split
    · split <;> omega
    · split <;> omega

theorem optDual_mul_eq (m H : Int) : optDual m H * H = m * absInt H := by
  unfold optDual absInt
  by_cases h1 : 0 < H
  · rw [if_pos h1, if_neg (by omega : ¬ H < 0)]
  · by_cases h2 : H < 0
    · rw [if_neg h1, if_pos h2, if_pos h2]
      have : -m * H = m * -H := by rw [Int.neg_mul, Int.mul_neg]
      exact this
    · have hzero : H = 0 := by omega
      subst hzero; simp

/-  Exact strong duality on any single oriented `n`-cycle (`n ≥ 1`, Q22):
    primal cost `C(f*)` equals dual objective `λ* · c` equals `m · |H|`,
    and every potential `f` obeys `C(f) ≥ m · |H|`. -/
theorem cycle_strong_duality (n eStar : Nat) (he : eStar < n)
    (w c : Nat → Int) (m : Int)
    (hm : 0 ≤ m) (hmin : ∀ i, i < n → m ≤ w i) (hach : w eStar = m) :
    let H := sumN n c
    let fStar := optPot n eStar c
    let lamStar := optDual m H
    (∀ f, m * absInt H ≤ cycleCost n w c f) ∧
    cycleCost n w c fStar = m * absInt H ∧
    (∀ i, i < n → absInt lamStar ≤ w i) ∧
    sumN n (fun i => lamStar * c i) = m * absInt H := by
  have hn : 0 < n := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    exact cycle_lower_bound n hn w c f m hm hmin
  · rw [cycleCost_optPot n eStar he w c, hach]
  · intro i hi
    have h1 := optDual_abs_le m (sumN n c) hm
    have h2 := hmin i hi
    omega
  · rw [sumN_mul_left]
    exact optDual_mul_eq m (sumN n c)

/-! ## 4. Capstone Q23: Ordered Simplices, Horns, and Boundary ∂² = 0 -/

abbrev Simplex (α : Type) := List α
abbrev Chain (α : Type) := List (Int × Simplex α)

def deleteAt : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: deleteAt n xs

/-  Codimension-1 faces of `target` omitting the face opposite `omitIdx`. -/
def hornFaces (target : Simplex α) (omitIdx : Nat) : List (Simplex α) :=
  ((List.range target.length).filter (fun i => i != omitIdx)).map (fun i => deleteAt i target)

def omittedFace (target : Simplex α) (omitIdx : Nat) : Simplex α :=
  deleteAt omitIdx target

def coeff [DecidableEq α] (ch : Chain α) (s : Simplex α) : Int :=
  match ch with
  | [] => 0
  | (k, t) :: rest => (if t = s then k else 0) + coeff rest s

def scaleChain (k : Int) (ch : Chain α) : Chain α :=
  ch.map (fun (c, s) => (k * c, s))

def consChain (x : α) (ch : Chain α) : Chain α :=
  ch.map (fun (c, s) => (c, x :: s))

/-  Recursive alternating vertex-deletion boundary operator:
    `∂[v0, v1, ..., vn] = [v1, ..., vn] - cons_{v0}(∂[v1, ..., vn])`. -/
def boundarySimplex : Simplex α → Chain α
  | [] => []
  | x :: xs => (1, xs) :: scaleChain (-1) (consChain x (boundarySimplex xs))

def boundary : Chain α → Chain α
  | [] => []
  | (k, s) :: rest => scaleChain k (boundarySimplex s) ++ boundary rest

theorem coeff_append [DecidableEq α] (c1 c2 : Chain α) (s : Simplex α) :
    coeff (c1 ++ c2) s = coeff c1 s + coeff c2 s := by
  induction c1 with
  | nil => simp [coeff]
  | cons head rest ih =>
    rcases head with ⟨k, t⟩
    simp only [List.cons_append, coeff, ih]
    omega

theorem coeff_scaleChain [DecidableEq α] (k : Int) (c : Chain α) (s : Simplex α) :
    coeff (scaleChain k c) s = k * coeff c s := by
  induction c with
  | nil => simp [scaleChain, coeff]
  | cons head rest ih =>
    rcases head with ⟨m, t⟩
    show coeff ((k * m, t) :: scaleChain k rest) s = k * coeff ((m, t) :: rest) s
    simp only [coeff, ih, Int.mul_add]
    by_cases hts : t = s
    · rw [if_pos hts, if_pos hts]
    · rw [if_neg hts, if_neg hts, Int.mul_zero]

theorem consChain_append (x : α) (c1 c2 : Chain α) :
    consChain x (c1 ++ c2) = consChain x c1 ++ consChain x c2 := by
  induction c1 with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨m, t⟩
    simp only [List.cons_append, consChain, List.map_cons]
    exact congrArg ((m, x :: t) :: ·) ih

theorem consChain_scaleChain (x : α) (k : Int) (c : Chain α) :
    consChain x (scaleChain k c) = scaleChain k (consChain x c) := by
  induction c with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨m, t⟩
    simp only [consChain, scaleChain, List.map_cons]
    exact congrArg ((k * m, x :: t) :: ·) ih

theorem coeff_consChain_nil [DecidableEq α] (x : α) (c : Chain α) :
    coeff (consChain x c) [] = 0 := by
  induction c with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨m, t⟩
    show coeff ((m, x :: t) :: consChain x rest) [] = 0
    simp only [coeff, ih]
    have hne : x :: t ≠ [] := List.cons_ne_nil x t
    rw [if_neg hne]; omega

theorem coeff_consChain_cons [DecidableEq α] (x y : α) (ys : Simplex α) (c : Chain α) :
    coeff (consChain x c) (y :: ys) = if x = y then coeff c ys else 0 := by
  induction c with
  | nil =>
    simp only [consChain, List.map_nil, coeff]
    split <;> rfl
  | cons head rest ih =>
    rcases head with ⟨m, t⟩
    show coeff ((m, x :: t) :: consChain x rest) (y :: ys) =
      if x = y then coeff ((m, t) :: rest) ys else 0
    by_cases hxy : x = y
    · subst hxy
      simp only [coeff, ih]
      by_cases hty : t = ys
      · subst hty
        rw [if_pos rfl, if_pos rfl]; simp
      · have hne : x :: t ≠ x :: ys := fun h => hty (List.cons.inj h).2
        rw [if_neg hne, if_neg hty]; simp
    · have hne : x :: t ≠ y :: ys := fun h => hxy (List.cons.inj h).1
      simp only [coeff, ih, if_neg hxy, if_neg hne]; omega

theorem coeff_consChain_zero [DecidableEq α] (x : α) (c : Chain α)
    (hz : ∀ t, coeff c t = 0) : ∀ t, coeff (consChain x c) t = 0 := by
  intro t
  cases t with
  | nil => exact coeff_consChain_nil x c
  | cons y ys =>
    rw [coeff_consChain_cons]
    split
    · exact hz ys
    · rfl

theorem coeff_boundary_scaleChain [DecidableEq α] (k : Int) (c : Chain α) (t : Simplex α) :
    coeff (boundary (scaleChain k c)) t = k * coeff (boundary c) t := by
  induction c with
  | nil => simp [scaleChain, boundary, coeff]
  | cons head rest ih =>
    rcases head with ⟨m, s⟩
    show coeff (boundary ((k * m, s) :: scaleChain k rest)) t =
      k * coeff (boundary ((m, s) :: rest)) t
    simp only [boundary]
    rw [coeff_append, coeff_append, coeff_scaleChain, coeff_scaleChain, ih,
      Int.mul_add, Int.mul_assoc]

theorem coeff_boundary_consChain [DecidableEq α] (x : α) (c : Chain α) (t : Simplex α) :
    coeff (boundary (consChain x c)) t = coeff c t - coeff (consChain x (boundary c)) t := by
  induction c with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨k, s⟩
    show coeff (boundary ((k, x :: s) :: consChain x rest)) t =
      coeff ((k, s) :: rest) t - coeff (consChain x (boundary ((k, s) :: rest))) t
    simp only [boundary, boundarySimplex]
    rw [consChain_append, consChain_scaleChain, coeff_append, coeff_append,
        coeff_scaleChain, coeff_scaleChain, ih]
    simp only [coeff]
    rw [coeff_scaleChain, Int.mul_add]
    have hneg : k * (-1 * coeff (consChain x (boundarySimplex s)) t) =
                -(k * coeff (consChain x (boundarySimplex s)) t) := by
      rw [← Int.mul_assoc, Int.mul_neg, Int.mul_one, Int.neg_mul]
    rw [hneg]
    by_cases hst : s = t
    · rw [if_pos hst, if_pos hst, Int.mul_one]
      omega
    · rw [if_neg hst, if_neg hst, Int.mul_zero]
      omega

/-  Fundamental simplicial identity: `∂(∂(s)) = 0` for every ordered simplex `s`
    in any dimension (Q23). -/
theorem boundary_boundary_simplex_zero [DecidableEq α] (s : Simplex α) :
    ∀ t, coeff (boundary (boundarySimplex s)) t = 0 := by
  induction s with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro t
    simp only [boundarySimplex, boundary]
    rw [coeff_append, coeff_scaleChain, coeff_boundary_scaleChain, coeff_boundary_consChain]
    have hzero : coeff (consChain x (boundary (boundarySimplex xs))) t = 0 :=
      coeff_consChain_zero x (boundary (boundarySimplex xs)) ih t
    rw [hzero]
    omega

/-  Linearity extends `∂² = 0` to all formal chains. -/
theorem boundary_boundary_zero [DecidableEq α] (c : Chain α) :
    ∀ t, coeff (boundary (boundary c)) t = 0 := by
  induction c with
  | nil => intro _; rfl
  | cons head rest ih =>
    rcases head with ⟨k, s⟩
    simp only [boundary]
    intro t
    have h_app : ∀ c1 c2 : Chain α, boundary (c1 ++ c2) = boundary c1 ++ boundary c2 := by
      intro c1 c2
      induction c1 with
      | nil => rfl
      | cons h1 r1 ihr =>
        rcases h1 with ⟨m, u⟩
        simp only [List.cons_append, boundary, ihr, List.append_assoc]
    rw [h_app, coeff_append, coeff_boundary_scaleChain,
        boundary_boundary_simplex_zero s t, ih t, Int.mul_zero]
    omega

/-! ### 4b. Explicit Q23 Horns, Tetrahedron Boundary, and K4 Controls -/

-- Inner 2-horn Λ^2_1 of [a, b, c] retains bc, ab and omits ac
example : hornFaces ["a", "b", "c"] 1 = [["b", "c"], ["a", "b"]] := rfl
example : omittedFace ["a", "b", "c"] 1 = ["a", "c"] := rfl

-- 3-horn Λ^3_1 of [a, b, c, d] retains bcd, abd, abc and omits acd
example : hornFaces ["a", "b", "c", "d"] 1 = [["b", "c", "d"], ["a", "b", "d"], ["a", "b", "c"]] := rfl
example : omittedFace ["a", "b", "c", "d"] 1 = ["a", "c", "d"] := rfl

-- Oriented tetrahedron boundary ∂[a, b, c, d] = [b,c,d] - [a,c,d] + [a,b,d] - [a,b,c]
example :
    boundarySimplex ["a", "b", "c", "d"] =
      [(1, ["b", "c", "d"]), (-1, ["a", "c", "d"]), (1, ["a", "b", "d"]), (-1, ["a", "b", "c"])] := rfl

-- Explicit edge-by-edge cancellation on the tetrahedron's double boundary
example :
    ∀ e ∈ [["a", "b"], ["a", "c"], ["a", "d"], ["b", "c"], ["b", "d"], ["c", "d"]],
      coeff (boundary (boundarySimplex ["a", "b", "c", "d"])) e = 0 := by
  intro e _
  exact boundary_boundary_simplex_zero ["a", "b", "c", "d"] e

-- Connected graph cycle rank m - n + 1 for K4 (n = 4, m = 6) is 3
def cycleRank (n m : Nat) : Nat := m - n + 1
example : cycleRank 4 6 = 3 := rfl

-- Zero-defect assignment on the 6 edges of K4 (vertices 0, 1, 2, 3)
def k4ZeroFlows : List (DirectedEdge × Int) :=
  [ (⟨0, 1, 0, 1⟩, 0), (⟨0, 2, 0, 1⟩, 0), (⟨0, 3, 0, 1⟩, 0),
    (⟨1, 2, 0, 1⟩, 0), (⟨1, 3, 0, 1⟩, 0), (⟨2, 3, 0, 1⟩, 0) ]

example : costFlows k4ZeroFlows (fun _ => 0) = 0 := rfl
/-! ### Obstruction certificate optimality (DiscreteCochain port, Int/List form)
Source: repo DiscreteCochainRetractionAndInvolutions.lean
SymbolGame001.Graph.{Phi,weak_duality,Certificate,Certificate.optimal,
phi_zero_iff_exact,zero_cost_exact} (Mathlib/Rat/Finset there; here the
same statements over the B1 Int flow list, so no Mathlib is imported).
Attained minimum: `Phi` is existence of an attaining potential plus a
universal lower bound -- no infimum is manufactured. -/
def Phi (_verts : List Nat) (flows : List (DirectedEdge × Int)) (q : Int) : Prop :=
  (∃ f : Nat → Int, costFlows flows f = q) ∧ ∀ f : Nat → Int, q ≤ costFlows flows f
theorem phi_unique {verts : List Nat} {flows : List (DirectedEdge × Int)} {p q : Int}
    (hp : Phi verts flows p) (hq : Phi verts flows q) : p = q := by
  obtain ⟨⟨f, hf⟩, hpl⟩ := hp; obtain ⟨⟨g, hg⟩, hql⟩ := hq
  have h1 := hpl g; have h2 := hql f; omega
/-- A primal/dual pair with zero gap certifies the attained minimum. -/
structure Certificate (verts : List Nat) (flows : List (DirectedEdge × Int)) where
  primal : Nat → Int
  hnd : NoDup verts
  hend : ∀ p, p ∈ flows → p.1.src ∈ verts ∧ p.1.dst ∈ verts
  hdiv : ∀ v, v ∈ verts → vertexDiv flows v = 0
  hcap : ∀ p, p ∈ flows → absInt p.2 ≤ p.1.weight
  gap_zero : costFlows flows primal = dotReport flows
theorem Certificate.optimal {verts : List Nat} {flows : List (DirectedEdge × Int)}
    (cert : Certificate verts flows) : Phi verts flows (dotReport flows) :=
  ⟨⟨cert.primal, cert.gap_zero⟩, fun f =>
    graph_weak_duality verts flows f cert.hnd cert.hend cert.hdiv cert.hcap⟩
theorem costFlows_nonneg {flows : List (DirectedEdge × Int)} {f : Nat → Int}
    (hw : ∀ p, p ∈ flows → 0 ≤ p.1.weight) : 0 ≤ costFlows flows f := by
  induction flows with
  | nil => simp [costFlows]
  | cons head rest ih =>
    rcases head with ⟨e, lam⟩
    have hwe : (0:Int) ≤ e.weight := hw (e, lam) (List.Mem.head _)
    have ihr := ih (fun p hp => hw p (List.Mem.tail _ hp))
    simp only [costFlows]
    have hterm := Int.mul_nonneg hwe (absInt_nonneg (e.report - (f e.dst - f e.src)))
    omega
/-- Zero cost with strictly positive weights forces every residual to
vanish: attained zero cost iff reports are exact coboundaries on the list. -/
theorem costFlows_eq_zero_iff {flows : List (DirectedEdge × Int)} {f : Nat → Int}
    (hw : ∀ p, p ∈ flows → 0 < p.1.weight) :
    costFlows flows f = 0 ↔ ∀ p, p ∈ flows → p.1.report = f p.1.dst - f p.1.src := by
  induction flows with
  | nil => simp [costFlows]
  | cons head rest ih =>
    rcases head with ⟨e, lam⟩
    have hw' : ∀ p, p ∈ rest → 0 < p.1.weight := fun p hp => hw p (List.Mem.tail _ hp)
    have hwe : 0 < e.weight := hw (e, lam) (List.Mem.head _)
    have hwe' : 0 < (e, lam).fst.weight := hwe
    have ihr := ih hw'
    simp only [costFlows]
    constructor
    · intro h p hp
      have hterm : 0 ≤ e.weight * absInt (e.report - (f e.dst - f e.src)) :=
        Int.mul_nonneg (by omega) (absInt_nonneg _)
      have hrest_nonneg : 0 ≤ costFlows rest f :=
        costFlows_nonneg (fun q hq => by have := hw' q hq; omega)
      have hterm0 : e.weight * absInt (e.report - (f e.dst - f e.src)) = 0 := by omega
      have hrest0 : costFlows rest f = 0 := by omega
      rcases List.mem_cons.mp hp with rfl | hp'
      · show e.report = f e.dst - f e.src
        have habs : absInt (e.report - (f e.dst - f e.src)) = 0 := by
          rcases Int.mul_eq_zero.mp hterm0 with h' | h'
          · omega
          · exact h'
        unfold absInt at habs; split at habs <;> omega
      · exact ihr.mp hrest0 p hp'
    · intro h
      have he : e.report = f e.dst - f e.src := h (e, lam) (List.Mem.head _)
      have hrest := ihr.mpr (fun q hq => h q (List.Mem.tail _ hq))
      have hz : e.report - (f e.dst - f e.src) = 0 := by omega
      rw [hz]; simp [absInt_zero, hrest]
end Capstones
/-! ## 2. AutoP membrane: obstruction, horizon, descent, quotient
Source: Supplement.B3.OmegaEngine.AutoP (Supplement.lean:2133-2753):
project/Indist/World/Cell/Obstruction/Cell.grow/indist_grow,
det_closed_iff_congruence, no_total_interpolator_on_open_fiber,
grow_kills_obstruction, sensor_horizon_preserves_indist/unclosable,
closedAll_implies_path_closed, autoPRun, autoPRun_refusal_not_closed,
countMatches/indistPairs grow_le/grow_lt, findRep_sound/complete,
quotientStep/quotientRun_exact. ACTIVATED-DRAFT: autoPRun_steps_le_fuel.
autoPDescentTrace_* length/descent bounds remain DRAFT in source, NOT
ported. Kernel has no membrane/indistinguishability-descent content. -/
namespace AutoP
def project {X V : Type} (E : List (X → V)) (x : X) : List V :=
  E.map (fun p => p x)

/-  Boundary indistinguishability relation induced by `E`. -/
def Indist {X V : Type} (E : List (X → V)) (x y : X) : Prop :=
  project E x = project E y

theorem indist_cons {X V : Type} (v : X → V) (E : List (X → V)) (x y : X) :
    Indist (v :: E) x y ↔ v x = v y ∧ Indist E x y := by
  constructor
  · intro h
    change v x :: project E x = v y :: project E y at h
    injection h with h1 h2
    exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩
    change v x :: project E x = v y :: project E y
    change project E x = project E y at h2
    rw [h1, h2]

theorem indist_iff_forall {X V : Type} (E : List (X → V)) (x y : X) :
    Indist E x y ↔ ∀ p, p ∈ E → p x = p y := by
  induction E with
  | nil =>
    simp [Indist, project]
  | cons v rest ih =>
    rw [indist_cons, ih]
    constructor
    · intro ⟨hv, hrest⟩ p hp
      rw [List.mem_cons] at hp
      cases hp with
      | inl heq => rw [heq]; exact hv
      | inr hmem => exact hrest p hmem
    · intro hall
      refine ⟨hall v ?_, fun p hp => hall p ?_⟩
      · rw [List.mem_cons]; exact Or.inl rfl
      · rw [List.mem_cons]; exact Or.inr hp

/-  Relational transition world paired with probe admissibility requirements. -/
structure World where
  X     : Type
  R     : Type
  V     : Type
  Trans : R → X → X → Prop
  Req   : (X → V) → Prop

/-  An AutoP Cell: finite active membrane of requirement-admissible probes. -/
structure Cell (W : World) where
  boundary : List (W.X → W.V)
  valid    : ∀ p, p ∈ boundary → W.Req p

def Cell.present {W : World} (C : Cell W) (x : W.X) : List W.V :=
  project C.boundary x

def Cell.indist {W : World} (C : Cell W) (x y : W.X) : Prop :=
  Indist C.boundary x y

def Cell.Reachable {W : World} (C : Cell W) (r : W.R) (x : W.X) (o : List W.V) : Prop :=
  ∃ z, W.Trans r x z ∧ C.present z = o

def Cell.Closed {W : World} (C : Cell W) (r : W.R) : Prop :=
  ∀ x y, C.indist x y → ∀ o, C.Reachable r x o ↔ C.Reachable r y o

def Cell.ClosedAll {W : World} (C : Cell W) : Prop :=
  ∀ r : W.R, C.Closed r

/-  Constructive open-fiber witness: indistinguishable states that split under `r`. -/
structure Obstruction {W : World} (C : Cell W) (r : W.R) where
  x           : W.X
  y           : W.X
  o           : List W.V
  indist_xy   : C.indist x y
  reach_x     : C.Reachable r x o
  not_reach_y : ¬ C.Reachable r y o

/-  Autopoietic membrane growth by adjoining a requirement-verified witness probe. -/
def Cell.grow {W : World} (C : Cell W) (v : W.X → W.V) (hv : W.Req v) : Cell W where
  boundary := v :: C.boundary
  valid := by
    intro p hp
    rw [List.mem_cons] at hp
    cases hp with
    | inl heq => rw [heq]; exact hv
    | inr hmem => exact C.valid p hmem

theorem Cell.indist_grow {W : World} (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    (x y : W.X) :
    (C.grow v hv).indist x y ↔ v x = v y ∧ C.indist x y :=
  indist_cons v C.boundary x y

theorem Cell.grow_refines {W : World} (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (h : (C.grow v hv).indist x y) : C.indist x y :=
  ((Cell.indist_grow C v hv x y).mp h).2

theorem closed_disjoint_obstruction {W : World} {C : Cell W} {r : W.R}
    (hclosed : C.Closed r) (w : Obstruction C r) : False :=
  w.not_reach_y ((hclosed w.x w.y w.indist_xy w.o).mp w.reach_x)

theorem det_closed_iff_congruence {W : World} (C : Cell W) (r : W.R)
    (step : W.X → W.X) (hdet : ∀ x z, W.Trans r x z ↔ z = step x) :
    C.Closed r ↔ ∀ x y, C.indist x y → C.indist (step x) (step y) := by
  constructor
  · intro hclosed x y hxy
    have hx : C.Reachable r x (C.present (step x)) :=
      ⟨step x, (hdet x (step x)).mpr rfl, rfl⟩
    have hy : C.Reachable r y (C.present (step x)) :=
      (hclosed x y hxy (C.present (step x))).mp hx
    rcases hy with ⟨z, htrans, hpres⟩
    have hz : z = step y := (hdet y z).mp htrans
    rw [hz] at hpres
    exact hpres.symm
  · intro hcong x y hxy o
    constructor
    · rintro ⟨z, htrans, hpres⟩
      have hz : z = step x := (hdet x z).mp htrans
      rw [hz] at hpres
      refine ⟨step y, (hdet y (step y)).mpr rfl, ?_⟩
      have heq : C.present (step x) = C.present (step y) := hcong x y hxy
      rw [← heq, hpres]
    · rintro ⟨z, htrans, hpres⟩
      have hz : z = step y := (hdet y z).mp htrans
      rw [hz] at hpres
      refine ⟨step x, (hdet x (step x)).mpr rfl, ?_⟩
      have heq : C.present (step x) = C.present (step y) := hcong x y hxy
      rw [heq, hpres]

theorem no_total_interpolator_on_open_fiber {W : World} {C : Cell W} {r : W.R}
    (step : W.X → W.X) (hdet : ∀ x z, W.Trans r x z ↔ z = step x)
    (w : Obstruction C r) (f : List W.V → List W.V) :
    ¬ (f (C.present w.x) = C.present (step w.x) ∧
       f (C.present w.y) = C.present (step w.y)) := by
  rintro ⟨hfx, hfy⟩
  have heq : C.present (step w.x) = C.present (step w.y) := by
    rw [← hfx, ← hfy]
    exact congrArg f w.indist_xy
  rcases w.reach_x with ⟨z, htrans, hpres⟩
  have hz : z = step w.x := (hdet w.x z).mp htrans
  rw [hz] at hpres
  have hy_reach : C.Reachable r w.y w.o := by
    refine ⟨step w.y, (hdet w.y (step w.y)).mpr rfl, ?_⟩
    rw [← heq, hpres]
  exact w.not_reach_y hy_reach

theorem grow_kills_obstruction {W : World} {C : Cell W} {r : W.R}
    (w : Obstruction C r) (v : W.X → W.V) (hv : W.Req v)
    (hsep : v w.x ≠ v w.y) :
    ¬ (C.grow v hv).indist w.x w.y := by
  rw [Cell.indist_grow]
  intro ⟨hvx, _⟩
  exact hsep hvx

theorem pure_noise_is_closed {W : World} (C : Cell W) (r : W.R)
    (hnoise : ∀ x y, C.indist x y → ∀ z, W.Trans r x z ↔ W.Trans r y z) :
    C.Closed r := by
  intro x y hxy o
  constructor
  · rintro ⟨z, hxz, ho⟩
    exact ⟨z, (hnoise x y hxy z).mp hxz, ho⟩
  · rintro ⟨z, hyz, ho⟩
    exact ⟨z, (hnoise x y hxy z).mpr hyz, ho⟩

theorem sensor_horizon_preserves_indist {W : World} {S : Type}
    (sense : W.X → S)
    (hreq : ∀ p, W.Req p → ∃ g : S → W.V, ∀ x, p x = g (sense x))
    (C : Cell W) {x y : W.X} (hs : sense x = sense y) :
    C.indist x y := by
  change Indist C.boundary x y
  rw [indist_iff_forall]
  intro p hp
  rcases hreq p (C.valid p hp) with ⟨g, hg⟩
  rw [hg x, hg y, hs]

theorem sensor_horizon_unclosable {W : World} {S : Type}
    (sense : W.X → S)
    (hreq : ∀ p, W.Req p → ∃ g : S → W.V, ∀ x, p x = g (sense x))
    (r : W.R) (step : W.X → W.X) (hdet : ∀ x z, W.Trans r x z ↔ z = step x)
    (x y : W.X) (hs : sense x = sense y)
    (p₀ : W.X → W.V) (hsplit : p₀ (step x) ≠ p₀ (step y))
    (C : Cell W) (hp₀ : p₀ ∈ C.boundary) :
    ¬ C.Closed r := by
  intro hclosed
  have hxy : C.indist x y := sensor_horizon_preserves_indist sense hreq C hs
  have hafter : C.indist (step x) (step y) :=
    (det_closed_iff_congruence C r step hdet).mp hclosed x y hxy
  change Indist C.boundary (step x) (step y) at hafter
  rw [indist_iff_forall] at hafter
  exact hsplit (hafter p₀ hp₀)

/-! ### Multi-step relational path invariance -/

inductive PathTrans (W : World) : List W.R → W.X → W.X → Prop where
  | nil  (x : W.X) : PathTrans W [] x x
  | cons {r : W.R} {rs : List W.R} {x z : W.X} (mid : W.X)
      (h1 : W.Trans r x mid) (h2 : PathTrans W rs mid z) : PathTrans W (r :: rs) x z

def Cell.PathReachable {W : World} (C : Cell W) (rs : List W.R) (x : W.X) (o : List W.V) : Prop :=
  ∃ z, PathTrans W rs x z ∧ C.present z = o

def Cell.PathClosed {W : World} (C : Cell W) (rs : List W.R) : Prop :=
  ∀ x y, C.indist x y → ∀ o, C.PathReachable rs x o ↔ C.PathReachable rs y o

private theorem path_reachable_transport {W : World} {C : Cell W}
    (hclosed : C.ClosedAll) (rs : List W.R) :
    ∀ x y, C.indist x y → ∀ o, C.PathReachable rs x o → C.PathReachable rs y o := by
  induction rs with
  | nil =>
    intro x y hxy o ⟨z, hpath, hpres⟩
    cases hpath
    refine ⟨y, PathTrans.nil y, ?_⟩
    change C.present x = C.present y at hxy
    rw [← hxy, hpres]
  | cons r rest ih =>
    intro x y hxy o ⟨z, hpath, hpres⟩
    cases hpath with
    | cons mid h1 h2 =>
      have hrm : C.Reachable r x (C.present mid) := ⟨mid, h1, rfl⟩
      rcases (hclosed r x y hxy (C.present mid)).mp hrm with ⟨mid', hmid', hpmid'⟩
      rcases ih mid mid' hpmid'.symm o ⟨z, h2, hpres⟩ with ⟨z', h2', hpres'⟩
      exact ⟨z', PathTrans.cons mid' hmid' h2', hpres'⟩

theorem closedAll_implies_path_closed {W : World} {C : Cell W}
    (hclosed : C.ClosedAll) (rs : List W.R) : C.PathClosed rs := by
  intro x y hxy o
  exact ⟨path_reachable_transport hclosed rs x y hxy o,
         path_reachable_transport hclosed rs y x (Eq.symm hxy) o⟩

/-! ### Bounded offline AutoP repair loop (Certificate ≠ Authority) -/

inductive StepDecision {W : World} (C : Cell W) where
  | closed     (h : C.ClosedAll)
  | obstructed (r : W.R) (w : Obstruction C r)

inductive RejectReason where
  | inadmissible
  | nonSeparating
  | exhaustedProposer
  deriving DecidableEq, Repr

inductive WitnessVerdict {W : World} {C : Cell W} {r : W.R} (w : Obstruction C r) where
  | accepted (v : W.X → W.V) (hreq : W.Req v) (hsep : v w.x ≠ v w.y)
  | rejected (reason : RejectReason)

inductive RefusalReason where
  | fuelExhausted
  | witnessRejected (reason : RejectReason)
  deriving DecidableEq, Repr

structure AutoPDriver (W : World) where
  audit            : (C : Cell W) → StepDecision C
  proposeAndVerify : (C : Cell W) → (r : W.R) → (w : Obstruction C r) → WitnessVerdict w

inductive AutoPOutcome (W : World) where
  | converged (C : Cell W) (h : C.ClosedAll) (steps : Nat)
  | refused   (C : Cell W) (r : W.R) (w : Obstruction C r) (why : RefusalReason) (steps : Nat)

def AutoPOutcome.cell {W : World} : AutoPOutcome W → Cell W
  | .converged C _ _     => C
  | .refused   C _ _ _ _ => C

def AutoPOutcome.steps {W : World} : AutoPOutcome W → Nat
  | .converged _ _ s     => s
  | .refused   _ _ _ _ s => s

def autoPRun {W : World} (drv : AutoPDriver W) : Nat → Cell W → AutoPOutcome W
  | 0, C =>
    match drv.audit C with
    | .closed h       => .converged C h 0
    | .obstructed r w => .refused C r w .fuelExhausted 0
  | fuel + 1, C =>
    match drv.audit C with
    | .closed h       => .converged C h 0
    | .obstructed r w =>
      match drv.proposeAndVerify C r w with
      | .rejected reason   => .refused C r w (.witnessRejected reason) 0
      | .accepted v hreq _ =>
        match autoPRun drv fuel (C.grow v hreq) with
        | .converged C' h' s      => .converged C' h' (s + 1)
        | .refused C' r' w' why s => .refused C' r' w' why (s + 1)

theorem autoPRun_steps_le_fuel {W : World} (drv : AutoPDriver W) :
    ∀ (fuel : Nat) (C : Cell W), (autoPRun drv fuel C).steps ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro C
    unfold autoPRun
    cases drv.audit C <;> exact Nat.le_refl 0
  | succ n ih =>
    intro C
    unfold autoPRun
    cases ha : drv.audit C with
    | closed h => exact Nat.zero_le _
    | obstructed r w =>
      cases hv : drv.proposeAndVerify C r w with
      | rejected reason => simp only [hv]; exact Nat.zero_le _
      | accepted v hreq hsep =>
        have hrec := ih (C.grow v hreq)
        cases hres : autoPRun drv n (C.grow v hreq) with
        | converged C' h' s =>
          rw [hres] at hrec
          simp only [hv, hres]
          exact Nat.succ_le_succ hrec
        | refused C' r' w' why s =>
          rw [hres] at hrec
          simp only [hv, hres]
          exact Nat.succ_le_succ hrec
theorem autoPRun_refusal_not_closed {W : World} {drv : AutoPDriver W} {fuel : Nat}
    {C C' : Cell W} {r : W.R} {w : Obstruction C' r} {why : RefusalReason} {s : Nat}
    (_ : autoPRun drv fuel C = .refused C' r w why s) : ¬ C'.ClosedAll :=
  fun hclosed => closed_disjoint_obstruction (hclosed r) w

/-! ### Constructive finite-domain descent & TwoRules bridge -/

def countMatches {W : World} [DecidableEq W.V] (C : Cell W) (x : W.X) : List W.X → Nat
  | []      => 0
  | y :: ys => (if C.present x = C.present y then 1 else 0) + countMatches C x ys

def indistPairs {W : World} [DecidableEq W.V] (C : Cell W) (all : List W.X) : List W.X → Nat
  | []      => 0
  | x :: xs => countMatches C x all + indistPairs C all xs

theorem countMatches_grow_le {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v) (x : W.X) (ys : List W.X) :
    countMatches (C.grow v hv) x ys ≤ countMatches C x ys := by
  induction ys with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    unfold countMatches
    apply Nat.add_le_add _ ih
    split
    · rename_i h
      have hbase : C.present x = C.present y := Cell.grow_refines C v hv h
      rw [if_pos hbase]
      exact Nat.le_refl 1
    · exact Nat.zero_le _

theorem countMatches_grow_lt {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (hxy : C.indist x y) (hsep : v x ≠ v y)
    (ys : List W.X) (hy : y ∈ ys) :
    countMatches (C.grow v hv) x ys < countMatches C x ys := by
  induction ys with
  | nil => cases hy
  | cons z zs ih =>
    rw [List.mem_cons] at hy
    unfold countMatches
    cases hy with
    | inl heq =>
      rw [← heq]
      have hnot : ¬ (C.grow v hv).present x = (C.grow v hv).present y := by
        intro hg
        exact hsep ((Cell.indist_grow C v hv x y).mp hg).1
      have hbase : C.present x = C.present y := hxy
      rw [if_neg hnot, if_pos hbase, Nat.zero_add, Nat.add_comm 1]
      exact Nat.lt_succ_of_le (countMatches_grow_le C v hv x zs)
    | inr hmem =>
      have htail := ih hmem
      have hhead :
          (if (C.grow v hv).present x = (C.grow v hv).present z then 1 else 0) ≤
          (if C.present x = C.present z then 1 else 0) := by
        split
        · rename_i h
          have hbase : C.present x = C.present z := Cell.grow_refines C v hv h
          rw [if_pos hbase]
          exact Nat.le_refl 1
        · exact Nat.zero_le _
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_right hhead (countMatches (C.grow v hv) x zs))
        (Nat.add_lt_add_left htail (if C.present x = C.present z then 1 else 0))

theorem indistPairs_grow_le {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v) (all xs : List W.X) :
    indistPairs (C.grow v hv) all xs ≤ indistPairs C all xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold indistPairs
    exact Nat.add_le_add (countMatches_grow_le C v hv x all) ih

theorem indistPairs_grow_lt {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (hxy : C.indist x y) (hsep : v x ≠ v y)
    (all xs : List W.X) (hx : x ∈ xs) (hy : y ∈ all) :
    indistPairs (C.grow v hv) all xs < indistPairs C all xs := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    rw [List.mem_cons] at hx
    unfold indistPairs
    cases hx with
    | inl heq =>
      rw [← heq]
      exact Nat.lt_of_lt_of_le
        (Nat.add_lt_add_right (countMatches_grow_lt C v hv hxy hsep all hy) _)
        (Nat.add_le_add_left (indistPairs_grow_le C v hv all zs) _)
    | inr hmem =>
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (countMatches_grow_le C v hv z all) _)
        (Nat.add_lt_add_left (ih hmem) _)

/-  Recorded indistinguishable-pair trace across an `autoPRun` execution. -/
def autoPDescentTrace {W : World} [DecidableEq W.V]
    (drv : AutoPDriver W) (all : List W.X) : Nat → Cell W → List Nat
  | 0, _ => []
  | fuel + 1, C =>
    match drv.audit C with
    | .closed _ => []
    | .obstructed r w =>
      match drv.proposeAndVerify C r w with
      | .rejected _ => []
      | .accepted v hreq _ =>
        let C' := C.grow v hreq
        indistPairs C' all all :: autoPDescentTrace drv all fuel C'

/-  Bridge to `OmegaEngine.TwoRules.Descends`: every accepted AutoP growth step
    strictly decreases indistinguishable-pair cardinality. -/
-- DRAFT | theorem autoPDescentTrace_descends {W : World} [DecidableEq W.V]
--     (drv : AutoPDriver W) (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all) :
--     ∀ (fuel : Nat) (C : Cell W),
--       OmegaEngine.TwoRules.Descends (indistPairs C all all)
--         (autoPDescentTrace drv all fuel C) := by
--   intro fuel
--   induction fuel with
--   | zero =>
--     intro C
--     exact OmegaEngine.TwoRules.Descends.nil _
--   | succ n ih =>
--     intro C
--     unfold autoPDescentTrace
--     cases drv.audit C with
--     | closed _ => exact OmegaEngine.TwoRules.Descends.nil _
--     | obstructed r w =>
--       cases drv.proposeAndVerify C r w with
--       | rejected _ => exact OmegaEngine.TwoRules.Descends.nil _
--       | accepted v hreq hsep =>
--         have hlt : indistPairs (C.grow v hreq) all all < indistPairs C all all :=
--           indistPairs_grow_lt C v hreq w.indist_xy hsep all all
--             (hcomplete w.x) (hcomplete w.y)
--         exact OmegaEngine.TwoRules.Descends.cons hlt (ih (C.grow v hreq))

-- DRAFT | theorem autoPDescentTrace_length_le_pairs {W : World} [DecidableEq W.V]
--     (drv : AutoPDriver W) (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all)
--     (fuel : Nat) (C : Cell W) :
--     (autoPDescentTrace drv all fuel C).length ≤ indistPairs C all all :=
--   OmegaEngine.TwoRules.descent_length_bound
--     (autoPDescentTrace_descends drv all hcomplete fuel C)

/-! ### Quotient compilation once closed -/

def findRep {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) : List W.X → Option W.X
  | []      => none
  | y :: ys => if C.present y = pres then some y else findRep C pres ys

theorem findRep_sound {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) (xs : List W.X) {y : W.X}
    (h : findRep C pres xs = some y) : C.present y = pres := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    unfold findRep at h
    split at h
    · rename_i heq
      injection h with hy
      rw [← hy, heq]
    · exact ih h

theorem findRep_complete {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) (xs : List W.X) {x : W.X}
    (hx : x ∈ xs) (hpres : C.present x = pres) :
    ∃ y, findRep C pres xs = some y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    unfold findRep
    split
    · exact ⟨z, rfl⟩
    · rename_i hne
      rw [List.mem_cons] at hx
      cases hx with
      | inl heq =>
        rw [← heq] at hne
        exact False.elim (hne hpres)
      | inr hmem =>
        exact ih hmem

def quotientStep {W : World} [DecidableEq W.V]
    (all : List W.X) (C : Cell W) (step : W.R → W.X → W.X)
    (r : W.R) (pres : List W.V) : Option (List W.V) :=
  match findRep C pres all with
  | some y => some (C.present (step r y))
  | none   => none

def runPath {W : World} (step : W.R → W.X → W.X) : List W.R → W.X → W.X
  | [],      x => x
  | r :: rs, x => runPath step rs (step r x)

def quotientRun {W : World} [DecidableEq W.V]
    (all : List W.X) (C : Cell W) (step : W.R → W.X → W.X) :
    List W.R → List W.V → Option (List W.V)
  | [],      pres => some pres
  | r :: rs, pres =>
    match quotientStep all C step r pres with
    | some pres' => quotientRun all C step rs pres'
    | none       => none

theorem quotientStep_exact {W : World} [DecidableEq W.V]
    (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all)
    (C : Cell W) (step : W.R → W.X → W.X)
    (hdet : ∀ r x z, W.Trans r x z ↔ z = step r x)
    (hclosed : C.ClosedAll) (r : W.R) (x : W.X) :
    quotientStep all C step r (C.present x) = some (C.present (step r x)) := by
  unfold quotientStep
  rcases findRep_complete C (C.present x) all (hcomplete x) rfl with ⟨y, hy⟩
  rw [hy]
  have hyx : C.indist y x := findRep_sound C (C.present x) all hy
  have hcong : C.indist (step r y) (step r x) :=
    (det_closed_iff_congruence C r (step r) (hdet r)).mp (hclosed r) y x hyx
  exact congrArg some hcong

theorem quotientRun_exact {W : World} [DecidableEq W.V]
    (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all)
    (C : Cell W) (step : W.R → W.X → W.X)
    (hdet : ∀ r x z, W.Trans r x z ↔ z = step r x)
    (hclosed : C.ClosedAll) (rs : List W.R) (x : W.X) :
    quotientRun all C step rs (C.present x) = some (C.present (runPath step rs x)) := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rest ih =>
    unfold quotientRun runPath
    rw [quotientStep_exact all hcomplete C step hdet hclosed r x]
    exact ih (step r x)

/-! ### Bridges to HostReplay, PFP Routing, DDC.Tape, and Mode14 -/

/-  Admissibility + separation relation for `OmegaEngine.HostReplay.Pipeline`. -/
def ValidRepairProbe {W : World} {C : Cell W} {r : W.R}
    (w : Obstruction C r) (v : W.X → W.V) : Prop :=
  W.Req v ∧ v w.x ≠ v w.y

-- DRAFT | theorem host_replayed_probe_kills_obstruction {W : World} {C : Cell W} {r : W.R} {M : Type}
--     (H : OmegaEngine.HostReplay.Pipeline (Obstruction C r) (W.X → W.V) M ValidRepairProbe)
--     (w : Obstruction C r) (m : M) (v : W.X → W.V)
--     (hdec : H.decode m = some v) (hchk : H.check w v = true) :
--     ∃ hreq : W.Req v, ¬ (C.grow v hreq).indist w.x w.y := by
--   have hv := OmegaEngine.HostReplay.no_false_acceptance H w m v hdec hchk
--   exact ⟨hv.1, grow_kills_obstruction w v hv.1 hv.2⟩

/-  Map AutoP outcomes into `OmegaEngine.PFP.Terminal`. -/
-- DRAFT | def outcomeToTerminal {W : World} : AutoPOutcome W → OmegaEngine.PFP.Terminal
--   | .converged _ _ _                      => .verified
--   | .refused _ _ _ .fuelExhausted _       => .budgetExhausted
--   | .refused _ _ _ (.witnessRejected _) _ => .openObstruction

/-  Map AutoP outcomes through `OmegaEngine.PFP.route`. -/
-- DRAFT | def outcomeToRouting {W : World} (out : AutoPOutcome W) : OmegaEngine.PFP.RoutingTerminal :=
--   OmegaEngine.PFP.route (outcomeToTerminal out)

/-  Zero-authority handoff packet for an AutoP outcome. -/
-- DRAFT | def outcomeHandoff {W : World} (out : AutoPOutcome W) (obligations : List String) :
--     OmegaEngine.PFP.HandoffPacket :=
--   ⟨outcomeToRouting out, obligations, .none⟩

-- DRAFT | theorem converged_routes_checkPassed {W : World} (C : Cell W) (h : C.ClosedAll) (s : Nat) :
--     outcomeToRouting (.converged C h s) = .checkPassed := rfl

-- DRAFT | theorem fuelExhausted_routes_budgetUnknown {W : World} (C : Cell W) (r : W.R)
--     (w : Obstruction C r) (s : Nat) :
--     outcomeToRouting (.refused C r w .fuelExhausted s) = .budgetUnknown := rfl

-- DRAFT | theorem witnessRejected_routes_refusal {W : World} (C : Cell W) (r : W.R)
--     (w : Obstruction C r) (rr : RejectReason) (s : Nat) :
--     outcomeToRouting (.refused C r w (.witnessRejected rr) s) = .refusal := rfl

-- DRAFT | theorem outcomeHandoff_has_no_authority {W : World} (out : AutoPOutcome W)
--     (obligations : List String) :
--     (outcomeHandoff out obligations).authorityEffect = .none := rfl

/-  Map AutoP outcomes to DDC driver tapes (`autopoieticTape` vs. `refusalTape`). -/
-- DRAFT | def outcomeToDdcTape {W : World} : AutoPOutcome W → OmegaEngine.DDC.Tape.DriverTape
--   | .converged _ _ _     => OmegaEngine.DDC.Tape.autopoieticTape
--   | .refused   _ _ _ _ _ => OmegaEngine.DDC.Tape.refusalTape

-- DRAFT | theorem refused_tape_contains_refusal_letter {W : World} (C : Cell W) (r : W.R)
--     (w : Obstruction C r) (why : RefusalReason) (s : Nat) :
--     OmegaEngine.DDC.Tape.Letter.M ∈ (outcomeToDdcTape (.refused C r w why s)).letters := by
--   decide

-- DRAFT | theorem converged_tape_excludes_refusal_letter {W : World} (C : Cell W)
--     (h : C.ClosedAll) (s : Nat) :
--     OmegaEngine.DDC.Tape.Letter.M ∉ (outcomeToDdcTape (.converged C h s)).letters := by
--   decide

/-  Map AutoP outcomes into `OmegaEngine.PFP.Mode14.Result` (fail-closed ROP). -/
-- DRAFT | def outcomeToMode14Result {W : World} : AutoPOutcome W → OmegaEngine.PFP.Mode14.Result (Cell W)
--   | .converged C _ _ => .ok C
--   | .refused _ _ _ .fuelExhausted _ =>
--       .refused ⟨.outOfBounds, "AUTOP_FUEL_EXHAUSTED"⟩
--   | .refused _ _ _ (.witnessRejected .inadmissible) _ =>
--       .refused ⟨.policyViolation, "AUTOP_INADMISSIBLE_WITNESS"⟩
--   | .refused _ _ _ (.witnessRejected .nonSeparating) _ =>
--       .refused ⟨.mapUndefined, "AUTOP_NON_SEPARATING_WITNESS"⟩
--   | .refused _ _ _ (.witnessRejected .exhaustedProposer) _ =>
--       .refused ⟨.ungroundedQuery, "AUTOP_PROPOSER_EXHAUSTED"⟩

-- DRAFT | theorem mode14_result_ok_iff_converged {W : World} (out : AutoPOutcome W) :
--     (outcomeToMode14Result out).isOk = true ↔
--       ∃ C h s, out = .converged C h s := by
--   cases out with
--   | converged C h s =>
--     exact ⟨fun _ => ⟨C, h, s, rfl⟩, fun _ => rfl⟩
--   | refused C r w why s =>
--     cases why with
--     | fuelExhausted =>
--       constructor
--       · intro h; simp [outcomeToMode14Result, OmegaEngine.PFP.Mode14.Result.isOk] at h
--       · rintro ⟨_, _, _, h⟩; cases h
--     | witnessRejected rr =>
--       cases rr <;>
--       · constructor
--         · intro h; simp [outcomeToMode14Result, OmegaEngine.PFP.Mode14.Result.isOk] at h
--         · rintro ⟨_, _, _, h⟩; cases h
end AutoP

/-! ## 3. Lossless join (Heath/Fagin) and signed-cycle holonomy obstruction
Source: NormalForms.lean:17-27 memP, 184-204 memP_append, 205-230
diffL/memP_diffL, 593-828 Tuple/Relation/agreeOn/glue/satisfiesFD/
satisfiesMVD/inProjJoin/satisfiesJD/fd_implies_mvd/heath_lossless_join/
fagin_mvd_lossless_join; 2058-2100 SignedEdge/SatisfiesGauge/IsWalk/
walkHolonomy/bssnf_walk_holonomy/bssnf_odd_cycle_obstruction.
Boolean checker layer (agreeOnB/satisfiesFDB) omitted. -/
namespace NormalForms
def memP {α : Type} (a : α) : List α → Prop
  | [] => False
  | x :: xs => a = x ∨ memP a xs

def memB {α : Type} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | x :: xs =>
    match decEq a x with
    | isTrue _ => true
    | isFalse _ => memB a xs

theorem memB_eq_true_iff {α : Type} [DecidableEq α] (a : α) :
    ∀ xs : List α, memB a xs = true ↔ memP a xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => False.elim h⟩
  | x :: xs => by
    unfold memB memP
    cases decEq a x with
    | isTrue h =>
      exact ⟨fun _ => Or.inl h, fun _ => rfl⟩
    | isFalse h =>
      constructor
      · intro hm
        exact Or.inr ((memB_eq_true_iff a xs).mp hm)
      · intro hp
        cases hp with
        | inl heq => exact False.elim (h heq)
        | inr hmem => exact (memB_eq_true_iff a xs).mpr hmem
def subsetP {α : Type} (xs ys : List α) : Prop :=
  ∀ a, memP a xs → memP a ys

theorem memP_append {α : Type} (a : α) :
    ∀ (xs ys : List α), memP a (xs ++ ys) ↔ memP a xs ∨ memP a ys
  | [], ys => ⟨fun h => Or.inr h, fun h => h.elim False.elim id⟩
  | x :: xs, ys => by
    constructor
    · intro h
      cases h with
      | inl heq => exact Or.inl (Or.inl heq)
      | inr hmem =>
        cases (memP_append a xs ys).mp hmem with
        | inl h1 => exact Or.inl (Or.inr h1)
        | inr h2 => exact Or.inr h2
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl heq => exact Or.inl heq
        | inr hmem => exact Or.inr ((memP_append a xs ys).mpr (Or.inl hmem))
      | inr h2 =>
        exact Or.inr ((memP_append a xs ys).mpr (Or.inr h2))

def diffL {α : Type} [DecidableEq α] : List α → List α → List α
  | [], _ => []
  | x :: xs, ys =>
    match memB x ys with
    | true => diffL xs ys
    | false => x :: diffL xs ys

theorem memP_diffL {α : Type} [DecidableEq α] (a : α) :
    ∀ (xs ys : List α), memP a (diffL xs ys) ↔ memP a xs ∧ ¬ memP a ys
  | [], _ => ⟨fun h => False.elim h, fun ⟨h, _⟩ => False.elim h⟩
  | x :: xs, ys => by
    unfold diffL
    cases hxy : memB x ys with
    | true =>
      have hx : memP x ys := (memB_eq_true_iff x ys).mp hxy
      constructor
      · intro h
        match (memP_diffL a xs ys).mp h with
        | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq =>
          rw [heq] at h2
          exact False.elim (h2 hx)
        | inr hmem => exact (memP_diffL a xs ys).mpr ⟨hmem, h2⟩
    | false =>
      have hnx : ¬ memP x ys := fun h =>
        Bool.noConfusion (hxy.symm.trans ((memB_eq_true_iff x ys).mpr h))
      constructor
      · intro h
        cases h with
        | inl heq =>
          rw [heq]
          exact ⟨Or.inl rfl, hnx⟩
        | inr hmem =>
          match (memP_diffL a xs ys).mp hmem with
          | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq => exact Or.inl heq
        | inr hmem => exact Or.inr ((memP_diffL a xs ys).mpr ⟨hmem, h2⟩)
abbrev Tuple (Attr Val : Type) := Attr → Val
abbrev Relation (Attr Val : Type) := List (Tuple Attr Val)

def agreeOn {Attr Val : Type} (xs : List Attr) (t1 t2 : Tuple Attr Val) : Prop :=
  ∀ a, memP a xs → t1 a = t2 a

def glue {Attr Val : Type} [DecidableEq Attr]
    (xs : List Attr) (t1 t2 : Tuple Attr Val) : Tuple Attr Val :=
  fun a =>
    match memB a xs with
    | true => t1 a
    | false => t2 a

inductive DomainKind where
  | scalar
  | relationValued
def satisfiesFD {Attr Val : Type} (r : Relation Attr Val) (X Y : List Attr) : Prop :=
  ∀ t1 t2, memP t1 r → memP t2 r → agreeOn X t1 t2 → agreeOn Y t1 t2

def satisfiesMVD {Attr Val : Type} [DecidableEq Attr]
    (H : List Attr) (r : Relation Attr Val) (X Y : List Attr) : Prop :=
  ∀ t1 t2, memP t1 r → memP t2 r → agreeOn X t1 t2 →
    ∃ t3, memP t3 r ∧
      agreeOn X t3 t1 ∧
      agreeOn Y t3 t1 ∧
      agreeOn (diffL H (X ++ Y)) t3 t2

def inProjJoin {Attr Val : Type}
    (r : Relation Attr Val) (comps : List (List Attr)) (t : Tuple Attr Val) : Prop :=
  ∀ R, memP R comps → ∃ t', memP t' r ∧ agreeOn R t t'

def satisfiesJD {Attr Val : Type}
    (H : List Attr) (r : Relation Attr Val) (comps : List (List Attr)) : Prop :=
  ∀ t : Tuple Attr Val, inProjJoin r comps t → ∃ t', memP t' r ∧ agreeOn H t t'

theorem fd_implies_mvd {Attr Val : Type} [DecidableEq Attr]
    (H : List Attr) (r : Relation Attr Val) (X Y : List Attr)
    (hfd : satisfiesFD r X Y) : satisfiesMVD H r X Y := by
  intro t1 t2 ht1 ht2 hX
  have hY : agreeOn Y t1 t2 := hfd t1 t2 ht1 ht2 hX
  refine ⟨t2, ht2, ?_, ?_, fun _ _ => rfl⟩
  · intro a ha; exact (hX a ha).symm
  · intro a ha; exact (hY a ha).symm

/-  **Heath's Theorem (1971)**. -/
theorem heath_lossless_join {Attr Val : Type}
    (H X Y Z : List Attr) (r : Relation Attr Val)
    (hcover : subsetP H (X ++ Y ++ Z))
    (hfd : satisfiesFD r X Y) :
    satisfiesJD H r [X ++ Y, X ++ Z] := by
  intro t hjoin
  match hjoin (X ++ Y) (Or.inl rfl), hjoin (X ++ Z) (Or.inr (Or.inl rfl)) with
  | ⟨t1, ht1, hag1⟩, ⟨t2, ht2, hag2⟩ =>
    have hX : agreeOn X t1 t2 := by
      intro a ha
      have h1 := hag1 a ((memP_append a X Y).mpr (Or.inl ha))
      have h2 := hag2 a ((memP_append a X Z).mpr (Or.inl ha))
      exact h1.symm.trans h2
    have hY : agreeOn Y t1 t2 := hfd t1 t2 ht1 ht2 hX
    refine ⟨t2, ht2, ?_⟩
    intro a haH
    have hcov := hcover a haH
    cases (memP_append a (X ++ Y) Z).mp hcov with
    | inl hXY =>
      cases (memP_append a X Y).mp hXY with
      | inl haX => exact hag2 a ((memP_append a X Z).mpr (Or.inl haX))
      | inr haY => exact (hag1 a ((memP_append a X Y).mpr (Or.inr haY))).trans (hY a haY)
    | inr haZ => exact hag2 a ((memP_append a X Z).mpr (Or.inr haZ))

/-  **Fagin's Theorem (1977)**. -/
theorem fagin_mvd_lossless_join {Attr Val : Type} [DecidableEq Attr]
    (H X Y : List Attr) (r : Relation Attr Val)
    (hXH : subsetP X H) (hYH : subsetP Y H) :
    satisfiesMVD H r X Y ↔ satisfiesJD H r [X ++ Y, X ++ diffL H (X ++ Y)] := by
  constructor
  · intro hmvd t hjoin
    match hjoin (X ++ Y) (Or.inl rfl),
          hjoin (X ++ diffL H (X ++ Y)) (Or.inr (Or.inl rfl)) with
    | ⟨t1, ht1, hag1⟩, ⟨t2, ht2, hag2⟩ =>
      have hX : agreeOn X t1 t2 := by
        intro a ha
        have h1 := hag1 a ((memP_append a X Y).mpr (Or.inl ha))
        have h2 := hag2 a ((memP_append a X (diffL H (X ++ Y))).mpr (Or.inl ha))
        exact h1.symm.trans h2
      match hmvd t1 t2 ht1 ht2 hX with
      | ⟨t3, ht3, h3X, h3Y, h3Z⟩ =>
        refine ⟨t3, ht3, ?_⟩
        intro a haH
        cases hmem : memB a (X ++ Y) with
        | true =>
          have haXY : memP a (X ++ Y) := (memB_eq_true_iff a (X ++ Y)).mp hmem
          cases (memP_append a X Y).mp haXY with
          | inl haX => exact (hag1 a haXY).trans (h3X a haX).symm
          | inr haY => exact (hag1 a haXY).trans (h3Y a haY).symm
        | false =>
          have hnaXY : ¬ memP a (X ++ Y) := fun h =>
            Bool.noConfusion (hmem.symm.trans ((memB_eq_true_iff a (X ++ Y)).mpr h))
          have haZ : memP a (diffL H (X ++ Y)) := (memP_diffL a H (X ++ Y)).mpr ⟨haH, hnaXY⟩
          exact (hag2 a ((memP_append a X (diffL H (X ++ Y))).mpr (Or.inr haZ))).trans
            (h3Z a haZ).symm
  · intro hjd t1 t2 ht1 ht2 hX
    let t := glue (X ++ Y) t1 t2
    have hjoin : inProjJoin r [X ++ Y, X ++ diffL H (X ++ Y)] t := by
      intro R hR
      cases hR with
      | inl hR1 =>
        rw [hR1]
        refine ⟨t1, ht1, ?_⟩
        intro a ha
        unfold t glue
        have hm : memB a (X ++ Y) = true := (memB_eq_true_iff a (X ++ Y)).mpr ha
        rw [hm]
      | inr hRrest =>
        cases hRrest with
        | inl hR2 =>
          rw [hR2]
          refine ⟨t2, ht2, ?_⟩
          intro a ha
          unfold t glue
          cases (memP_append a X (diffL H (X ++ Y))).mp ha with
          | inl haX =>
            have haXY : memP a (X ++ Y) := (memP_append a X Y).mpr (Or.inl haX)
            have hm : memB a (X ++ Y) = true := (memB_eq_true_iff a (X ++ Y)).mpr haXY
            rw [hm]
            exact hX a haX
          | inr haZ =>
            have hnaXY : ¬ memP a (X ++ Y) := ((memP_diffL a H (X ++ Y)).mp haZ).2
            cases hm : memB a (X ++ Y) with
            | false => rfl
            | true => exact False.elim (hnaXY ((memB_eq_true_iff a (X ++ Y)).mp hm))
        | inr hnil => exact False.elim hnil
    match hjd t hjoin with
    | ⟨t3, ht3, hagH⟩ =>
      refine ⟨t3, ht3, ?_, ?_, ?_⟩
      · intro a haX
        have h1 := (hagH a (hXH a haX)).symm
        unfold t glue at h1
        have hm : memB a (X ++ Y) = true :=
          (memB_eq_true_iff a (X ++ Y)).mpr ((memP_append a X Y).mpr (Or.inl haX))
        rw [hm] at h1
        exact h1
      · intro a haY
        have h1 := (hagH a (hYH a haY)).symm
        unfold t glue at h1
        have hm : memB a (X ++ Y) = true :=
          (memB_eq_true_iff a (X ++ Y)).mpr ((memP_append a X Y).mpr (Or.inr haY))
        rw [hm] at h1
        exact h1
      · intro a haZ
        match (memP_diffL a H (X ++ Y)).mp haZ with
        | ⟨haH, hnaXY⟩ =>
          have h1 := (hagH a haH).symm
          unfold t glue at h1
          cases hm : memB a (X ++ Y) with
          | false => rw [hm] at h1; exact h1
          | true => exact False.elim (hnaXY ((memB_eq_true_iff a (X ++ Y)).mp hm))




structure SignedEdge (V : Type) where
  src : V
  dst : V
  bit : Bool
  deriving DecidableEq, Repr

def SatisfiesGauge {V : Type} (α : V → Bool) (edges : List (SignedEdge V)) : Prop :=
  ∀ e, memP e edges → xor (α e.src) (α e.dst) = e.bit

def IsWalk {V : Type} : V → V → List (SignedEdge V) → Prop
  | u, v, [] => u = v
  | u, v, e :: rest => e.src = u ∧ IsWalk e.dst v rest

def walkHolonomy {V : Type} : List (SignedEdge V) → Bool
  | [] => false
  | e :: rest => xor e.bit (walkHolonomy rest)

theorem bssnf_walk_holonomy {V : Type} (α : V → Bool) :
    ∀ (u v : V) (es : List (SignedEdge V)),
      IsWalk u v es → SatisfiesGauge α es →
      walkHolonomy es = xor (α u) (α v)
  | u, v, [], hwalk, _ => by
    rw [hwalk]; unfold walkHolonomy; cases α v <;> rfl
  | u, v, e :: rest, ⟨hsrc, hrest⟩, hgauge => by
    have he : xor (α e.src) (α e.dst) = e.bit := hgauge e (Or.inl rfl)
    have hsub : SatisfiesGauge α rest := fun e' hm => hgauge e' (Or.inr hm)
    have ih := bssnf_walk_holonomy α e.dst v rest hrest hsub
    unfold walkHolonomy
    rw [ih, ← he, hsrc]
    cases α u <;> cases α e.dst <;> cases α v <;> rfl

/-  **BSS-NF Cycle Holonomy Obstruction Theorem**. -/
theorem bssnf_odd_cycle_obstruction {V : Type} (v0 : V) (C : List (SignedEdge V))
    (hcycle : IsWalk v0 v0 C) (hodd : walkHolonomy C = true) :
    ¬ ∃ α : V → Bool, SatisfiesGauge α C := by
  intro ⟨α, hgauge⟩
  have heven := bssnf_walk_holonomy α v0 v0 C hcycle hgauge
  rw [hodd] at heven
  cases h : α v0 <;> rw [h] at heven <;> exact Bool.noConfusion heven

end NormalForms


/-! ## 4. Packet grammar, lossless booking, context rewriting (operadic repair locus)
Source: GrammarRewriting.lean PFP.Rewriting Packet/AtRule/Role/Span/Entry/
book/decode/texts/lossless/Codec/noCollision (40-114) and
inscription/payload/flat (8-19). Kernel GrammarRewriting has Expr/Matches/
SemiThue/Newman/Section but no Packet tree, no span booking, no AtRule
addressed context step. `AtRule` is the addressed-subtree step on which
operadic repair would act; completeness remains Frontier conjecture. -/
namespace PacketGrammar
inductive Letter where | a | b deriving DecidableEq, Repr
inductive Input where
  | empty | bare (c : Letter) | inscription (payload : List Letter)
  | regime (entries : List (List Letter)) deriving DecidableEq, Repr
def payload : List Char → Option (List Letter)
  | ['>'] => some []
  | 'a' :: cs => (payload cs).map (.a :: ·)
  | 'b' :: cs => (payload cs).map (.b :: ·)
  | _ => none
def inscription : List Char → Option Input
  | '<' :: cs => (payload cs).map .inscription
  | _ => none
/-- Nested inscription openers are refused: the packet grammar is flat. -/
theorem flat (cs : List Char) : inscription ('<' :: '<' :: cs) = none := rfl
theorem inscription_payload {cs : List Char} {ls : List Letter}
    (h : inscription ('<' :: cs) = some (.inscription ls)) : payload cs = some ls := by
  unfold inscription at h
  cases hp : payload cs with
  | none => simp [hp] at h
  | some ls' => simp [hp] at h; rw [← h]
abbrev Word := List (Fin 36)
/-- MSS-N packet: strict atoms, applications have at least one child. -/
inductive Packet where
  | void | atom (head : Fin 36) (tail : Word)
  | app (first : Packet) (rest : List Packet)
/-- Addressed context step: a rule applied at a `List Nat` address inside
an application tree (source `AtRule`). -/
inductive AtRule (rule : Packet → Packet → Prop) :
    List Nat → Packet → Packet → Prop where
  | root : rule a b → AtRule rule [] a b
  | first : AtRule rule p a b → AtRule rule (0 :: p) (.app a xs) (.app b xs)
  | later {l : List Packet} : AtRule rule p a b →
      AtRule rule ((l.length + 1) :: p)
        (.app c (l ++ a :: r)) (.app c (l ++ b :: r))
/-- An addressed step at a nonempty address acts inside an application:
both sides are `app` packets. -/
theorem AtRule.app_shape {rule : Packet → Packet → Prop} {i : Nat} {p : List Nat}
    {a b : Packet} (h : AtRule rule (i :: p) a b) :
    ∃ x xs y ys, a = .app x xs ∧ b = .app y ys := by
  cases h with
  | first _ => exact ⟨_, _, _, _, rfl, rfl⟩
  | later _ => exact ⟨_, _, _, _, rfl, rfl⟩
inductive Role where | task | constraint | context | output | unresolved
  deriving DecidableEq, Repr
structure Span where
  role : Role
  text : String
  occupied : text ≠ ""
structure Entry where
  index : Nat
  start : Nat
  span : Span
def book (i offset : Nat) : List Span → List Entry
  | [] => []
  | s :: ss => ⟨i, offset, s⟩ :: book (i+1) (offset+s.text.utf8ByteSize) ss
def decode (es : List Entry) := String.join (es.map fun e => e.span.text)
theorem texts (ss : List Span) (i off : Nat) :
    (book i off ss).map (fun e => e.span.text) = ss.map Span.text := by
  induction ss generalizing i off with
  | nil => rfl
  | cons s ss ih => simp [book, ih]
/-- Booking is lossless: decoding the booked entries returns the joined
span texts exactly (source `lossless`). -/
theorem lossless (ss : List Span) (i off : Nat) :
    decode (book i off ss) = String.join (ss.map Span.text) :=
  congrArg String.join (texts ss i off)
/-- Booked indices are consecutive from the starting index. -/
theorem book_indices (ss : List Span) (i off : Nat) :
    (book i off ss).map Entry.index = (List.range ss.length).map (· + i) := by
  induction ss generalizing i off with
  | nil => rfl
  | cons s ss ih =>
    simp only [book, List.map_cons, List.length_cons, List.range_succ_eq_map,
      List.map_map]
    rw [ih]
    congr 1
    · omega
    · apply List.map_congr_left
      intro x _; simp only [Function.comp_apply]; omega
structure Codec (α : Type) where
  encode : α → Packet
  parse : Packet → Option α
  roundtrip : ∀ a, parse (encode a) = some a
/-- A roundtripping codec is injective: parsing is a left inverse, so no
two inputs collide on one packet (source `noCollision`). -/
theorem Codec.noCollision {α : Type} (c : Codec α) {x y : α}
    (e : c.encode x = c.encode y) : x = y :=
  Option.some.inj ((c.roundtrip x).symm.trans ((congrArg c.parse e).trans (c.roundtrip y)))
end PacketGrammar

/-! ## 5. Partial descent with explicit NON_DESCENT
Source: Supplement.B0.SymbolGame ExtendedMark/DescentResult/up/downScoped/
downScoped_up_roundtrip/downScoped_ext_non_descent (Supplement.lean:620-641),
generalized from String marks to any DecidableEq carrier. Kernel Section
covers exact-image descent; this is the scoped variant where descent is
licensed only for marks declared old, and refusal is a value, not absence. -/
namespace PartialDescent
inductive ExtendedMark (α : Type) where
  | old : α → ExtendedMark α
  | ext : String → ExtendedMark α deriving DecidableEq, Repr
inductive DescentResult (α : Type) where
  | recovered : α → DescentResult α
  | NON_DESCENT : DescentResult α deriving DecidableEq, Repr
def up {α : Type} (x : α) : ExtendedMark α := .old x
def downScoped {α : Type} [DecidableEq α] (oldMarks : List α) :
    ExtendedMark α → DescentResult α
  | .old x => if x ∈ oldMarks then .recovered x else .NON_DESCENT
  | .ext _ => .NON_DESCENT
theorem downScoped_up_roundtrip {α : Type} [DecidableEq α]
    (oldMarks : List α) (x : α) (h : x ∈ oldMarks) :
    downScoped oldMarks (up x) = .recovered x := by
  simp [downScoped, up, h]
theorem downScoped_ext_non_descent {α : Type} [DecidableEq α]
    (oldMarks : List α) (name : String) :
    downScoped oldMarks (.ext name : ExtendedMark α) = .NON_DESCENT := rfl
/-- Descent succeeds exactly on declared-old marks: the refusal set is
characterized, not merely sampled. -/
theorem downScoped_recovered_iff {α : Type} [DecidableEq α]
    (oldMarks : List α) (m : ExtendedMark α) (x : α) :
    downScoped oldMarks m = .recovered x ↔ m = .old x ∧ x ∈ oldMarks := by
  cases m with
  | ext name => simp [downScoped]
  | old y =>
    by_cases hy : y ∈ oldMarks
    · simp only [downScoped, hy, if_true]
      constructor
      · intro h; injection h with h'; exact ⟨by rw [h'], h' ▸ hy⟩
      · rintro ⟨h1, -⟩; injection h1 with h2; rw [h2]
    · simp only [downScoped, hy, if_false]
      constructor
      · intro h; cases h
      · rintro ⟨h1, h2⟩; injection h1 with h3; exact absurd (h3 ▸ h2) hy
end PartialDescent

/-! ## 6. Constructive vs classical factorization; admitted decoder; protected distinction
Source: SymbolGame.lean decodeWithSection/decode_with_section_correct
(250-259), hasCollision/has_collision_iff (275-300),
Refinement.joint_coarsest/all_boolean_demands_iff_injective (690-720),
Refinement.Constructible/closure_invariant/target_not_in_V (724-772).
Kernel ProjectionFidelity proves factorization via Classical.choose and
decoder uniqueness; NOT in kernel: the choice-free section decoder, the
decidable finite collision checker with iff, joint-coarsest, the
all-Boolean-demands injectivity criterion (protected distinction: a
report that must answer every future Boolean demand forgets nothing),
and the constructor-closure invariant obstruction. -/
namespace Factorization
variable {X Report Result : Type}
def Obstructs (report : X → Report) (query : X → Result) (x y : X) : Prop :=
  report x = report y ∧ query x ≠ query y
def FiberConstant (report : X → Report) (query : X → Result) : Prop :=
  ∀ x y, report x = report y → query x = query y
def Realized (report : X → Report) := { r : Report // ∃ x, report x = r }
def realized (report : X → Report) (x : X) : Realized report := ⟨report x, x, rfl⟩
def Decodes (report : X → Report) (query : X → Result)
    (decode : Realized report → Result) : Prop :=
  ∀ x, decode (realized report x) = query x
/-- Constructive decoder from an admitted section: no choice is used;
the section is supplied data and correctness needs only fiber-constancy. -/
def decodeWithSection (report : X → Report) (query : X → Result)
    (sectionMap : Realized report → X) : Realized report → Result :=
  fun r => query (sectionMap r)
theorem decode_with_section_correct (report : X → Report) (query : X → Result)
    (constant : FiberConstant report query) (sectionMap : Realized report → X)
    (rightInverse : ∀ r, report (sectionMap r) = r.val) :
    Decodes report query (decodeWithSection report query sectionMap) :=
  fun x => constant _ _ (rightInverse (realized report x))
/-- Decidable finite obstruction checker: compares each row only with
later rows, yet decides the all-pairs obstruction existence. -/
def hasCollision [DecidableEq Report] [DecidableEq Result]
    (rows : List X) (report : X → Report) (query : X → Result) : Bool :=
  match rows with
  | [] => false
  | x :: rest =>
    rest.any (fun y => decide (report x = report y ∧ query x ≠ query y)) ||
      hasCollision rest report query
theorem has_collision_iff [DecidableEq Report] [DecidableEq Result]
    (rows : List X) (report : X → Report) (query : X → Result) :
    hasCollision rows report query = true ↔
      ∃ x ∈ rows, ∃ y ∈ rows, Obstructs report query x y := by
  induction rows with
  | nil => simp [hasCollision]
  | cons x rows ih =>
    rw [hasCollision, Bool.or_eq_true, List.any_eq_true, ih]
    simp only [decide_eq_true_eq, List.mem_cons, Obstructs]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨a, ha, b, hb, h⟩)
      · exact ⟨x, Or.inl rfl, y, Or.inr hy, h⟩
      · exact ⟨a, Or.inr ha, b, Or.inr hb, h⟩
    · rintro ⟨a, rfl | ha, b, rfl | hb, h⟩
      · exact False.elim (h.2 rfl)
      · exact Or.inl ⟨b, hb, h⟩
      · exact Or.inl ⟨a, ha, h.1.symm, Ne.symm h.2⟩
      · exact Or.inr ⟨a, ha, b, hb, h⟩
/-- No collision on the finite row list iff the query is fiber-constant
on those rows: the checker is a complete finite decision procedure. -/
theorem hasCollision_false_iff [DecidableEq Report] [DecidableEq Result]
    (rows : List X) (report : X → Report) (query : X → Result) :
    hasCollision rows report query = false ↔
      ∀ x ∈ rows, ∀ y ∈ rows, report x = report y → query x = query y := by
  constructor
  · intro h x hx y hy hrep
    by_cases hne : query x = query y
    · exact hne
    · have : hasCollision rows report query = true :=
        (has_collision_iff rows report query).mpr ⟨x, hx, y, hy, hrep, hne⟩
      rw [h] at this; exact Bool.noConfusion this
  · intro h
    cases hc : hasCollision rows report query with
    | false => rfl
    | true =>
      obtain ⟨x, hx, y, hy, hrep, hne⟩ := (has_collision_iff rows report query).mp hc
      exact False.elim (hne (h x hx y hy hrep))
def joint {P Q : Type} (p : X → P) (q : X → Q) : X → P × Q :=
  fun x => (p x, q x)
/-- Joint report is coarsest common refinement for fiber-constancy:
anything constant on `s`-fibers componentwise is constant jointly. -/
theorem joint_coarsest {P Q S : Type} (p : X → P) (q : X → Q) (s : X → S)
    (hp : FiberConstant s p) (hq : FiberConstant s q) :
    FiberConstant s (joint p q) :=
  fun x y h => Prod.ext (hp x y h) (hq x y h)
/-- Protected distinction criterion: a report answers every future
Boolean demand iff it is injective -- no distinct pair may be forgotten. -/
theorem all_boolean_demands_iff_injective [DecidableEq X] (p : X → Report) :
    (∀ q : X → Bool, FiberConstant p q) ↔ (∀ x y, p x = p y → x = y) := by
  constructor
  · intro h x y same
    have distinguish := h (fun z => decide (z = x)) x y same
    by_cases e : x = y
    · exact e
    · simp [Ne.symm e] at distinguish
  · intro h q x y same
    exact congrArg q (h x y same)
abbrev Profile := Nat × Nat × Nat
def profileAdd (a b : Profile) : Profile := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def profileMul (a b : Profile) : Profile := (a.1 * b.1, a.2.1 * b.2.1, a.2.2 * b.2.2)
inductive Constructible (generators : Profile → Prop) : Profile → Prop where
  | zero : Constructible generators (0, 0, 0)
  | one : Constructible generators (1, 1, 1)
  | generator {x : Profile} : generators x → Constructible generators x
  | plus {x y : Profile} : Constructible generators x → Constructible generators y →
      Constructible generators (profileAdd x y)
  | times {x y : Profile} : Constructible generators x → Constructible generators y →
      Constructible generators (profileMul x y)
/-- Universal preservation: any invariant of the generators closed under
the constructors holds of everything constructible. This is the
obstruction-certificate pattern for constructor closures. -/
theorem closure_invariant (G I : Profile → Prop)
    (hz : I (0, 0, 0)) (ho : I (1, 1, 1)) (hg : ∀ x, G x → I x)
    (ha : ∀ x y, I x → I y → I (profileAdd x y))
    (hm : ∀ x y, I x → I y → I (profileMul x y)) {x : Profile}
    (built : Constructible G x) : I x := by
  induction built with
  | zero => exact hz
  | one => exact ho
  | generator h => exact hg _ h
  | plus _ _ hx hy => exact ha _ _ hx hy
  | times _ _ hx hy => exact hm _ _ hx hy
def SameParity (x : Profile) : Prop := x.1 % 2 = x.2.1 % 2
instance (x : Profile) : Decidable (SameParity x) :=
  inferInstanceAs (Decidable (x.1 % 2 = x.2.1 % 2))
theorem parity_add (x y : Profile) (hx : SameParity x) (hy : SameParity y) :
    SameParity (profileAdd x y) := by
  change (x.1 + y.1) % 2 = (x.2.1 + y.2.1) % 2
  unfold SameParity at hx hy
  rw [Nat.add_mod x.1 y.1 2, Nat.add_mod x.2.1 y.2.1 2, hx, hy]
theorem parity_mul (x y : Profile) (hx : SameParity x) (hy : SameParity y) :
    SameParity (profileMul x y) := by
  change (x.1 * y.1) % 2 = (x.2.1 * y.2.1) % 2
  unfold SameParity at hx hy
  rw [Nat.mul_mod x.1 y.1 2, Nat.mul_mod x.2.1 y.2.1 2, hx, hy]
def doubledGenerators (x : Profile) : Prop :=
  x = (2, 0, 0) ∨ x = (0, 2, 0) ∨ x = (0, 0, 2)
/-- The unit profile is not constructible from doubled generators:
parity is the obstruction certificate (source `target_not_in_V`). -/
theorem unit_not_constructible_from_doubled :
    ¬ Constructible doubledGenerators (0, 1, 0) := by
  intro built
  have allG : ∀ x, doubledGenerators x → SameParity x := by
    intro x h
    rcases h with h | h | h <;> subst x <;> decide
  have parity := closure_invariant doubledGenerators SameParity
    (by decide) (by decide) allG parity_add parity_mul built
  exact (by decide : ¬ SameParity (0, 1, 0)) parity
end Factorization

/-! ## 7. MSS tower / staged diagonal and refusal escape
Source: SymbolGame.lean LAWVERE.FiniteLiftAndChain.towerEval/
towerEval_stage_diagonal_escaped/towerEval_union_still_misses_global_diagonal
(12232-12249, via Core.diagonal_not_represented, inlined here) and
EscapesAndCosts.optNot/optNot_unique_fixed/refusal_diagonal_forces_none/
no_boolean_decoder_commuting_with_optNot (12258-12285). Kernel
SymbolGame diagonal_nonDescent is a finite fixture, not the staged tower. -/
namespace Tower
theorem diagonal_not_represented {A Y : Type} (E : A → A → Y)
    (twist : Y → Y) (hfree : ∀ y, twist y ≠ y) :
    ¬ ∃ a, ∀ x, E a x = twist (E x x) := by
  rintro ⟨a, ha⟩
  exact hfree (E a a) (ha a).symm
/-- Staged tower: row `n+2` represents stage `n`'s diagonal on old columns. -/
def towerEval (r c : Nat) : Bool :=
  match r with
  | 0 => false
  | 1 => true
  | k + 2 => if _h : c < k + 2 then !(towerEval c c) else false
termination_by r
theorem towerEval_stage_diagonal_escaped (n x : Nat) (hx : x < n + 2) :
    towerEval (n + 2) x = !(towerEval x x) := by
  rw [towerEval]; simp [hx]
/-- Every finite stage's diagonal is escaped at the next stage, yet the
total union still misses its global diagonal: no finite-stage success
promotes to a completion certificate. -/
theorem towerEval_union_still_misses_global_diagonal :
    ¬ (∃ a : Nat, ∀ x : Nat, towerEval a x = !(towerEval x x)) :=
  diagonal_not_represented towerEval (fun b => !b) (fun b => by cases b <;> decide)
def optNot : Option Bool → Option Bool
  | none => none
  | some b => some (!b)
theorem optNot_unique_fixed (y : Option Bool) : optNot y = y ↔ y = none := by
  cases y with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some b => cases b <;> simp [optNot]
/-- Refusal escape: a table representing its own optNot-diagonal must
refuse (`none`) at the diagonal entry. -/
theorem refusal_diagonal_forces_none {A : Type}
    (E : A → A → Option Bool) (a : A)
    (hrepr : ∀ x : A, E a x = optNot (E x x)) : E a a = none :=
  (optNot_unique_fixed (E a a)).mp (hrepr a).symm
/-- No total Boolean decoder preserves the complement twist across the
refusal fixed point: admitted decoders cannot totalize refusal. -/
theorem no_boolean_decoder_commuting_with_optNot :
    ¬ (∃ dec : Option Bool → Bool, ∀ y : Option Bool, dec (optNot y) = !(dec y)) := by
  intro ⟨dec, hcomm⟩
  have h := hcomm none
  dsimp only [optNot] at h
  cases hval : dec none <;> simp [hval] at h
end Tower

/-! ## 8. Signed presentations, involution pairing, odd-cycle obstruction
Source: repo DiscreteCochainRetractionAndInvolutions.lean SignGate/
InvolutionWitness/pair_cancellation/odd_cycle_c3_sign_obstruction
(442-482) and NormalForms MeronInvolutionWitness/micnf_paired_cancels
(2123-2150, DRAFT in source). Kernel has signNF/sign mul only.
ACTIVATED-DRAFT form: paired signed sum cancels exactly. -/
namespace Signed
/-- Fixed-point-free sign-reversing weight-preserving involution on a
finite list of configurations: paired contributions cancel in pairs. -/
structure Pairing (α : Type) where
  weight : α → Nat
  sign : α → Bool
  xi : α → α
  involutive : ∀ x, xi (xi x) = x
  fixedPointFree : ∀ x, xi x ≠ x
  signReversing : ∀ x, sign (xi x) = !(sign x)
  weightPreserving : ∀ x, weight (xi x) = weight x
def signedVal (w : Nat) (s : Bool) : Int :=
  match s with | true => Int.ofNat w | false => -(Int.ofNat w)
theorem signedVal_pair_cancel {α : Type} (P : Pairing α) (x : α) :
    signedVal (P.weight x) (P.sign x) +
      signedVal (P.weight (P.xi x)) (P.sign (P.xi x)) = 0 := by
  rw [P.weightPreserving x, P.signReversing x]
  cases h : P.sign x <;> simp [signedVal] <;> omega
/-- Sum over an explicit list of pairs (x, xi x) is exactly zero. -/
theorem paired_sum_zero {α : Type} (P : Pairing α) (xs : List α) :
    (xs.map fun x => signedVal (P.weight x) (P.sign x) +
      signedVal (P.weight (P.xi x)) (P.sign (P.xi x))).foldl (· + ·) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [signedVal_pair_cancel P x]
    have h := ih
    clear ih
    induction xs with
    | nil => rfl
    | cons y ys ihy =>
      simp only [List.map_cons, List.foldl_cons] at h ⊢
      rw [signedVal_pair_cancel P y] at h ⊢
      exact ihy h
/-- Odd cycle sign obstruction (C3 form): three gauge signs around a
triangle cannot all be `-1` under a vertex signing, since the product of
edge signs around any cycle is `+1` (source odd_cycle_c3_sign_obstruction). -/
theorem odd_cycle_c3_sign_obstruction (a b c : Int)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hprod : a * b * c = 1) : ¬ (a = -1 ∧ b = -1 ∧ c = -1) := by
  rintro ⟨rfl, rfl, rfl⟩
  exact absurd hprod (by decide)
/-- Vertex signs induce edge signs whose cycle product is +1: a signing
exists only if the prescribed cycle product is +1. -/
theorem cycle_product_of_vertex_signs (sa sb sc : Int)
    (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1) (hc : sc = 1 ∨ sc = -1) :
    (sa * sb) * (sb * sc) * (sc * sa) = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rfl
end Signed

/-! ## 9. Nonabelian holonomy (theme formalization; source module unfetched)
PFP010NonabelianHolonomy.lean could not be fetched (429 hard stop,
REPORT_C); OmegaEngine.lean:2702 registers only the theme name
"nonabelian_lattice_holonomy". The following is a NEW core-only
formalization of that named theme, not a port of source declarations:
holonomy as ordered product in an arbitrary monoid, where order matters
(unlike kernel Discrete.holonomy, an Int sum). -/
namespace Holonomy
structure Monoid' (α : Type) where
  one : α
  mul : α → α → α
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
def holonomy {α : Type} (M : Monoid' α) : List α → α
  | [] => M.one
  | x :: xs => M.mul x (holonomy M xs)
/-- Holonomy composes over walk concatenation, in order. -/
theorem holonomy_append {α : Type} (M : Monoid' α) (xs ys : List α) :
    holonomy M (xs ++ ys) = M.mul (holonomy M xs) (holonomy M ys) := by
  induction xs with
  | nil => simp [holonomy, M.one_mul]
  | cons x xs ih => simp [holonomy, ih, M.mul_assoc]
/-- Flatness is preserved under composition. -/
theorem holonomy_flat_compose {α : Type} (M : Monoid' α) {xs ys : List α}
    (hx : holonomy M xs = M.one) (hy : holonomy M ys = M.one) :
    holonomy M (xs ++ ys) = M.one := by
  rw [holonomy_append, hx, hy, M.mul_one]
/-- Gauge transformation conjugates holonomy when inverses exist:
declared as data, no group axioms smuggled in. -/
structure Group' (α : Type) extends Monoid' α where
  inv : α → α
  mul_inv : ∀ a, mul a (inv a) = one
  inv_mul : ∀ a, mul (inv a) a = one
theorem holonomy_conjugate {α : Type} (G : Group' α) (g h : α) :
    G.mul (G.mul g h) (G.inv g) = G.one ↔ h = G.one := by
  constructor
  · intro heq
    have h1 : G.mul (G.inv g) (G.mul (G.mul g h) (G.inv g)) =
        G.mul (G.inv g) G.one := congrArg (G.mul (G.inv g)) heq
    rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul] at h1
    have h2 : G.mul h (G.inv g) = G.inv g := by
      rw [h1, G.mul_one]
    have h3 : G.mul (G.mul h (G.inv g)) g = G.mul (G.inv g) g :=
      congrArg (fun z => G.mul z g) h2
    rw [G.mul_assoc, G.inv_mul, G.mul_one] at h3
    exact h3
  · intro h; rw [h, G.mul_one, G.mul_inv]
/-- Nonabelian witness: holonomy genuinely depends on step order.
Free-ish concrete monoid: functions Bool → Bool under composition. -/
def funMonoid : Monoid' (Bool → Bool) where
  one := id
  mul f g := f ∘ g
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
example : holonomy funMonoid [(fun _ => true), (fun b => !b)] ≠
    holonomy funMonoid [(fun b => !b), (fun _ => true)] := by
  intro h
  have := congrFun h false
  simp [holonomy, funMonoid] at this
end Holonomy
end Ana051.Recovered
