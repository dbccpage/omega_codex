/-!
# Aleph.«0.4.4.0.23.Core»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/Core.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/
/-!
# One Way of Seeing — core: stagings, counting cost, probes, receipts

Lean 4.33.0 core only. Scalars are `Int`; rational quantities enter with cleared
denominators. A staging on a sector type `S` is a map `S → Int`. Two sectors are
the type `Bool` (`false` = sector 1, `true` = sector 2).

Slices: S1 (counting cost forced by disjoint-support additivity and symmetry on a
declared finite sector list), S2 (the two-sector counting account and its readout
tables), S3 (one-way independence), S6 (reducible bookkeeping), and the native
dual bound for probes on a sector list.
-/

namespace OmegaCodex.Core

/-! ## Scalars and stagings -/

/-- Absolute value as an `Int`-valued map, decided by the sign test. -/
def iabs (z : Int) : Int := if 0 ≤ z then z else -z

/-- A staging on the sector type `S`: one scalar per sector. -/
abbrev Staging (S : Type) := S → Int

def vadd {S : Type} (u v : Staging S) : Staging S := fun i => u i + v i
def vsub {S : Type} (u v : Staging S) : Staging S := fun i => u i - v i
def vneg {S : Type} (u : Staging S) : Staging S := fun i => - u i
def vsmul {S : Type} (t : Int) (u : Staging S) : Staging S := fun i => t * u i
def vzero {S : Type} : Staging S := fun _ => 0

/-- The two-sector comparison: the shared part and the differing part. -/
def comparison {S : Type} (u v : Staging S) : Staging S × Staging S := (vadd u v, vsub u v)

/-! ### Identities between stagings (each by extensionality and linear arithmetic) -/

theorem vadd_comm {S : Type} (u v : Staging S) : vadd u v = vadd v u := by
  funext i; simp only [vadd]; omega

theorem vsub_eq_neg_vsub {S : Type} (u v : Staging S) : vsub u v = vneg (vsub v u) := by
  funext i; simp only [vsub, vneg]; omega

theorem vsub_eq_vadd_vneg {S : Type} (u v : Staging S) : vsub u v = vadd u (vneg v) := by
  funext i; simp only [vsub, vadd, vneg]; omega

theorem vadd_vzero {S : Type} (u : Staging S) : vadd u vzero = u := by
  funext i; simp only [vadd, vzero]; omega

theorem vsub_vzero {S : Type} (u : Staging S) : vsub u vzero = u := by
  funext i; simp only [vsub, vzero]; omega

theorem vzero_vadd {S : Type} (v : Staging S) : vadd vzero v = v := by
  funext i; simp only [vadd, vzero]; omega

theorem vzero_vsub {S : Type} (v : Staging S) : vsub vzero v = vneg v := by
  funext i; simp only [vsub, vzero, vneg]; omega

theorem vadd_self {S : Type} (w : Staging S) : vadd w w = vsmul 2 w := by
  funext i; simp only [vadd, vsmul]; omega

theorem vsub_self {S : Type} (w : Staging S) : vsub w w = vzero := by
  funext i; simp only [vsub, vzero]; omega

theorem vadd_vneg_self {S : Type} (x : Staging S) : vadd x (vneg x) = vzero := by
  funext i; simp only [vadd, vneg, vzero]; omega

theorem vadd_vsub_self {S : Type} (u v : Staging S) :
    vadd (vadd u v) (vsub u v) = vsmul 2 u := by
  funext i; simp only [vadd, vsub, vsmul]; omega

theorem vsub_vadd_vsub {S : Type} (u v : Staging S) :
    vsub (vadd u v) (vsub u v) = vsmul 2 v := by
  funext i; simp only [vadd, vsub, vsmul]; omega

theorem vadd_vadd_right {S : Type} (w z : Staging S) :
    vadd (vadd w z) z = vadd w (vsmul 2 z) := by
  funext i; simp only [vadd, vsmul]; omega

theorem vsub_vadd_right {S : Type} (w z : Staging S) : vsub (vadd w z) z = w := by
  funext i; simp only [vadd, vsub]; omega

theorem vadd_vsub_right {S : Type} (w z : Staging S) : vadd (vsub w z) z = w := by
  funext i; simp only [vadd, vsub]; omega

theorem vsub_vsub_right {S : Type} (w z : Staging S) :
    vsub (vsub w z) z = vsub w (vsmul 2 z) := by
  funext i; simp only [vsub, vsmul]; omega

theorem vadd_vadd_vadd {S : Type} (x y z : Staging S) :
    vadd (vadd x z) (vadd y z) = vadd (vadd x y) (vsmul 2 z) := by
  funext i; simp only [vadd, vsmul]; omega

theorem vsub_vadd_vadd {S : Type} (x y z : Staging S) :
    vsub (vadd x z) (vadd y z) = vsub x y := by
  funext i; simp only [vadd, vsub]; omega

theorem vadd_vsub_vsub {S : Type} (x y z : Staging S) :
    vadd (vsub x z) (vsub y z) = vsub (vadd x y) (vsmul 2 z) := by
  funext i; simp only [vadd, vsub, vsmul]; omega

theorem vsub_vsub_vsub {S : Type} (x y z : Staging S) :
    vsub (vsub x z) (vsub y z) = vsub x y := by
  funext i; simp only [vsub]; omega

theorem vsmul_zero_cast {S : Type} (u : Staging S) : vsmul ((0 : Nat) : Int) u = vzero := by
  funext i
  show ((0 : Nat) : Int) * u i = 0
  have h : ((0 : Nat) : Int) = 0 := by omega
  rw [h, Int.zero_mul]

theorem vsmul_succ {S : Type} (n : Nat) (u : Staging S) :
    vsmul ((n + 1 : Nat) : Int) u = vadd (vsmul (n : Int) u) u := by
  funext i
  show ((n + 1 : Nat) : Int) * u i = (n : Int) * u i + u i
  have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [h, Int.add_mul, Int.one_mul]

theorem vsmul_neg {S : Type} (t : Int) (u : Staging S) : vsmul (-t) u = vneg (vsmul t u) := by
  funext i
  show -t * u i = -(t * u i)
  exact Int.neg_mul t (u i)

theorem four_sq (x : Int) : 2 * x * (2 * x) = 4 * (x * x) := by
  rw [Int.mul_assoc, Int.mul_comm x (2 * x), Int.mul_assoc 2 x x, ← Int.mul_assoc]
  omega

/-! ## S1: the counting cost is forced on a declared finite sector list -/

/-- The staging of one cut on sector `i`. -/
def unitStage {S : Type} [DecidableEq S] (i : S) : Staging S := fun j => if j = i then 1 else 0

/-- `u` vanishes outside the declared list. -/
def SupportedOn {S : Type} (L : List S) (u : Staging S) : Prop := ∀ j, j ∉ L → u j = 0

def DisjointSupport {S : Type} (u v : Staging S) : Prop := ∀ j, u j = 0 ∨ v j = 0

def DisjointAdditive {S : Type} (c : Staging S → Int) : Prop :=
  ∀ u v, DisjointSupport u v → c (vadd u v) = c u + c v

def NonnegHomogeneous {S : Type} (c : Staging S → Int) : Prop :=
  ∀ (k : Int) (u : Staging S), 0 ≤ k → c (vsmul k u) = k * c u

def SignSymmetric {S : Type} (c : Staging S → Int) : Prop := ∀ u, c (vneg u) = c u

/-- A declared sector list without repeats. -/
def NoRepeat {S : Type} : List S → Prop
  | [] => True
  | i :: L => i ∉ L ∧ NoRepeat L

/-- The counting cost with weights read off the cost on single cuts. -/
def weightedCount {S : Type} [DecidableEq S] (c : Staging S → Int) :
    List S → Staging S → Int
  | [], _ => 0
  | i :: L, u => c (unitStage i) * iabs (u i) + weightedCount c L u

theorem cost_vzero {S : Type} (c : Staging S → Int) (hA : DisjointAdditive c) :
    c vzero = 0 := by
  have h := hA vzero vzero (fun _ => Or.inl rfl)
  rw [vadd_vzero] at h
  omega

theorem cost_head {S : Type} [DecidableEq S] (c : Staging S → Int)
    (hH : NonnegHomogeneous c) (hS : SignSymmetric c) (x : Int) (i : S) :
    c (vsmul x (unitStage i)) = c (unitStage i) * iabs x := by
  unfold iabs
  split
  · rename_i h
    rw [hH x (unitStage i) h, Int.mul_comm]
  · rename_i h
    have hx : 0 ≤ -x := by omega
    have h1 : vsmul x (unitStage i) = vneg (vsmul (-x) (unitStage i)) := by
      funext j
      show x * unitStage i j = -(-x * unitStage i j)
      rw [Int.neg_mul, Int.neg_neg]
    rw [h1, hS, hH (-x) (unitStage i) hx, Int.mul_comm]

theorem decompose {S : Type} [DecidableEq S] (u : Staging S) (i : S) :
    u = vadd (vsmul (u i) (unitStage i)) (fun j => if j = i then 0 else u j) := by
  funext j
  show u j = u i * (if j = i then 1 else 0) + (if j = i then 0 else u j)
  by_cases h : j = i
  · rw [if_pos h, if_pos h, h, Int.mul_one, Int.add_zero]
  · rw [if_neg h, if_neg h, Int.mul_zero, Int.zero_add]

theorem disjoint_head_rest {S : Type} [DecidableEq S] (u : Staging S) (i : S) :
    DisjointSupport (vsmul (u i) (unitStage i)) (fun j => if j = i then 0 else u j) := by
  intro j
  by_cases h : j = i
  · right
    show (if j = i then 0 else u j) = 0
    rw [if_pos h]
  · left
    show u i * (if j = i then 1 else 0) = 0
    rw [if_neg h, Int.mul_zero]

theorem supported_rest {S : Type} [DecidableEq S] (L : List S) (i : S) (u : Staging S)
    (hu : SupportedOn (i :: L) u) :
    SupportedOn L (fun j => if j = i then 0 else u j) := by
  intro j hj
  show (if j = i then 0 else u j) = 0
  by_cases h : j = i
  · rw [if_pos h]
  · rw [if_neg h]
    apply hu
    intro hmem
    rcases List.mem_cons.mp hmem with h' | h'
    · exact h h'
    · exact hj h'

theorem weightedCount_congr {S : Type} [DecidableEq S] (c : Staging S → Int) :
    ∀ (L : List S) (u v : Staging S), (∀ j, j ∈ L → u j = v j) →
      weightedCount c L u = weightedCount c L v
  | [], _, _, _ => rfl
  | i :: L, u, v, h => by
      show c (unitStage i) * iabs (u i) + weightedCount c L u =
        c (unitStage i) * iabs (v i) + weightedCount c L v
      rw [h i List.mem_cons_self,
        weightedCount_congr c L u v (fun j hj => h j (List.mem_cons_of_mem i hj))]

/-- S1. Disjoint-support additivity, nonnegative homogeneity and sign symmetry force
the counting cost on every staging supported on a declared repeat-free sector list;
the weights are `c (unitStage i)`. -/
theorem counting_cost_forced {S : Type} [DecidableEq S] (c : Staging S → Int)
    (hA : DisjointAdditive c) (hH : NonnegHomogeneous c) (hS : SignSymmetric c) :
    ∀ (L : List S), NoRepeat L → ∀ u : Staging S, SupportedOn L u →
      c u = weightedCount c L u
  | [], _, u, hu => by
      have hz : u = vzero := by
        funext j
        exact hu j (fun h => nomatch h)
      show c u = 0
      rw [hz, cost_vzero c hA]
  | i :: L, hN, u, hu => by
      have hNL : i ∉ L ∧ NoRepeat L := hN
      have hdec := decompose u i
      have hadd := hA _ _ (disjoint_head_rest u i)
      have ih := counting_cost_forced c hA hH hS L hNL.2 _ (supported_rest L i u hu)
      have hcongr :
          weightedCount c L (fun j => if j = i then 0 else u j) = weightedCount c L u := by
        apply weightedCount_congr c L
        intro j hj
        have hji : j ≠ i := fun h => hNL.1 (h ▸ hj)
        exact if_neg hji
      have h1 : c u =
          c (vsmul (u i) (unitStage i)) + c (fun j => if j = i then 0 else u j) := by
        rw [← hadd, ← hdec]
      show c u = c (unitStage i) * iabs (u i) + weightedCount c L u
      rw [h1, cost_head c hH hS, ih, hcongr]

/-- S1 (weights). A cost invariant under a relabeling `σ` with inverse `τ` has equal
weights along the orbit: `c (unitStage (τ i)) = c (unitStage i)`. -/
theorem weight_equal_along_relabeling {S : Type} [DecidableEq S] (c : Staging S → Int)
    (σ τ : S → S) (hτσ : ∀ j, τ (σ j) = j) (hστ : ∀ j, σ (τ j) = j)
    (hinv : ∀ u, c (fun j => u (σ j)) = c u) (i : S) :
    c (unitStage (τ i)) = c (unitStage i) := by
  have h : (fun j => unitStage i (σ j)) = unitStage (τ i) := by
    funext j
    show (if σ j = i then 1 else 0) = (if j = τ i then 1 else 0)
    by_cases hj : j = τ i
    · have hσ : σ j = i := by rw [hj, hστ]
      rw [if_pos hσ, if_pos hj]
    · have hσ : ¬ σ j = i := fun h' => hj (by rw [← h', hτσ])
      rw [if_neg hσ, if_neg hj]
  rw [← h, hinv]

/-! ## Probes on a declared sector list: the dual bound -/

theorem sector_bound (z x w : Int) (hz : iabs z ≤ w) : z * x ≤ w * iabs x := by
  unfold iabs at hz ⊢
  split at hz <;> split
  · rename_i hzs hxs
    have h := Int.mul_nonneg (show 0 ≤ w - z by omega) hxs
    rw [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul] at h
    omega
  · rename_i hzs hxs
    have h := Int.mul_nonneg (show 0 ≤ w + z by omega) (show 0 ≤ -x by omega)
    rw [Int.mul_neg, Int.add_mul] at h
    rw [Int.mul_neg]
    omega
  · rename_i hzs hxs
    have h := Int.mul_nonneg (show 0 ≤ w - z by omega) hxs
    rw [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul] at h
    omega
  · rename_i hzs hxs
    have h := Int.mul_nonneg (show 0 ≤ w + z by omega) (show 0 ≤ -x by omega)
    rw [Int.mul_neg, Int.add_mul] at h
    rw [Int.mul_neg]
    omega

def pairingOn {S : Type} : List S → Staging S → Staging S → Int
  | [], _, _ => 0
  | i :: L, z, u => z i * u i + pairingOn L z u

def costOn {S : Type} (w : Staging S) : List S → Staging S → Int
  | [], _ => 0
  | i :: L, u => w i * iabs (u i) + costOn w L u

def ProbeBoundOn {S : Type} (w : Staging S) (L : List S) (z : Staging S) : Prop :=
  ∀ i, i ∈ L → iabs (z i) ≤ w i

/-- The dual bound on a declared sector list: a probe within the weights never reads
more than the counting cost (the list form of DER-51's certificate bound). -/
theorem pairingOn_le_costOn {S : Type} (w : Staging S) :
    ∀ (L : List S) (z u : Staging S), ProbeBoundOn w L z → pairingOn L z u ≤ costOn w L u
  | [], _, _, _ => Int.le_refl 0
  | i :: L, z, u, hz => by
      show z i * u i + pairingOn L z u ≤ w i * iabs (u i) + costOn w L u
      have h1 := sector_bound (z i) (u i) (w i) (hz i List.mem_cons_self)
      have h2 := pairingOn_le_costOn w L z u (fun j hj => hz j (List.mem_cons_of_mem i hj))
      omega

/-! ## S2: the two-sector counting account -/

def e1 : Staging Bool := fun b => cond b 0 1
def e2 : Staging Bool := fun b => cond b 1 0
def fplus : Staging Bool := fun _ => 1
def fminus : Staging Bool := fun b => cond b (-1) 1

def countCost (u : Staging Bool) : Int := iabs (u false) + iabs (u true)
def pairing (z u : Staging Bool) : Int := z false * u false + z true * u true
def ProbeBound (z : Staging Bool) : Prop := iabs (z false) ≤ 1 ∧ iabs (z true) ≤ 1

instance (z : Staging Bool) : Decidable (ProbeBound z) :=
  inferInstanceAs (Decidable (iabs (z false) ≤ 1 ∧ iabs (z true) ≤ 1))

/-- The readout sum `f u + f v + g u − g v` of two probes on two stagings. -/
def chsh (f g u v : Staging Bool) : Int := pairing f u + pairing f v + pairing g u - pairing g v

/-- Four times the readout table entry for correlator `e` and signs `a`, `b`. -/
def prob4 (e a b : Int) : Int := 1 + a * b * e

/-- The two-sector dual bound: a probe within the bound reads at most the cost. -/
theorem pairing_le_countCost (z u : Staging Bool) (hz : ProbeBound z) :
    pairing z u ≤ countCost u := by
  obtain ⟨hx, hy⟩ := hz
  have hx' : z false = 1 ∨ z false = 0 ∨ z false = -1 := by
    unfold iabs at hx; split at hx <;> omega
  have hy' : z true = 1 ∨ z true = 0 ∨ z true = -1 := by
    unfold iabs at hy; split at hy <;> omega
  unfold pairing countCost
  rcases hx' with h1 | h1 | h1 <;> rcases hy' with h2 | h2 | h2 <;> rw [h1, h2] <;>
    unfold iabs <;> split <;> split <;> omega

theorem countCost_e1 : countCost e1 = 1 := by decide
theorem countCost_e2 : countCost e2 = 1 := by decide
theorem countCost_fplus : countCost fplus = 2 := by decide
theorem countCost_fminus : countCost fminus = 2 := by decide
theorem probeBound_fplus : ProbeBound fplus := by decide
theorem probeBound_fminus : ProbeBound fminus := by decide

theorem pr_correlators :
    pairing fplus e1 = 1 ∧ pairing fminus e1 = 1 ∧ pairing fplus e2 = 1 ∧
      pairing fminus e2 = -1 := by
  decide

/-- S2. The counting account reaches the readout sum 4. -/
theorem pr_account_reaches_four : chsh fplus fminus e1 e2 = 4 := by decide

theorem prob4_normalized (e : Int) :
    prob4 e 1 1 + prob4 e 1 (-1) + prob4 e (-1) 1 + prob4 e (-1) (-1) = 4 := by
  simp only [prob4, Int.one_mul, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  omega

theorem prob4_marginal_left (e a : Int) : prob4 e a 1 + prob4 e a (-1) = 2 := by
  simp only [prob4, Int.mul_one, Int.mul_neg, Int.neg_mul]
  omega

theorem prob4_marginal_right (e b : Int) : prob4 e 1 b + prob4 e (-1) b = 2 := by
  simp only [prob4, Int.one_mul, Int.neg_mul]
  omega

theorem prob4_nonneg (e a b : Int) (he : iabs e ≤ 1) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) : 0 ≤ prob4 e a b := by
  unfold prob4
  unfold iabs at he
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [Int.one_mul, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.neg_neg] <;>
    split at he <;> omega

/-- S2. The basis defect of the counting account is `+4`. -/
theorem basis_defect_four :
    countCost (vadd e1 e2) * countCost (vadd e1 e2) +
        countCost (vsub e1 e2) * countCost (vsub e1 e2) -
      2 * (countCost e1 * countCost e1 + countCost e2 * countCost e2) = 4 := by
  decide

/-- S2. The comparison changes the total cost by a pair-dependent factor. -/
theorem comparison_changes_total :
    countCost e1 + countCost e2 = 2 ∧
    countCost (vadd e1 e2) + countCost (vsub e1 e2) = 4 ∧
    countCost fplus + countCost fminus = 4 ∧
    countCost (vadd fplus fminus) + countCost (vsub fplus fminus) = 4 := by
  decide

theorem countCost_double (u : Staging Bool) : countCost (vsmul 2 u) = 2 * countCost u := by
  show iabs (2 * u false) + iabs (2 * u true) = 2 * (iabs (u false) + iabs (u true))
  unfold iabs
  split <;> split <;> split <;> split <;> omega

/-- The counting capacity: the counting cost paired with its own full-cost reading. -/
def countCapacity (u : Staging Bool) : Int := countCost u * countCost u

theorem countCapacity_doubling (u : Staging Bool) :
    countCapacity (vsmul 2 u) = 4 * countCapacity u := by
  unfold countCapacity
  rw [countCost_double]
  exact four_sq (countCost u)

/-! ## S3: one-way independence under the counting cost -/

/-- `u` is independent of `v`: no rational multiple `a / b` of `v` lowers the cost of `u`. -/
def Independent2 (u v : Staging Bool) : Prop :=
  ∀ a b : Int, 0 < b → b * countCost u ≤ countCost (vadd (vsmul b u) (vsmul a v))

theorem e1_independent_of_fminus : Independent2 e1 fminus := by
  intro a b hb
  show b * countCost e1 ≤ iabs (b * 1 + a * 1) + iabs (b * 0 + a * -1)
  rw [countCost_e1]
  simp only [Int.mul_one, Int.mul_zero, Int.mul_neg, Int.zero_add]
  unfold iabs
  split <;> split <;> omega

theorem fminus_not_independent_of_e1 : ¬ Independent2 fminus e1 := by
  intro h
  exact absurd (h (-1) 1 (by decide)) (by decide)

/-- `e1` is read at full cost by every probe `(1, s)` with `iabs s ≤ 1`: no isolation. -/
theorem e1_certificate_family (s : Int) (hs : iabs s ≤ 1) :
    ProbeBound (fun b => cond b s 1) ∧ pairing (fun b => cond b s 1) e1 = countCost e1 := by
  refine ⟨⟨?_, hs⟩, ?_⟩
  · show iabs 1 ≤ 1
    decide
  · show 1 * 1 + s * 0 = countCost e1
    rw [Int.mul_zero, countCost_e1]
    decide

/-- `fminus` is read at full cost by one probe only. -/
theorem fminus_certificate_unique (z : Staging Bool) (hz : ProbeBound z)
    (h : pairing z fminus = countCost fminus) : z = fminus := by
  obtain ⟨hx, hy⟩ := hz
  rw [countCost_fminus] at h
  change z false * 1 + z true * -1 = 2 at h
  rw [Int.mul_one, Int.mul_neg, Int.mul_one] at h
  funext b
  cases b
  · show z false = 1
    unfold iabs at hx hy
    split at hx <;> split at hy <;> omega
  · show z true = -1
    unfold iabs at hx hy
    split at hx <;> split at hy <;> omega

/-! ## S6: reducible bookkeeping -/

def NonnegPair (y : Staging Bool) : Prop := 0 ≤ y false ∧ 0 ≤ y true

instance (y : Staging Bool) : Decidable (NonnegPair y) :=
  inferInstanceAs (Decidable (0 ≤ y false ∧ 0 ≤ y true))

/-- Nonnegative pairs are self-dual under the pairing. -/
theorem nonneg_pairs_self_dual (y : Staging Bool) :
    (∀ x : Staging Bool, NonnegPair x → 0 ≤ pairing x y) ↔ NonnegPair y := by
  constructor
  · intro h
    have h1 := h e1 (by decide)
    have h2 := h e2 (by decide)
    change 0 ≤ 1 * y false + 0 * y true at h1
    change 0 ≤ 0 * y false + 1 * y true at h2
    exact ⟨by omega, by omega⟩
  · rintro ⟨hy1, hy2⟩ x ⟨hx1, hx2⟩
    exact Int.add_nonneg (Int.mul_nonneg hx1 hy1) (Int.mul_nonneg hx2 hy2)

/-- A nonnegative pair splits into two nonnegative pairs with zero pairing. -/
theorem nonneg_pair_splits (y : Staging Bool) (hy : NonnegPair y) :
    NonnegPair (fun b => cond b 0 (y false)) ∧ NonnegPair (fun b => cond b (y true) 0) ∧
    y = vadd (fun b => cond b 0 (y false)) (fun b => cond b (y true) 0) ∧
    pairing (fun b => cond b 0 (y false)) (fun b => cond b (y true) 0) = 0 := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨⟨h1, by show (0 : Int) ≤ 0; decide⟩, ⟨by show (0 : Int) ≤ 0; decide, h2⟩, ?_, ?_⟩
  · funext b
    cases b
    · show y false = y false + 0
      omega
    · show y true = 0 + y true
      omega
  · show y false * 0 + 0 * y true = 0
    omega

theorem axis_of_unit_cost (p q : Int) (h : iabs p + iabs q = 1) :
    (p = 1 ∧ q = 0) ∨ (p = -1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = -1) := by
  unfold iabs at h
  if hp1 : p = 1 then
    exact Or.inl ⟨hp1, by split at h <;> split at h <;> omega⟩
  else if hp2 : p = -1 then
    exact Or.inr (Or.inl ⟨hp2, by split at h <;> split at h <;> omega⟩)
  else if hq1 : q = 1 then
    exact Or.inr (Or.inr (Or.inl ⟨by split at h <;> split at h <;> omega, hq1⟩))
  else
    exact Or.inr (Or.inr (Or.inr ⟨by split at h <;> split at h <;> omega, by split at h <;> split at h <;> omega⟩))

/-- The eight signed permutation pairs, from four cost values. -/
theorem signed_permutation_of_counting_invariant (p q r s : Int)
    (h1 : iabs p + iabs q = 1) (h2 : iabs r + iabs s = 1)
    (h3 : iabs (p + r) + iabs (q + s) = 2) (h4 : iabs (p + -r) + iabs (q + -s) = 2) :
    ((p = 1 ∨ p = -1) ∧ q = 0 ∧ r = 0 ∧ (s = 1 ∨ s = -1)) ∨
    (p = 0 ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧ s = 0) := by
  rcases axis_of_unit_cost p q h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases axis_of_unit_cost r s h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first
    | decide
    | (exact absurd h3 (by decide))
    | (exact absurd h4 (by decide))

/-- S6. An additive, sign-respecting, cost-preserving map of the two-sector counting
account sends `e1, e2` to a signed permutation pair. -/
theorem counting_symmetries_are_signed_permutations (T : Staging Bool → Staging Bool)
    (hT : ∀ u v, T (vadd u v) = vadd (T u) (T v)) (hN : ∀ u, T (vneg u) = vneg (T u))
    (hc : ∀ u, countCost (T u) = countCost u) :
    ((T e1 false = 1 ∨ T e1 false = -1) ∧ T e1 true = 0 ∧ T e2 false = 0 ∧
        (T e2 true = 1 ∨ T e2 true = -1)) ∨
    (T e1 false = 0 ∧ (T e1 true = 1 ∨ T e1 true = -1) ∧
        (T e2 false = 1 ∨ T e2 false = -1) ∧ T e2 true = 0) := by
  have h1 := hc e1
  have h2 := hc e2
  have h3 := hc (vadd e1 e2)
  have h4 := hc (vadd e1 (vneg e2))
  rw [hT] at h3
  rw [hT, hN] at h4
  have c1 : countCost e1 = 1 := by decide
  have c2 : countCost e2 = 1 := by decide
  have c3 : countCost (vadd e1 e2) = 2 := by decide
  have c4 : countCost (vadd e1 (vneg e2)) = 2 := by decide
  rw [c1] at h1
  rw [c2] at h2
  rw [c3] at h3
  rw [c4] at h4
  change iabs (T e1 false) + iabs (T e1 true) = 1 at h1
  change iabs (T e2 false) + iabs (T e2 true) = 1 at h2
  change iabs (T e1 false + T e2 false) + iabs (T e1 true + T e2 true) = 2 at h3
  change iabs (T e1 false + -T e2 false) + iabs (T e1 true + -T e2 true) = 2 at h4
  exact signed_permutation_of_counting_invariant _ _ _ _ h1 h2 h3 h4

/-! ### S6 negative control: additivity is not optional

The map below swaps `(2, 0) ↔ (1, 1)` and `(−2, 0) ↔ (−1, −1)` and fixes every other
staging. It is reversible, respects negation, and preserves the counting cost
everywhere, yet it is not additive, and it is not the map induced by any signed
permutation of sectors: it fixes `e1` and `e2` but moves `e1 + e1`. Hence the
classification `counting_symmetries_are_signed_permutations` needs `hT`. -/

/-- A two-sector staging from its two values (`false` = sector 1). -/
def mk2 (a b : Int) : Staging Bool := fun i => cond i b a

/-- The pair-level nonlinear involution. -/
def nlSwapPair (a b : Int) : Int × Int :=
  if a = 2 ∧ b = 0 then (1, 1)
  else if a = 1 ∧ b = 1 then (2, 0)
  else if a = -2 ∧ b = 0 then (-1, -1)
  else if a = -1 ∧ b = -1 then (-2, 0)
  else (a, b)

/-- The nonlinear involution on two-sector stagings. -/
def nlSwap (u : Staging Bool) : Staging Bool :=
  mk2 (nlSwapPair (u false) (u true)).1 (nlSwapPair (u false) (u true)).2

theorem staging_bool_ext {u v : Staging Bool} (h0 : u false = v false) (h1 : u true = v true) :
    u = v := by
  funext i
  cases i
  · exact h0
  · exact h1

theorem nlSwapPair_involutive (a b : Int) :
    nlSwapPair (nlSwapPair a b).1 (nlSwapPair a b).2 = (a, b) := by
  unfold nlSwapPair
  by_cases h1 : a = 2 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h1; decide
  by_cases h2 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h2; decide
  by_cases h3 : a = -2 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h3; decide
  by_cases h4 : a = -1 ∧ b = -1
  · obtain ⟨rfl, rfl⟩ := h4; decide
  simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-- The negative control is reversible: it is its own inverse. -/
theorem nlSwap_involutive (u : Staging Bool) : nlSwap (nlSwap u) = u := by
  have h := nlSwapPair_involutive (u false) (u true)
  apply staging_bool_ext
  · show (nlSwapPair (nlSwapPair (u false) (u true)).1 (nlSwapPair (u false) (u true)).2).1 = u false
    rw [h]
  · show (nlSwapPair (nlSwapPair (u false) (u true)).1 (nlSwapPair (u false) (u true)).2).2 = u true
    rw [h]

theorem nlSwapPair_neg (a b : Int) :
    nlSwapPair (-a) (-b) = (-(nlSwapPair a b).1, -(nlSwapPair a b).2) := by
  unfold nlSwapPair
  by_cases h1 : a = 2 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h1; decide
  by_cases h2 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h2; decide
  by_cases h3 : a = -2 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h3; decide
  by_cases h4 : a = -1 ∧ b = -1
  · obtain ⟨rfl, rfl⟩ := h4; decide
  have g1 : ¬ (-a = 2 ∧ -b = 0) := fun h => h3 ⟨by omega, by omega⟩
  have g2 : ¬ (-a = 1 ∧ -b = 1) := fun h => h4 ⟨by omega, by omega⟩
  have g3 : ¬ (-a = -2 ∧ -b = 0) := fun h => h1 ⟨by omega, by omega⟩
  have g4 : ¬ (-a = -1 ∧ -b = -1) := fun h => h2 ⟨by omega, by omega⟩
  simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg g1, if_neg g2, if_neg g3, if_neg g4]

/-- The negative control respects negation. -/
theorem nlSwap_vneg (u : Staging Bool) : nlSwap (vneg u) = vneg (nlSwap u) := by
  have h := nlSwapPair_neg (u false) (u true)
  apply staging_bool_ext
  · show (nlSwapPair (-u false) (-u true)).1 = -(nlSwapPair (u false) (u true)).1
    rw [h]
  · show (nlSwapPair (-u false) (-u true)).2 = -(nlSwapPair (u false) (u true)).2
    rw [h]

theorem nlSwapPair_cost (a b : Int) :
    iabs (nlSwapPair a b).1 + iabs (nlSwapPair a b).2 = iabs a + iabs b := by
  unfold nlSwapPair
  by_cases h1 : a = 2 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h1; decide
  by_cases h2 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h2; decide
  by_cases h3 : a = -2 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h3; decide
  by_cases h4 : a = -1 ∧ b = -1
  · obtain ⟨rfl, rfl⟩ := h4; decide
  simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-- The negative control preserves the counting cost on every staging. -/
theorem nlSwap_countCost (u : Staging Bool) : countCost (nlSwap u) = countCost u :=
  nlSwapPair_cost (u false) (u true)

/-- The negative control is not additive, fixes both basis stagings, and is therefore
not the map induced by any signed permutation of sectors. -/
theorem nlSwap_not_additive :
    nlSwap e1 = e1 ∧ nlSwap e2 = e2 ∧
      nlSwap (vadd e1 e1) ≠ vadd (nlSwap e1) (nlSwap e1) ∧
      nlSwap (vadd e1 e1) ≠ vadd e1 e1 := by
  refine ⟨staging_bool_ext (by decide) (by decide), staging_bool_ext (by decide) (by decide), ?_, ?_⟩
  · intro h
    have := congrFun h false
    exact absurd this (by decide)
  · intro h
    have := congrFun h false
    exact absurd this (by decide)

/-- The counting readout of `e1 + e1 = (2, 0)` is `(2/2, 0/2)`; after the negative
control it is `(1/2, 1/2)`, which no permutation of sectors produces from `(1, 0)`. -/
theorem nlSwap_changes_counting_readout :
    (iabs ((vadd e1 e1) false), iabs ((vadd e1 e1) true), countCost (vadd e1 e1)) = (2, 0, 2) ∧
    (iabs ((nlSwap (vadd e1 e1)) false), iabs ((nlSwap (vadd e1 e1)) true),
      countCost (nlSwap (vadd e1 e1))) = (1, 1, 2) := by
  decide

/-! ## Boundary B1, one sector: the third-order sum of `iabs` on nonnegative values -/

theorem iabs_of_nonneg {z : Int} (h : 0 ≤ z) : iabs z = z := by
  unfold iabs
  rw [if_pos h]

theorem iabs_third_order_sum_zero (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    iabs (x + y + z) - iabs (x + y) - iabs (x + z) - iabs (y + z) +
      iabs x + iabs y + iabs z = 0 := by
  rw [iabs_of_nonneg (show 0 ≤ x + y + z by omega), iabs_of_nonneg (show 0 ≤ x + y by omega),
    iabs_of_nonneg (show 0 ≤ x + z by omega), iabs_of_nonneg (show 0 ≤ y + z by omega),
    iabs_of_nonneg hx, iabs_of_nonneg hy, iabs_of_nonneg hz]
  omega

end OmegaCodex.Core
