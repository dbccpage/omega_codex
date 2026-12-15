import Init
import ChalmersCore

/-!
# WitnessedSecondEndErasure: Computation Shadow, Second-End Erasure & Grammar-vs-Charge Separation

Standalone Lean 4.33.0 module (`import Init`, `import ChalmersCore`, zero `Classical.choice`,
zero `sorry`, all public theorems within `{propext, Quot.sound}` and Theorem 1 strictly axiom-free `[]`).

Mechanizes constructively (`namespace Chalmers.WitnessedSecondEndErasure`):
1. `p_equals_np_iff_second_end_erasure` (`[]` — zero axioms):
   For any `DeclaredCalculus` and polynomial `Pairing`, `P` equals `NP` precisely when erasing a
   polynomially bounded second end from any polynomially checkable binary relation leaves a
   relation decidable in polynomial cost.
2. `fnModel_inP_and_inNP_iff_nonempty_decidablePred` (`0 Classical.choice`):
   In `fnModel` (admitting every function `BitWord → BitWord` and charging exact output length on
   every run with pairing `tpair`), both `InP` and `InNP` are constructively equivalent to host
   decidability `Nonempty (DecidablePred L)` while distinct occurrences and opposite answers stay
   distinct, so `PEqualsNP` holds in `fnModel`.
3. `boundedQuery_outputLength_inNP_not_inP` (`0 Classical.choice`):
   In `bqModel diagOracle` (admitting finite-AST adaptive bounded-query oracle programs over the
   same binary words, charging the **exact same output-length cost on every run** and using the
   **exact same pairing `tpair`**, satisfying all four calculus and pairing structures), the
   same-length witness language `L_diag` lies in `InNP` (1 oracle query, output-length charge `≤ 1`)
   yet lies outside `InP` by constructive finite-counting stage diagonalization (`q < 2^n`), while
   lying inside `InP fnModel`. Thus admitted program grammar and run charge are independent `Terms`
   choices.
4. `shared_first_end_section_exists_no_swap_equivariant_section` (`[]` — zero axioms):
   Two witnessed occurrences `o0, o1` sharing first end `()` (`occFst o0 = occFst o1`,
   `occSnd o0 ≠ occSnd o1`) under record-exchange involution `occSwap` preserve lift-existence
   (Fano Target 1) and admit deterministic sections, yet admit no `occSwap`-equivariant section
   (Fano Target 2).
5. `second_end_erasure_instantiates_core_obstruction_schema` (`[]` — zero axioms):
   Instantiates `Chalmers.Core.LocalGlobalObstructionSchema` and
   `Chalmers.Core.core_schema_fiber_constancy_iff` on second-end erasure.
-/

set_option autoImplicit false

namespace Chalmers.WitnessedSecondEndErasure

-- ============================================================================
-- 1. Declared Calculus, Polynomial Pairing & Axiom-Free Second-End Equivalence
-- ============================================================================

/-- Explicit polynomial budget `n ↦ c * (n + 1) ^ k`. -/
structure PolyBound where
  c : Nat
  k : Nat
  deriving DecidableEq, Repr

def PolyBound.eval (B : PolyBound) (n : Nat) : Nat :=
  B.c * (n + 1) ^ B.k

/-- Constructive declared calculus over word carrier `W`, keeping program grammar (`Prog`, `eval`,
    `comp`) and run charge (`cost`) as explicit independent fields. -/
structure DeclaredCalculus (W : Type) where
  size : W → Nat
  Prog : Type
  eval : Prog → W → W
  cost : Prog → W → Nat
  yes : W
  no : W
  no_ne_yes : no ≠ yes
  noSizeBound : Nat
  size_no : size no ≤ noSizeBound
  comp : Prog → Prog → Prog
  κ : Nat
  comp_eval : ∀ q p w, eval (comp q p) w = eval q (eval p w)
  comp_cost : ∀ q p w, cost (comp q p) w ≤ κ * (cost p w + cost q (eval p w) + size w + 1)
  size_law : ∀ p w, size (eval p w) ≤ cost p w + size w

def PolyProg {W : Type} (M : DeclaredCalculus W) (p : M.Prog) : Prop :=
  ∃ B : PolyBound, ∀ w : W, M.cost p w ≤ B.eval (M.size w)

def Decides {W : Type} (M : DeclaredCalculus W) (p : M.Prog) (L : W → Prop) : Prop :=
  ∀ w : W, L w ↔ M.eval p w = M.yes

def InP {W : Type} (M : DeclaredCalculus W) (L : W → Prop) : Prop :=
  ∃ p : M.Prog, PolyProg M p ∧ Decides M p L

/-- Linear size law for a word pairing `pair`. -/
structure PairLen {W : Type} (M : DeclaredCalculus W) (pair : W → W → W) where
  pairConst : Nat
  pair_size : ∀ x y : W, M.size (pair x y) ≤ pairConst * (M.size x + M.size y + 1)

/-- Polynomial pairing structure supplying `pair`, `PairLen`, and polynomial first projection `fst`. -/
structure Pairing {W : Type} (M : DeclaredCalculus W) where
  pair : W → W → W
  pairLen : PairLen M pair
  fst : M.Prog
  fst_eval : ∀ x y : W, M.eval fst (pair x y) = x
  fst_poly : PolyProg M fst

/-- Pairing transport laws (`pmap` and polynomial witness-size `guard`), completing the four
    declared calculus/pairing structures alongside `DeclaredCalculus`, `PairLen`, and `Pairing`. -/
structure PairTransport {W : Type} (M : DeclaredCalculus W) (P : Pairing M) where
  pmap : M.Prog → M.Prog
  pmap_eval : ∀ h x y, M.eval (pmap h) (P.pair x y) = P.pair (M.eval h x) y
  pmap_poly : ∀ h, PolyProg M h → PolyProg M (pmap h)
  guard : PolyBound → M.Prog → M.Prog
  guard_eval : ∀ B e x y,
    M.eval (guard B e) (P.pair x y) =
      if M.size y ≤ B.eval (M.size x) then M.eval e (P.pair x y) else M.no
  guard_poly : ∀ B e, PolyProg M e → PolyProg M (guard B e)

/-- Binary relation `R(x, y)` checkable in polynomial cost on paired inputs `P.pair x y`. -/
def PolyCheckableRel {W : Type} (M : DeclaredCalculus W) (P : Pairing M)
    (R : W → W → Prop) : Prop :=
  ∃ p : M.Prog, PolyProg M p ∧ ∀ x y : W, R x y ↔ M.eval p (P.pair x y) = M.yes

/-- Erasing a `B`-bounded witnessed second end `y` from binary relation `R(x, y)`. -/
def EraseSecondEnd {W : Type} (M : DeclaredCalculus W)
    (B : PolyBound) (R : W → W → Prop) (x : W) : Prop :=
  ∃ y : W, M.size y ≤ B.eval (M.size x) ∧ R x y

/-- `NP` in `M` relative to `P`: languages obtained by erasing a polynomially bounded second end
    from a polynomially checkable binary relation. -/
def InNP {W : Type} (M : DeclaredCalculus W) (P : Pairing M) (L : W → Prop) : Prop :=
  ∃ (B : PolyBound) (R : W → W → Prop),
    PolyCheckableRel M P R ∧ ∀ x : W, L x ↔ EraseSecondEnd M B R x

/-- Extensional class equality `P = NP` within a declared calculus `M` and pairing `P`. -/
def PEqualsNP {W : Type} (M : DeclaredCalculus W) (P : Pairing M) : Prop :=
  ∀ L : W → Prop, InP M L ↔ InNP M P L

private theorem nat_pow_one (a : Nat) : a ^ 1 = a :=
  Eq.trans (Nat.pow_succ a 0)
    (Eq.trans (congrArg (fun x => x * a) (Nat.pow_zero a)) (Nat.one_mul a))

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c :=
  Eq.trans (Nat.mul_comm (a + b) c)
    (Eq.trans (Nat.mul_add c a b)
      (Eq.trans (congrArg (fun t => t + c * b) (Nat.mul_comm c a))
        (congrArg (Nat.add (a * c)) (Nat.mul_comm c b))))

private theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    Eq.trans (Nat.mul_succ (a * b) c)
      (Eq.trans (congrArg (fun t => t + a * b) (nat_mul_assoc a b c))
        (Eq.symm
          (Eq.trans (congrArg (Nat.mul a) (Nat.mul_succ b c))
            (Nat.mul_add a (b * c) b))))

private theorem nat_mul_pow (a b : Nat) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 =>
    let step1 : (a * b) ^ (k + 1) = (a ^ k * b ^ k) * (a * b) :=
      Eq.trans (Nat.pow_succ (a * b) k) (congrArg (fun t => t * (a * b)) (nat_mul_pow a b k))
    let mid : b ^ k * (a * b) = a * (b ^ k * b) :=
      Eq.trans (Nat.mul_comm (b ^ k) (a * b))
        (Eq.trans (nat_mul_assoc a b (b ^ k))
          (congrArg (Nat.mul a) (Nat.mul_comm b (b ^ k))))
    let step2 : (a ^ k * b ^ k) * (a * b) = (a ^ k * a) * (b ^ k * b) :=
      Eq.trans (nat_mul_assoc (a ^ k) (b ^ k) (a * b))
        (Eq.trans (congrArg (Nat.mul (a ^ k)) mid)
          (nat_mul_assoc (a ^ k) a (b ^ k * b)).symm)
    Eq.trans step1
      (Eq.trans step2
        (Eq.trans
          (congrArg (fun t => t * (b ^ k * b)) (Nat.pow_succ a k).symm)
          (congrArg (Nat.mul (a ^ (k + 1))) (Nat.pow_succ b k).symm)))

private theorem nat_pow_add (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => (Nat.mul_one (a ^ m)).symm
  | n + 1 =>
    Eq.trans (Nat.pow_succ a (m + n))
      (Eq.trans (congrArg (fun t => t * a) (nat_pow_add a m n))
        (Eq.trans (nat_mul_assoc (a ^ m) (a ^ n) a)
          (congrArg (Nat.mul (a ^ m)) (Nat.pow_succ a n).symm)))

private theorem nat_pow_mul (a m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => rfl
  | n + 1 =>
    Eq.trans (congrArg (Nat.pow a) (Nat.mul_succ m n))
      (Eq.trans (nat_pow_add a (m * n) m)
        (Eq.trans (congrArg (fun t => t * a ^ m) (nat_pow_mul a m n))
          (Nat.pow_succ (a ^ m) n).symm))

/-- Axiom-free polynomial composition closure (`[]`: pure kernel eliminators & `Init` `Nat` lemmas). -/
private theorem comp_poly_clean {W : Type} {M : DeclaredCalculus W} {p q : M.Prog}
    (hp : PolyProg M p) (hq : PolyProg M q) :
    PolyProg M (M.comp q p) :=
  match hp, hq with
  | ⟨⟨c1, k1⟩, hbp⟩, ⟨⟨c2, k2⟩, hbq⟩ =>
    let K1 : Nat := k1 + 1
    let K : Nat := K1 + K1 * k2
    let Cinner : Nat := c2 * (c1 + 1) ^ k2
    let Csum : Nat := c1 + Cinner + 1
    ⟨⟨M.κ * Csum, K⟩, fun w =>
      let n : Nat := M.size w
      let N : Nat := n + 1
      let hNpos : 0 < N := Nat.succ_pos n
      let hk1_le_K1 : k1 ≤ K1 := Nat.le_add_right k1 1
      let h1_le_K1 : 1 ≤ K1 := Nat.le_add_left 1 k1
      let hK1_le_K : K1 ≤ K := Nat.le_add_right K1 (K1 * k2)
      let hK2_le_K : K1 * k2 ≤ K := Nat.le_add_left (K1 * k2) K1
      let hp_K1 : M.cost p w ≤ c1 * N ^ K1 :=
        Nat.le_trans (hbp w) (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right hNpos hk1_le_K1))
      let hp_K : M.cost p w ≤ c1 * N ^ K :=
        Nat.le_trans hp_K1 (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right hNpos hK1_le_K))
      let hN_K1 : N ≤ N ^ K1 :=
        Nat.le_trans (Nat.le_of_eq (nat_pow_one N).symm) (Nat.pow_le_pow_right hNpos h1_le_K1)
      let hN_1K1 : N ≤ 1 * N ^ K1 :=
        Nat.le_trans hN_K1 (Nat.le_of_eq (Nat.one_mul (N ^ K1)).symm)
      let hN_K : N ≤ 1 * N ^ K :=
        Nat.le_trans
          (Nat.le_trans hN_K1 (Nat.pow_le_pow_right hNpos hK1_le_K))
          (Nat.le_of_eq (Nat.one_mul (N ^ K)).symm)
      let hsz_step1 : M.size (M.eval p w) + 1 ≤ M.cost p w + N :=
        Nat.le_trans
          (Nat.add_le_add_right (M.size_law p w) 1)
          (Nat.le_of_eq (Nat.add_assoc (M.cost p w) n 1))
      let hsz_bound : M.size (M.eval p w) + 1 ≤ (c1 + 1) * N ^ K1 :=
        Nat.le_trans hsz_step1
          (Nat.le_trans (Nat.add_le_add hp_K1 hN_1K1)
            (Nat.le_of_eq (nat_add_mul c1 1 (N ^ K1)).symm))
      let hq_eq : c2 * ((c1 + 1) * N ^ K1) ^ k2 = Cinner * N ^ (K1 * k2) :=
        Eq.trans
          (congrArg (Nat.mul c2) (nat_mul_pow (c1 + 1) (N ^ K1) k2))
          (Eq.trans
            (congrArg (fun t => c2 * ((c1 + 1) ^ k2 * t)) (nat_pow_mul N K1 k2).symm)
            (nat_mul_assoc c2 ((c1 + 1) ^ k2) (N ^ (K1 * k2))).symm)
      let hq_K : M.cost q (M.eval p w) ≤ Cinner * N ^ K :=
        Nat.le_trans (hbq (M.eval p w))
          (Nat.le_trans (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left hsz_bound k2))
            (Nat.le_trans (Nat.le_of_eq hq_eq)
              (Nat.mul_le_mul_left Cinner (Nat.pow_le_pow_right hNpos hK2_le_K))))
      let hsum_all : (M.cost p w + M.cost q (M.eval p w)) + N ≤ Csum * N ^ K :=
        Nat.le_trans (Nat.add_le_add (Nat.add_le_add hp_K hq_K) hN_K)
          (Nat.le_of_eq
            (Eq.trans
              (congrArg (fun t => t + 1 * N ^ K) (nat_add_mul c1 Cinner (N ^ K)).symm)
              (nat_add_mul (c1 + Cinner) 1 (N ^ K)).symm))
      Nat.le_trans (M.comp_cost q p w)
        (Nat.le_trans
          (Nat.le_of_eq (congrArg (Nat.mul M.κ) (Nat.add_assoc (M.cost p w + M.cost q (M.eval p w)) n 1)))
          (Nat.le_trans (Nat.mul_le_mul_left M.κ hsum_all)
            (Nat.le_of_eq (nat_mul_assoc M.κ Csum (N ^ K)).symm)))⟩

private theorem inP_congr_clean {W : Type} {M : DeclaredCalculus W} {L₁ L₂ : W → Prop}
    (hiff : ∀ w, L₁ w ↔ L₂ w) (h1 : InP M L₁) : InP M L₂ :=
  match h1 with
  | ⟨p, hp, hdec⟩ => ⟨p, hp, fun w => Iff.trans (hiff w).symm (hdec w)⟩

private theorem p_sub_np_clean {W : Type} (M : DeclaredCalculus W) (P : Pairing M) {L : W → Prop}
    (hL : InP M L) : InNP M P L :=
  match hL with
  | ⟨p, hp, hdec⟩ =>
    let q : M.Prog := M.comp p P.fst
    let B0 : PolyBound := ⟨M.noSizeBound, 0⟩
    let R : W → W → Prop := fun x y => M.eval q (P.pair x y) = M.yes
    let hq_poly : PolyProg M q := comp_poly_clean P.fst_poly hp
    let hR_check : PolyCheckableRel M P R := ⟨q, hq_poly, fun _ _ => Iff.rfl⟩
    let hno_bound : ∀ x : W, M.size M.no ≤ B0.eval (M.size x) := fun x =>
      Nat.le_trans M.size_no
        (Nat.le_of_eq
          (Eq.trans (Nat.mul_one M.noSizeBound).symm
            (congrArg (Nat.mul M.noSizeBound) (Nat.pow_zero (M.size x + 1)).symm)))
    let hq_eval : ∀ x y : W, M.eval q (P.pair x y) = M.eval p x := fun x y =>
      Eq.trans (M.comp_eval p P.fst (P.pair x y)) (congrArg (M.eval p) (P.fst_eval x y))
    ⟨B0, R, hR_check, fun x =>
      ⟨fun hx => ⟨M.no, hno_bound x, Eq.trans (hq_eval x M.no) ((hdec x).mp hx)⟩,
       fun ⟨y, _, hxy⟩ => (hdec x).mpr (Eq.trans (hq_eval x y).symm hxy)⟩⟩

/-- **Theorem 1 (`[]` — zero axioms):**
    For a declared calculus `M` with polynomial pairing `P`, `P` equals `NP` precisely when
    erasing a polynomially bounded second end from any polynomially checkable binary relation
    leaves a relation decidable in polynomial cost. -/
theorem p_equals_np_iff_second_end_erasure
    {W : Type} (M : DeclaredCalculus W) (P : Pairing M) :
    PEqualsNP M P ↔
      ∀ (B : PolyBound) (R : W → W → Prop),
        PolyCheckableRel M P R → InP M (EraseSecondEnd M B R) :=
  ⟨fun hEq B R hR =>
     (hEq (EraseSecondEnd M B R)).mpr ⟨B, R, hR, fun _ => Iff.rfl⟩,
   fun hErase L =>
     ⟨p_sub_np_clean M P (L := L),
      fun ⟨B, R, hR, hL⟩ => inP_congr_clean (fun x => (hL x).symm) (hErase B R hR)⟩⟩

-- ============================================================================
-- 2. Binary Words, `tpair`, and `fnModel` (Output-Length Charge, Host Decidability)
-- ============================================================================

abbrev BitWord := List Bool

def dblWord : BitWord → BitWord
  | [] => []
  | b :: x => b :: b :: dblWord x

/-- Prefix-free pairing `dbl x ++ [true, false] ++ y` shared across both output-length models. -/
def tpair (x y : BitWord) : BitWord :=
  dblWord x ++ true :: false :: y

def tdec : BitWord → BitWord × BitWord
  | a :: b :: rest => if a == b then (a :: (tdec rest).1, (tdec rest).2) else ([], rest)
  | _ => ([], [])

private theorem dblWord_length (x : BitWord) : (dblWord x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [dblWord, List.length_cons, List.length_cons, ih, List.length_cons, Nat.mul_succ]

private theorem tdec_tpair (x y : BitWord) : tdec (tpair x y) = (x, y) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have ih' : tdec (dblWord x ++ true :: false :: y) = (x, y) := ih
    show tdec (b :: b :: (dblWord x ++ true :: false :: y)) = (b :: x, y)
    have hbb : (b == b) = true := by cases b <;> rfl
    simp only [tdec, hbb, if_true, ih']

private theorem tdec_length : ∀ w : BitWord, (tdec w).1.length ≤ w.length ∧ (tdec w).2.length ≤ w.length
  | [] => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | [_] => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | a :: b :: rest => by
    have ih := tdec_length rest
    cases h : (a == b)
    · simp only [tdec, h, Bool.false_eq_true, if_false, List.length_nil, List.length_cons]
      exact ⟨Nat.zero_le _,
        Nat.le_trans (Nat.le_succ rest.length) (Nat.le_succ (rest.length + 1))⟩
    · simp only [tdec, h, if_true, List.length_cons]
      exact ⟨Nat.succ_le_succ (Nat.le_trans ih.1 (Nat.le_succ rest.length)),
        Nat.le_trans ih.2 (Nat.le_trans (Nat.le_succ rest.length) (Nat.le_succ (rest.length + 1)))⟩

/-- Function calculus `fnModel`: admits every function `BitWord → BitWord` and charges exact output
    length `(e w).length` on every run. -/
def fnModel : DeclaredCalculus BitWord where
  size := List.length
  Prog := BitWord → BitWord
  eval e w := e w
  cost e w := (e w).length
  yes := [true]
  no := []
  no_ne_yes := by decide
  noSizeBound := 0
  size_no := Nat.le_refl 0
  comp q p := fun w => q (p w)
  κ := 1
  comp_eval _ _ _ := rfl
  comp_cost q p w := by
    show (q (p w)).length ≤ 1 * ((p w).length + (q (p w)).length + w.length + 1)
    rw [Nat.one_mul]
    exact Nat.le_trans
      (Nat.le_add_left (q (p w)).length (p w).length)
      (Nat.le_trans (Nat.le_add_right _ w.length) (Nat.le_succ _))
  size_law _ _ := Nat.le_add_right _ _

def fnPairLen : PairLen fnModel tpair where
  pairConst := 2
  pair_size x y := by
    show (dblWord x ++ true :: false :: y).length ≤ 2 * (x.length + y.length + 1)
    rw [List.length_append, dblWord_length, List.length_cons, List.length_cons,
        Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hy2 : y.length ≤ 2 * y.length := by
      have h1 : 1 * y.length ≤ 2 * y.length := Nat.mul_le_mul_right y.length (by decide : 1 ≤ 2)
      rwa [Nat.one_mul] at h1
    have hstep : 2 * x.length + (y.length + 1 + 1) = 2 * x.length + y.length + 2 := by
      rw [← Nat.add_assoc (2 * x.length) (y.length + 1) 1,
          ← Nat.add_assoc (2 * x.length) y.length 1,
          Nat.add_assoc (2 * x.length + y.length) 1 1]
    rw [hstep]
    exact Nat.add_le_add_right (Nat.add_le_add_left hy2 (2 * x.length)) 2

def fnPairing : Pairing fnModel where
  pair := tpair
  pairLen := fnPairLen
  fst := fun w => (tdec w).1
  fst_eval x y := by show (tdec (tpair x y)).1 = x; rw [tdec_tpair]
  fst_poly := ⟨⟨1, 1⟩, fun w => by
    show (tdec w).1.length ≤ 1 * (w.length + 1) ^ 1
    rw [Nat.pow_one, Nat.one_mul]
    exact Nat.le_trans (tdec_length w).1 (Nat.le_succ w.length)⟩

def fnPairTransport : PairTransport fnModel fnPairing where
  pmap h := fun w => tpair (h (tdec w).1) (tdec w).2
  pmap_eval h x y := by
    show tpair (h (tdec (tpair x y)).1) (tdec (tpair x y)).2 = tpair (h x) y
    rw [tdec_tpair]
  pmap_poly h hh := by
    rcases hh with ⟨⟨c, k⟩, hb⟩
    refine ⟨⟨2 * c + 3, k + 1⟩, fun w => ?_⟩
    show (dblWord (h (tdec w).1) ++ true :: false :: (tdec w).2).length ≤
      (2 * c + 3) * (w.length + 1) ^ (k + 1)
    rw [List.length_append, dblWord_length, List.length_cons, List.length_cons]
    have hdec1 := (tdec_length w).1
    have hdec2 := (tdec_length w).2
    have hpow_mono : ((tdec w).1.length + 1) ^ k ≤ (w.length + 1) ^ k :=
      Nat.pow_le_pow_left (Nat.succ_le_succ hdec1) k
    have hlen_h : (h (tdec w).1).length ≤ c * (w.length + 1) ^ k :=
      Nat.le_trans (hb (tdec w).1) (Nat.mul_le_mul_left c hpow_mono)
    have hpow_step : (w.length + 1) ^ k ≤ (w.length + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.le_succ k)
    have hlen_h2 : (h (tdec w).1).length ≤ c * (w.length + 1) ^ (k + 1) :=
      Nat.le_trans hlen_h (Nat.mul_le_mul_left c hpow_step)
    let P : Nat := (w.length + 1) ^ (k + 1)
    have hP_pos : 1 ≤ P := Nat.pow_pos (Nat.succ_pos w.length)
    have hw_pow : w.length + 1 ≤ P := by
      have h1 : (w.length + 1) ^ 1 ≤ P :=
        Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.le_add_left 1 k)
      rwa [Nat.pow_one] at h1
    have hdec2_P : (tdec w).2.length + 1 ≤ P :=
      Nat.le_trans (Nat.succ_le_succ hdec2) hw_pow
    have htail_3P : (tdec w).2.length + 1 + 1 ≤ 3 * P := by
      have h2P : (tdec w).2.length + 1 + 1 ≤ P + P := Nat.add_le_add hdec2_P hP_pos
      have h3P : P + P ≤ 3 * P := by
        have heq : 3 * P = P + P + P := by
          change (1 + 1 + 1) * P = P + P + P
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        rw [heq]
        exact Nat.le_add_right (P + P) P
      exact Nat.le_trans h2P h3P
    have h2len : 2 * (h (tdec w).1).length ≤ 2 * (c * P) :=
      Nat.mul_le_mul_left 2 hlen_h2
    have hmul : (2 * c + 3) * P = 2 * (c * P) + 3 * P := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hmul]
    exact Nat.add_le_add h2len htail_3P
  guard B e := fun w =>
    if (tdec w).2.length ≤ B.eval (tdec w).1.length then e w else []
  guard_eval B e x y := by
    show (if (tdec (tpair x y)).2.length ≤ B.eval (tdec (tpair x y)).1.length
      then e (tpair x y) else []) =
      if y.length ≤ B.eval x.length then e (tpair x y) else []
    rw [tdec_tpair]
  guard_poly B e he := by
    rcases he with ⟨Be, hbe⟩
    refine ⟨Be, fun w => ?_⟩
    show (if (tdec w).2.length ≤ B.eval (tdec w).1.length then e w else []).length ≤ Be.eval w.length
    split
    · exact hbe w
    · exact Nat.zero_le _

/-- Exhaustive enumeration of all binary words of length `≤ n`. -/
def allWordsUpTo : Nat → List BitWord
  | 0 => [[]]
  | n + 1 => [] :: ((allWordsUpTo n).map (false :: ·) ++ (allWordsUpTo n).map (true :: ·))

private theorem mem_map_intro {α β : Type} (f : α → β) :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ∈ xs.map f
  | _ :: _, _, .head _ => .head _
  | _ :: _, _, .tail _ h => .tail _ (mem_map_intro f h)

private theorem mem_map_elim {α β : Type} (f : α → β) :
    ∀ {xs : List α} {y : β}, y ∈ xs.map f → ∃ x : α, x ∈ xs ∧ f x = y
  | [], _, h => nomatch h
  | x :: _, _, .head _ => ⟨x, .head _, rfl⟩
  | x :: _, _, .tail _ h =>
    match mem_map_elim f h with
    | ⟨z, hz, heq⟩ => ⟨z, .tail x hz, heq⟩

private theorem mem_allWordsUpTo : ∀ (n : Nat) (y : BitWord), y.length ≤ n → y ∈ allWordsUpTo n
  | 0, [], _ => List.mem_cons_self
  | 0, _ :: _, h => absurd h (Nat.not_le_of_gt (Nat.succ_pos _))
  | n + 1, [], _ => List.mem_cons_self
  | n + 1, b :: y, h => by
    have hy : y.length ≤ n := Nat.le_of_succ_le_succ h
    have ih := mem_allWordsUpTo n y hy
    unfold allWordsUpTo
    apply List.mem_cons_of_mem
    cases b
    · exact List.mem_append_left _ (mem_map_intro (false :: ·) ih)
    · exact List.mem_append_right _ (mem_map_intro (true :: ·) ih)

private theorem len_allWordsUpTo : ∀ (n : Nat) (y : BitWord), y ∈ allWordsUpTo n → y.length ≤ n
  | 0, y, h => by
    cases List.mem_cons.mp h with
    | inl heq => subst heq; exact Nat.le_refl 0
    | inr hnil => exact nomatch hnil
  | n + 1, y, h => by
    unfold allWordsUpTo at h
    cases List.mem_cons.mp h with
    | inl heq => subst heq; exact Nat.zero_le (n + 1)
    | inr happ =>
      cases List.mem_append.mp happ with
      | inl hmapF =>
        obtain ⟨z, hz, heq⟩ := mem_map_elim (false :: ·) hmapF
        subst heq
        exact Nat.succ_le_succ (len_allWordsUpTo n z hz)
      | inr hmapT =>
        obtain ⟨z, hz, heq⟩ := mem_map_elim (true :: ·) hmapT
        subst heq
        exact Nat.succ_le_succ (len_allWordsUpTo n z hz)

private def decToBitWord {P : Prop} : Decidable P → BitWord
  | isTrue _ => [true]
  | isFalse _ => []

private theorem fnModel_inP_iff_decidable (L : BitWord → Prop) :
    InP fnModel L ↔ Nonempty (DecidablePred L) := by
  constructor
  · rintro ⟨e, _, hdec⟩
    refine ⟨fun w => ?_⟩
    cases hb : (e w == [true]) with
    | true =>
      exact isTrue ((hdec w).mpr (beq_iff_eq.mp hb))
    | false =>
      refine isFalse (fun hLw => ?_)
      have heq : e w = [true] := (hdec w).mp hLw
      rw [beq_iff_eq.mpr heq] at hb
      exact Bool.noConfusion hb
  · rintro ⟨inst⟩
    let e : BitWord → BitWord := fun w => decToBitWord (inst w)
    refine ⟨e, ⟨⟨1, 0⟩, fun w => ?_⟩, fun w => ?_⟩
    · dsimp only [fnModel, PolyBound.eval, e]
      rw [Nat.pow_zero, Nat.mul_one]
      cases inst w with
      | isFalse _ => exact Nat.zero_le 1
      | isTrue _ => exact Nat.le_refl 1
    · dsimp only [fnModel, e]
      cases inst w with
      | isFalse hnot =>
        exact ⟨fun hLw => absurd hLw hnot, fun heq => nomatch heq⟩
      | isTrue hyes =>
        exact ⟨fun _ => rfl, fun _ => hyes⟩

private theorem list_any_true_of_mem {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {y : α}, y ∈ xs → p y = true → xs.any p = true
  | x :: rest, y, hmem, hp => by
    unfold List.any
    cases hpx : p x with
    | true => rfl
    | false =>
      cases List.mem_cons.mp hmem with
      | inl heq =>
        subst heq
        rw [hp] at hpx
        exact Bool.noConfusion hpx
      | inr hrest =>
        exact list_any_true_of_mem p hrest hp

private theorem list_exists_of_any_true {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.any p = true → ∃ y : α, y ∈ xs ∧ p y = true
  | [], h => nomatch h
  | x :: rest, h => by
    unfold List.any at h
    cases hpx : p x with
    | true => exact ⟨x, List.mem_cons_self, hpx⟩
    | false =>
      rw [hpx] at h
      have hrest : rest.any p = true := h
      obtain ⟨y, hy_mem, hy_p⟩ := list_exists_of_any_true p hrest
      exact ⟨y, List.mem_cons_of_mem x hy_mem, hy_p⟩

private theorem fnModel_inNP_to_inP (L : BitWord → Prop) (hNP : InNP fnModel fnPairing L) :
    InP fnModel L := by
  rcases hNP with ⟨B, R, ⟨p, _, hR⟩, hL⟩
  let searchBool : BitWord → Bool := fun x =>
    (allWordsUpTo (B.eval x.length)).any (fun y => p (tpair x y) == [true])
  refine ⟨fun x => if searchBool x then [true] else [], ⟨⟨1, 0⟩, fun w => ?_⟩, fun x => ?_⟩
  · dsimp only [fnModel, PolyBound.eval]
    rw [Nat.pow_zero, Nat.mul_one]
    cases searchBool w with
    | false => exact Nat.zero_le 1
    | true => exact Nat.le_refl 1
  · dsimp only [fnModel]
    rw [hL x]
    constructor
    · rintro ⟨y, hy_len, hRxy⟩
      have hp_yes : p (tpair x y) = [true] := (hR x y).mp hRxy
      have hany : searchBool x = true :=
        list_any_true_of_mem (fun z => p (tpair x z) == [true])
          (mem_allWordsUpTo (B.eval x.length) y hy_len) (beq_iff_eq.mpr hp_yes)
      rw [hany]; rfl
    · intro hout
      cases hs : searchBool x with
      | false =>
        rw [hs] at hout
        exact nomatch hout
      | true =>
        obtain ⟨y, hymem, hybeq⟩ := list_exists_of_any_true (fun z => p (tpair x z) == [true]) hs
        exact ⟨y, len_allWordsUpTo (B.eval x.length) y hymem, (hR x y).mpr (beq_iff_eq.mp hybeq)⟩

/-- **Theorem 2 (`0 Classical.choice`, at most `[propext]`):**
    In `fnModel` (charging exact output length on every run with pairing `tpair`, instantiating all
    four calculus/pairing structures), distinct words and opposite answers stay distinct, and for
    every language `L` both `InP fnModel L` and `InNP fnModel fnPairing L` are constructively
    equivalent to `Nonempty (DecidablePred L)`, so `PEqualsNP fnModel fnPairing` holds without
    invoking `Classical.choice`. -/
theorem fnModel_inP_and_inNP_iff_nonempty_decidablePred :
    (Nonempty (PairLen fnModel tpair) ∧
     Nonempty (Pairing fnModel) ∧
     Nonempty (PairTransport fnModel fnPairing)) ∧
    (∀ e : fnModel.Prog, ∀ w : BitWord, fnModel.cost e w = (fnModel.eval e w).length) ∧
    (([false] : BitWord) ≠ [true] ∧ fnModel.no ≠ fnModel.yes) ∧
    (∀ L : BitWord → Prop,
      (InP fnModel L ↔ Nonempty (DecidablePred L)) ∧
      (InNP fnModel fnPairing L ↔ Nonempty (DecidablePred L))) ∧
    PEqualsNP fnModel fnPairing := by
  refine ⟨⟨⟨fnPairLen⟩, ⟨fnPairing⟩, ⟨fnPairTransport⟩⟩,
    fun _ _ => rfl,
    ⟨by decide, fnModel.no_ne_yes⟩,
    fun L => ⟨fnModel_inP_iff_decidable L, ?_⟩,
    fun L => ⟨p_sub_np_clean fnModel fnPairing, fnModel_inNP_to_inP L⟩⟩
  exact ⟨fun hNP => (fnModel_inP_iff_decidable L).mp (fnModel_inNP_to_inP L hNP),
    fun hDec => p_sub_np_clean fnModel fnPairing ((fnModel_inP_iff_decidable L).mpr hDec)⟩

-- ============================================================================
-- 3. Bounded-Query Grammar with Exact Output-Length Charge (`L_diag ∈ NP \ P`)
-- ============================================================================

def pairPos (a b : Nat) : Nat := (2 ^ a) * (2 * b + 1)

def factor2 (m : Nat) : Nat × Nat :=
  if h : m > 0 ∧ m % 2 = 0 then
    have _ : m / 2 < m := Nat.div_lt_self h.1 (by decide)
    let r := factor2 (m / 2)
    (r.1 + 1, r.2)
  else
    (0, m / 2)
termination_by m

private theorem factor2_pairPos (a b : Nat) : factor2 (pairPos a b) = (a, b) := by
  induction a with
  | zero =>
    unfold pairPos
    rw [Nat.pow_zero, Nat.one_mul, factor2]
    have hodd : (2 * b + 1) % 2 ≠ 0 := by omega
    have hcond : ¬ (2 * b + 1 > 0 ∧ (2 * b + 1) % 2 = 0) := fun h => hodd h.2
    rw [dif_neg hcond]
    have hdiv : (2 * b + 1) / 2 = b := by omega
    rw [hdiv]
  | succ a ih =>
    unfold pairPos at ih ⊢
    rw [Nat.pow_succ, Nat.mul_right_comm, factor2]
    have hpos : 0 < 2 ^ a * (2 * b + 1) * 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (a := 2) (n := a) (by decide)) (Nat.succ_pos _)) (by decide)
    have heven : (2 ^ a * (2 * b + 1) * 2) % 2 = 0 := by omega
    have hcond : 2 ^ a * (2 * b + 1) * 2 > 0 ∧ (2 ^ a * (2 * b + 1) * 2) % 2 = 0 := ⟨hpos, heven⟩
    rw [dif_pos hcond]
    have hdiv : (2 ^ a * (2 * b + 1) * 2) / 2 = 2 ^ a * (2 * b + 1) := by omega
    have hr : factor2 (2 ^ a * (2 * b + 1) * 2 / 2) = (a, b) := by rw [hdiv]; exact ih
    dsimp only
    rw [hr]

private theorem fst_factor2_lt {m : Nat} (hm : 0 < m) : (factor2 m).1 < m := by
  refine Nat.strongRecOn (motive := fun m => 0 < m → (factor2 m).1 < m) m (fun k ih hk => ?_) hm
  rw [factor2]
  if hc : k > 0 ∧ k % 2 = 0 then
    rw [dif_pos hc]
    have hlt : k / 2 < k := Nat.div_lt_self hk (by decide)
    have hdiv_pos : 0 < k / 2 := by omega
    have hrec := ih (k / 2) hlt hdiv_pos
    dsimp only
    omega
  else
    rw [dif_neg hc]; exact hk

private theorem snd_factor2_lt {m : Nat} (hm : 0 < m) : (factor2 m).2 < m := by
  refine Nat.strongRecOn (motive := fun m => 0 < m → (factor2 m).2 < m) m (fun k ih hk => ?_) hm
  rw [factor2]
  if hc : k > 0 ∧ k % 2 = 0 then
    rw [dif_pos hc]
    have hlt : k / 2 < k := Nat.div_lt_self hk (by decide)
    have hdiv_pos : 0 < k / 2 := by omega
    have hrec := ih (k / 2) hlt hdiv_pos
    dsimp only
    omega
  else
    rw [dif_neg hc]; dsimp only; omega

def encodeWord : BitWord → Nat
  | [] => 0
  | false :: rest => 2 * encodeWord rest + 1
  | true :: rest => 2 * encodeWord rest + 2

def decodeWord (n : Nat) : BitWord :=
  if _ : n = 0 then []
  else if n % 2 = 1 then
    have _ : (n - 1) / 2 < n := by omega
    false :: decodeWord ((n - 1) / 2)
  else
    have _ : (n - 2) / 2 < n := by omega
    true :: decodeWord ((n - 2) / 2)
termination_by n

private theorem decode_encodeWord (w : BitWord) : decodeWord (encodeWord w) = w := by
  induction w with
  | nil => rw [encodeWord, decodeWord]; rfl
  | cons b rest ih =>
    cases b
    · rw [encodeWord, decodeWord]
      have hne : 2 * encodeWord rest + 1 ≠ 0 := by omega
      have hmod : (2 * encodeWord rest + 1) % 2 = 1 := by omega
      have hdiv : (2 * encodeWord rest + 1 - 1) / 2 = encodeWord rest := by omega
      rw [dif_neg hne, if_pos hmod, hdiv, ih]
    · rw [encodeWord, decodeWord]
      have hne : 2 * encodeWord rest + 2 ≠ 0 := by omega
      have hmod : (2 * encodeWord rest + 2) % 2 ≠ 1 := by omega
      have hdiv : (2 * encodeWord rest + 2 - 2) / 2 = encodeWord rest := by omega
      rw [dif_neg hne, if_neg hmod, hdiv, ih]

/-- Finite-AST adaptive bounded-query oracle program grammar over `BitWord`. -/
inductive BoundedQueryProg where
  | id
  | const (w : BitWord)
  | proj1
  | querySameLen
  | pmap (p : BoundedQueryProg)
  | guard (c k : Nat) (p : BoundedQueryProg)
  | comp (q p : BoundedQueryProg)
  | branch (cond t f : BoundedQueryProg)
  deriving DecidableEq, Repr

/-- Static upper bound `q` on the number of oracle queries issued along any execution path. -/
def queryBudget : BoundedQueryProg → Nat
  | .id => 0
  | .const _ => 0
  | .proj1 => 0
  | .querySameLen => 1
  | .pmap p => queryBudget p
  | .guard _ _ p => queryBudget p
  | .comp q p => queryBudget p + queryBudget q
  | .branch cond t f => queryBudget cond + max (queryBudget t) (queryBudget f)

/-- Evaluate a `BoundedQueryProg` against oracle `O`, returning `(outputWord, queriedWords)`. -/
def evalBQWithLog (O : BitWord → Bool) : BoundedQueryProg → BitWord → BitWord × List BitWord
  | .id, w => (w, [])
  | .const v, _ => (v, [])
  | .proj1, w => ((tdec w).1, [])
  | .querySameLen, w =>
    let xy := tdec w
    if xy.1.length == xy.2.length then
      (if O xy.2 then [true] else [], [xy.2])
    else
      ([], [])
  | .pmap p, w =>
    let xy := tdec w
    let r := evalBQWithLog O p xy.1
    (tpair r.1 xy.2, r.2)
  | .guard c k p, w =>
    let xy := tdec w
    if xy.2.length ≤ c * (xy.1.length + 1) ^ k then
      evalBQWithLog O p w
    else
      ([], [])
  | .comp q p, w =>
    let r1 := evalBQWithLog O p w
    let r2 := evalBQWithLog O q r1.1
    (r2.1, r1.2 ++ r2.2)
  | .branch cond t f, w =>
    let rc := evalBQWithLog O cond w
    if rc.1 == [true] then
      let rt := evalBQWithLog O t w
      (rt.1, rc.2 ++ rt.2)
    else
      let rf := evalBQWithLog O f w
      (rf.1, rc.2 ++ rf.2)

private theorem queries_le_budget (O : BitWord → Bool) (p : BoundedQueryProg) :
    ∀ w : BitWord, (evalBQWithLog O p w).2.length ≤ queryBudget p := by
  induction p with
  | id => intro _; exact Nat.le_refl 0
  | const _ => intro _; exact Nat.le_refl 0
  | proj1 => intro _; exact Nat.le_refl 0
  | querySameLen =>
    intro w
    simp only [evalBQWithLog, queryBudget]
    split <;> simp
  | pmap p ih =>
    intro w
    exact ih (tdec w).1
  | guard c k p ih =>
    intro w
    simp only [evalBQWithLog, queryBudget]
    split
    · exact ih w
    · exact Nat.zero_le _
  | comp q p ihq ihp =>
    intro w
    simp only [evalBQWithLog, queryBudget, List.length_append]
    have h1 := ihp w
    have h2 := ihq (evalBQWithLog O p w).1
    omega
  | branch cond t f ihc iht ihf =>
    intro w
    simp only [evalBQWithLog, queryBudget]
    have hc := ihc w
    split
    · simp only [List.length_append]
      have ht := iht w
      have hm : queryBudget t ≤ max (queryBudget t) (queryBudget f) := Nat.le_max_left ..
      omega
    · simp only [List.length_append]
      have hf := ihf w
      have hm : queryBudget f ≤ max (queryBudget t) (queryBudget f) := Nat.le_max_right ..
      omega

private theorem evalBQWithLog_agree (O₁ O₂ : BitWord → Bool) (p : BoundedQueryProg) :
    ∀ w : BitWord,
      (∀ q ∈ (evalBQWithLog O₁ p w).2, O₁ q = O₂ q) →
      evalBQWithLog O₁ p w = evalBQWithLog O₂ p w := by
  induction p with
  | id => intro _ _; rfl
  | const _ => intro _ _; rfl
  | proj1 => intro _ _; rfl
  | querySameLen =>
    intro w hag
    simp only [evalBQWithLog] at hag ⊢
    split at hag
    · rename_i hc
      rw [if_pos hc, if_pos hc]
      have hq : O₁ (tdec w).2 = O₂ (tdec w).2 := hag (tdec w).2 (List.mem_cons_self ..)
      rw [hq]
    · rename_i hc
      rw [if_neg hc, if_neg hc]
  | pmap p ih =>
    intro w hag
    simp only [evalBQWithLog] at hag ⊢
    rw [ih (tdec w).1 hag]
  | guard c k p ih =>
    intro w hag
    simp only [evalBQWithLog] at hag ⊢
    split at hag
    · rename_i hc
      rw [if_pos hc, if_pos hc]
      exact ih w hag
    · rename_i hc
      rw [if_neg hc, if_neg hc]
  | comp q p ihq ihp =>
    intro w hag
    simp only [evalBQWithLog] at hag ⊢
    have h1 : evalBQWithLog O₁ p w = evalBQWithLog O₂ p w :=
      ihp w (fun u hu => hag u (List.mem_append_left _ hu))
    have h2 : evalBQWithLog O₁ q (evalBQWithLog O₁ p w).1 = evalBQWithLog O₂ q (evalBQWithLog O₁ p w).1 :=
      ihq (evalBQWithLog O₁ p w).1 (fun u hu => hag u (List.mem_append_right _ hu))
    rw [← h1, h2]
  | branch cond t f ihc iht ihf =>
    intro w hag
    simp only [evalBQWithLog] at hag ⊢
    split at hag
    · rename_i hc
      have h1 : evalBQWithLog O₁ cond w = evalBQWithLog O₂ cond w :=
        ihc w (fun u hu => hag u (List.mem_append_left _ hu))
      have h2 : evalBQWithLog O₁ t w = evalBQWithLog O₂ t w :=
        iht w (fun u hu => hag u (List.mem_append_right _ hu))
      rw [if_pos hc, ← h1, if_pos hc, h2]
    · rename_i hc
      have h1 : evalBQWithLog O₁ cond w = evalBQWithLog O₂ cond w :=
        ihc w (fun u hu => hag u (List.mem_append_left _ hu))
      have h2 : evalBQWithLog O₁ f w = evalBQWithLog O₂ f w :=
        ihf w (fun u hu => hag u (List.mem_append_right _ hu))
      rw [if_neg hc, ← h1, if_neg hc, h2]

/-- Bounded-query calculus `bqModel O`: restricts the program grammar to `BoundedQueryProg` while
    charging the **exact same output-length cost `((evalBQWithLog O p w).1).length`** on every run
    as `fnModel`. -/
def bqModel (O : BitWord → Bool) : DeclaredCalculus BitWord where
  size := List.length
  Prog := BoundedQueryProg
  eval p w := (evalBQWithLog O p w).1
  cost p w := ((evalBQWithLog O p w).1).length
  yes := [true]
  no := []
  no_ne_yes := by decide
  noSizeBound := 0
  size_no := Nat.le_refl 0
  comp := .comp
  κ := 1
  comp_eval _ _ _ := rfl
  comp_cost q p w := by
    show (evalBQWithLog O q (evalBQWithLog O p w).1).1.length ≤
      1 * ((evalBQWithLog O p w).1.length +
           (evalBQWithLog O q (evalBQWithLog O p w).1).1.length + w.length + 1)
    omega
  size_law _ _ := Nat.le_add_right _ _

def bqPairLen (O : BitWord → Bool) : PairLen (bqModel O) tpair where
  pairConst := 2
  pair_size x y := fnPairLen.pair_size x y

def bqPairing (O : BitWord → Bool) : Pairing (bqModel O) where
  pair := tpair
  pairLen := bqPairLen O
  fst := .proj1
  fst_eval x y := by show (tdec (tpair x y)).1 = x; rw [tdec_tpair]
  fst_poly := ⟨⟨1, 1⟩, fun w => by
    show (tdec w).1.length ≤ 1 * (w.length + 1) ^ 1
    have h1 := (tdec_length w).1
    rw [Nat.pow_one, Nat.one_mul]; omega⟩

def bqPairTransport (O : BitWord → Bool) : PairTransport (bqModel O) (bqPairing O) where
  pmap := .pmap
  pmap_eval h x y := by
    show tpair (evalBQWithLog O h (tdec (tpair x y)).1).1 (tdec (tpair x y)).2 =
      tpair (evalBQWithLog O h x).1 y
    rw [tdec_tpair]
  pmap_poly h hh := by
    rcases hh with ⟨⟨c, k⟩, hb⟩
    refine ⟨⟨2 * c + 3, k + 1⟩, fun w => ?_⟩
    show (dblWord (evalBQWithLog O h (tdec w).1).1 ++ true :: false :: (tdec w).2).length ≤
      (2 * c + 3) * (w.length + 1) ^ (k + 1)
    rw [List.length_append, dblWord_length]
    simp only [List.length_cons]
    have hdec1 := (tdec_length w).1
    have hdec2 := (tdec_length w).2
    have hpow_mono : ((tdec w).1.length + 1) ^ k ≤ (w.length + 1) ^ k :=
      Nat.pow_le_pow_left (Nat.succ_le_succ hdec1) k
    have hlen_h : (evalBQWithLog O h (tdec w).1).1.length ≤ c * (w.length + 1) ^ k :=
      Nat.le_trans (hb (tdec w).1) (Nat.mul_le_mul_left c hpow_mono)
    have hpow_step : (w.length + 1) ^ k ≤ (w.length + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.le_succ k)
    have hlen_h2 : (evalBQWithLog O h (tdec w).1).1.length ≤ c * (w.length + 1) ^ (k + 1) :=
      Nat.le_trans hlen_h (Nat.mul_le_mul_left c hpow_step)
    have hw_pow : w.length + 1 ≤ (w.length + 1) ^ (k + 1) := by
      have h1 : (w.length + 1) ^ 1 ≤ (w.length + 1) ^ (k + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.le_add_left 1 k)
      simpa [Nat.pow_one] using h1
    have hmul : (2 * c + 3) * (w.length + 1) ^ (k + 1) =
        2 * (c * (w.length + 1) ^ (k + 1)) + 3 * (w.length + 1) ^ (k + 1) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hmul]
    omega
  guard B e := .guard B.c B.k e
  guard_eval B e x y := by
    show (if (tdec (tpair x y)).2.length ≤ B.c * ((tdec (tpair x y)).1.length + 1) ^ B.k
      then evalBQWithLog O e (tpair x y) else ([], [])).1 =
      if y.length ≤ B.c * (x.length + 1) ^ B.k then (evalBQWithLog O e (tpair x y)).1 else []
    rw [tdec_tpair]
    dsimp only
    split <;> rfl
  guard_poly B e he := by
    rcases he with ⟨Be, hbe⟩
    refine ⟨Be, fun w => ?_⟩
    show (if (tdec w).2.length ≤ B.c * ((tdec w).1.length + 1) ^ B.k
      then evalBQWithLog O e w else ([], [])).1.length ≤ Be.eval w.length
    split
    · exact hbe w
    · exact Nat.zero_le _

/-- Same-length witness language for oracle `O`: asks whether some second end `y` of length `|x|`
    receives `true` from `O`. -/
def searchLang (O : BitWord → Bool) (x : BitWord) : Prop :=
  ∃ y : BitWord, y.length = x.length ∧ O y = true

private theorem querySameLen_cost_le_one (O : BitWord → Bool) (w : BitWord) :
    (bqModel O).cost .querySameLen w ≤ 1 := by
  show (if (tdec w).1.length == (tdec w).2.length then
    (if O (tdec w).2 then ([true] : BitWord) else [], [(tdec w).2]) else ([], [])).1.length ≤ 1
  split
  · dsimp only
    split
    · exact Nat.le_refl 1
    · exact Nat.zero_le 1
  · exact Nat.zero_le 1

private theorem searchLang_in_bqNP (O : BitWord → Bool) :
    InNP (bqModel O) (bqPairing O) (searchLang O) := by
  let R : BitWord → BitWord → Prop := fun x y => x.length = y.length ∧ O y = true
  have hpoly : PolyProg (bqModel O) .querySameLen := by
    refine ⟨⟨1, 0⟩, fun w => ?_⟩
    dsimp only [PolyBound.eval]
    rw [Nat.pow_zero, Nat.mul_one]
    exact querySameLen_cost_le_one O w
  have hcheck : PolyCheckableRel (bqModel O) (bqPairing O) R := by
    refine ⟨.querySameLen, hpoly, fun x y => ?_⟩
    show (x.length = y.length ∧ O y = true) ↔
      (if (tdec (tpair x y)).1.length == (tdec (tpair x y)).2.length then
        (if O (tdec (tpair x y)).2 then ([true] : BitWord) else [], [(tdec (tpair x y)).2])
       else ([], [])).1 = [true]
    rw [tdec_tpair]
    dsimp only
    cases hlen : (x.length == y.length) with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      refine ⟨fun ⟨heq, _⟩ => ?_, fun h => nomatch h⟩
      rw [beq_iff_eq.mpr heq] at hlen
      exact Bool.noConfusion hlen
    | true =>
      have heq : x.length = y.length := beq_iff_eq.mp hlen
      simp only [if_true]
      cases hO : O y with
      | false =>
        exact ⟨fun ⟨_, hy⟩ => Bool.noConfusion hy, fun h => nomatch h⟩
      | true =>
        exact ⟨fun _ => rfl, fun _ => ⟨heq, rfl⟩⟩
  refine ⟨⟨1, 1⟩, R, hcheck, fun x => ?_⟩
  constructor
  · rintro ⟨y, hyl, hyO⟩
    refine ⟨y, ?_, hyl.symm, hyO⟩
    dsimp only [bqModel, PolyBound.eval]
    rw [Nat.pow_one, Nat.one_mul]; omega
  · rintro ⟨y, _, hxy, hyO⟩
    exact ⟨y, hxy.symm, hyO⟩

-- Constructive total encoding of `BoundedQueryProg` and `2^n` finite word counting

def encodeBQProg : BoundedQueryProg → Nat
  | .id => 0
  | .const w => 8 * encodeWord w + 1
  | .proj1 => 2
  | .querySameLen => 3
  | .pmap p => 8 * encodeBQProg p + 4
  | .guard c k p => 8 * pairPos c (pairPos k (encodeBQProg p)) + 5
  | .comp q p => 8 * pairPos (encodeBQProg q) (encodeBQProg p) + 6
  | .branch cond t f =>
      8 * pairPos (encodeBQProg cond) (pairPos (encodeBQProg t) (encodeBQProg f)) + 7

def decodeBQProg (n : Nat) : Option BoundedQueryProg :=
  let payload := n / 8
  match n % 8 with
  | 0 => if payload = 0 then some .id else none
  | 1 => some (.const (decodeWord payload))
  | 2 => if payload = 0 then some .proj1 else none
  | 3 => if payload = 0 then some .querySameLen else none
  | 4 =>
    if _ : payload < n then
      (decodeBQProg payload).map BoundedQueryProg.pmap
    else none
  | 5 =>
    if hpos : 0 < payload then
      let r1 := factor2 payload
      if hpos2 : 0 < r1.2 then
        let r2 := factor2 r1.2
        have _ : r1.2 < payload := snd_factor2_lt hpos
        have _ : r2.2 < r1.2 := snd_factor2_lt hpos2
        have _ : r2.2 < n := by omega
        (decodeBQProg r2.2).map (BoundedQueryProg.guard r1.1 r2.1)
      else none
    else none
  | 6 =>
    if hpos : 0 < payload then
      let r := factor2 payload
      have _ : r.1 < payload := fst_factor2_lt hpos
      have _ : r.2 < payload := snd_factor2_lt hpos
      have _ : r.1 < n := by omega
      have _ : r.2 < n := by omega
      match decodeBQProg r.1, decodeBQProg r.2 with
      | some q, some p => some (.comp q p)
      | _, _ => none
    else none
  | _ =>
    if hpos : 0 < payload then
      let r1 := factor2 payload
      if hpos2 : 0 < r1.2 then
        let r2 := factor2 r1.2
        have _ : r1.1 < payload := fst_factor2_lt hpos
        have _ : r1.2 < payload := snd_factor2_lt hpos
        have _ : r2.1 < r1.2 := fst_factor2_lt hpos2
        have _ : r2.2 < r1.2 := snd_factor2_lt hpos2
        have _ : r1.1 < n := by omega
        have _ : r2.1 < n := by omega
        have _ : r2.2 < n := by omega
        match decodeBQProg r1.1, decodeBQProg r2.1, decodeBQProg r2.2 with
        | some cond, some t, some f => some (.branch cond t f)
        | _, _, _ => none
      else none
    else none
termination_by n

private theorem pairPos_pos (a b : Nat) : 0 < pairPos a b :=
  Nat.mul_pos (Nat.pow_pos (a := 2) (n := a) (by decide)) (Nat.succ_pos _)

private theorem decode_encodeBQProg (p : BoundedQueryProg) :
    decodeBQProg (encodeBQProg p) = some p := by
  induction p with
  | id => rw [encodeBQProg, decodeBQProg]; rfl
  | const w =>
    rw [encodeBQProg, decodeBQProg]
    have hdiv : (8 * encodeWord w + 1) / 8 = encodeWord w := by omega
    have hmod : (8 * encodeWord w + 1) % 8 = 1 := by omega
    simp only [hdiv, hmod, decode_encodeWord]
  | proj1 => rw [encodeBQProg, decodeBQProg]; rfl
  | querySameLen => rw [encodeBQProg, decodeBQProg]; rfl
  | pmap p ih =>
    rw [encodeBQProg, decodeBQProg]
    have hdiv : (8 * encodeBQProg p + 4) / 8 = encodeBQProg p := by omega
    have hmod : (8 * encodeBQProg p + 4) % 8 = 4 := by omega
    have hlt : encodeBQProg p < 8 * encodeBQProg p + 4 := by omega
    simp only [hdiv, hmod, hlt, dite_true, ih, Option.map_some]
  | guard c k p ih =>
    rw [encodeBQProg, decodeBQProg]
    have hdiv : (8 * pairPos c (pairPos k (encodeBQProg p)) + 5) / 8 =
        pairPos c (pairPos k (encodeBQProg p)) := by omega
    have hmod : (8 * pairPos c (pairPos k (encodeBQProg p)) + 5) % 8 = 5 := by omega
    have hp1 := pairPos_pos c (pairPos k (encodeBQProg p))
    have hp2 := pairPos_pos k (encodeBQProg p)
    simp only [hdiv, hmod, hp1, dite_true, factor2_pairPos, hp2, ih, Option.map_some]
  | comp q p ihq ihp =>
    rw [encodeBQProg, decodeBQProg]
    have hdiv : (8 * pairPos (encodeBQProg q) (encodeBQProg p) + 6) / 8 =
        pairPos (encodeBQProg q) (encodeBQProg p) := by omega
    have hmod : (8 * pairPos (encodeBQProg q) (encodeBQProg p) + 6) % 8 = 6 := by omega
    have hp1 := pairPos_pos (encodeBQProg q) (encodeBQProg p)
    simp only [hdiv, hmod, hp1, dite_true, factor2_pairPos, ihq, ihp]
  | branch cond t f ihc iht ihf =>
    rw [encodeBQProg, decodeBQProg]
    have hdiv :
        (8 * pairPos (encodeBQProg cond) (pairPos (encodeBQProg t) (encodeBQProg f)) + 7) / 8 =
          pairPos (encodeBQProg cond) (pairPos (encodeBQProg t) (encodeBQProg f)) := by omega
    have hmod :
        (8 * pairPos (encodeBQProg cond) (pairPos (encodeBQProg t) (encodeBQProg f)) + 7) % 8 = 7 := by
      omega
    have hp1 := pairPos_pos (encodeBQProg cond) (pairPos (encodeBQProg t) (encodeBQProg f))
    have hp2 := pairPos_pos (encodeBQProg t) (encodeBQProg f)
    simp only [hdiv, hmod, hp1, dite_true, factor2_pairPos, hp2, ihc, iht, ihf]

/-- All `2^n` binary words of exact length `n` in lexicographic order. -/
def allWordsExact : Nat → List BitWord
  | 0 => [[]]
  | n + 1 => (allWordsExact n).map (false :: ·) ++ (allWordsExact n).map (true :: ·)

private theorem allWordsExact_card : ∀ n : Nat, (allWordsExact n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allWordsExact, List.length_append, List.length_map, allWordsExact_card n, Nat.pow_succ]
    omega

private theorem allWordsExact_length : ∀ (n : Nat) (w : BitWord), w ∈ allWordsExact n → w.length = n
  | 0, w, hw => by simp [allWordsExact] at hw; subst hw; rfl
  | n + 1, w, hw => by
    simp only [allWordsExact, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp [allWordsExact_length n u hu]
    · simp [allWordsExact_length n u hu]

private theorem nodup_map_cons (b : Bool) {xs : List BitWord} (h : xs.Nodup) :
    (xs.map (b :: ·)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact h.1 ((List.cons.inj heq).2 ▸ hy)

private theorem allWordsExact_nodup (n : Nat) : (allWordsExact n).Nodup := by
  induction n with
  | zero =>
    rw [allWordsExact, List.nodup_cons]
    exact ⟨fun h => List.not_mem_nil h, List.nodup_nil⟩
  | succ n ih =>
    unfold allWordsExact
    rw [List.nodup_append]
    refine ⟨nodup_map_cons false ih, nodup_map_cons true ih, ?_⟩
    intro x hx y hy heq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact Bool.noConfusion (List.cons.inj heq).1

private theorem self_lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := self_lt_two_pow n
    have hpos : 0 < 2 ^ n := Nat.pow_pos (a := 2) (n := n) (by decide)
    rw [Nat.pow_succ]
    omega

private theorem filter_beq_nil_of_not_mem {α : Type} [BEq α] [LawfulBEq α] {a : α} {xs : List α}
    (h : a ∉ xs) : xs.filter (· == a) = [] := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have hba : b ≠ a := fun he => h (he ▸ List.mem_cons_self ..)
    have hbf : (b == a) = false := beq_false_of_ne hba
    simp only [List.filter_cons, hbf, Bool.false_eq_true, if_false]
    exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

private theorem filter_beq_nodup_le_one {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (hnd : xs.Nodup) (q : α) :
    (xs.filter (· == q)).length ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le 1
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases h : (a == q) with
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false]
      exact ih hnd.2
    | true =>
      have haq : a = q := beq_iff_eq.mp h
      subst haq
      have hzero : (rest.filter (· == a)).length = 0 := by
        rw [filter_beq_nil_of_not_mem hnd.1]; rfl
      simp only [List.filter_cons, h, if_true, List.length_cons, hzero]
      exact Nat.le_refl 1

private theorem filter_contains_le {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (hnd : xs.Nodup) (qs : List α) :
    (xs.filter fun y => qs.contains y).length ≤ qs.length := by
  induction qs with
  | nil =>
    have hnil : ∀ ys : List α, (ys.filter fun _ => false) = [] := fun ys => by
      induction ys with
      | nil => rfl
      | cons _ _ ih => simp only [List.filter_cons, Bool.false_eq_true, if_false, ih]
    simp only [List.contains_nil, hnil xs, List.length_nil]
    exact Nat.le_refl 0
  | cons q rest ih =>
    have hsplit : ∀ {ys : List α},
        (ys.filter fun y => (q :: rest).contains y).length ≤
        (ys.filter (· == q)).length + (ys.filter fun y => rest.contains y).length := by
      intro ys
      induction ys with
      | nil => exact Nat.le_refl 0
      | cons y ys ihy =>
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        have hhead : (q :: rest).contains y = (y == q || rest.contains y) := List.contains_cons
        rw [hhead]
        cases h1 : (y == q) <;> cases h2 : rest.contains y <;>
          simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true,
            List.length_cons] <;> omega
    have h1 := filter_beq_nodup_le_one hnd q
    have h2 := hsplit (ys := xs)
    simp only [List.length_cons]
    omega

private theorem filter_compl_sum {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega

/-- Constructive selection of the first length-`L` word not occurring in `qs`. -/
def firstUnqueried (L : Nat) (qs : List BitWord) : Option BitWord :=
  ((allWordsExact L).filter fun y => !(qs.contains y)).head?

private theorem firstUnqueried_some {L : Nat} {qs : List BitWord} (hlt : qs.length < 2 ^ L) :
    ∃ y : BitWord, firstUnqueried L qs = some y ∧ y.length = L ∧ qs.contains y = false := by
  have hle := filter_contains_le (allWordsExact_nodup L) qs
  have hcard := allWordsExact_card L
  have hsum : ((allWordsExact L).filter fun y => qs.contains y).length +
      ((allWordsExact L).filter fun y => !(qs.contains y)).length = 2 ^ L := by
    rw [← hcard]; exact filter_compl_sum (allWordsExact L) (fun y => qs.contains y)
  have hpos : 0 < ((allWordsExact L).filter fun y => !(qs.contains y)).length :=
    Nat.lt_of_add_lt_add_left (n := ((allWordsExact L).filter fun y => qs.contains y).length)
      (by rw [Nat.add_zero, hsum]; exact Nat.lt_of_le_of_lt hle hlt)
  unfold firstUnqueried
  cases hf : ((allWordsExact L).filter fun y => !(qs.contains y)) with
  | nil => rw [hf] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  | cons y _ =>
    have hmem : y ∈ (allWordsExact L).filter fun y => !(qs.contains y) := by
      rw [hf]; exact List.mem_cons_self ..
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hmem
    refine ⟨y, rfl, allWordsExact_length L y h1, ?_⟩
    cases hc : qs.contains y
    · rfl
    · rw [hc] at h2; exact Bool.noConfusion h2

def maxQueryLen (base : Nat) (qs : List BitWord) : Nat :=
  qs.foldl (fun acc w => max acc w.length) base

private theorem maxQueryLen_ge_base (base : Nat) (qs : List BitWord) :
    base ≤ maxQueryLen base qs := by
  unfold maxQueryLen
  induction qs generalizing base with
  | nil => exact Nat.le_refl base
  | cons w ws ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left base w.length) (ih (max base w.length))

private theorem maxQueryLen_ge_mem (base : Nat) (qs : List BitWord) :
    ∀ w ∈ qs, w.length ≤ maxQueryLen base qs := by
  unfold maxQueryLen
  induction qs generalizing base with
  | nil => intro _ h; exact nomatch h
  | cons u us ih =>
    intro w hw
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Nat.le_trans (Nat.le_max_right base w.length)
        (maxQueryLen_ge_base (max base w.length) us)
    · exact ih (max base u.length) w hw'

/-- Constructive length-separated stage diagonalization `(nextFreeLen, positiveWitnesses)`. -/
def diagStage : Nat → Nat × List BitWord
  | 0 => (1, [])
  | e + 1 =>
    let prev := diagStage e
    let curLen := prev.1
    let pos := prev.2
    match decodeBQProg e with
    | none => (curLen + 1, pos)
    | some p =>
      let L := curLen + queryBudget p + 1
      let x := List.replicate L false
      let O_e : BitWord → Bool := fun w => pos.contains w
      let r := evalBQWithLog O_e p x
      let nextLen := maxQueryLen L r.2 + 1
      if r.1 == [true] then
        (nextLen, pos)
      else
        match firstUnqueried L r.2 with
        | some y => (nextLen, y :: pos)
        | none => (nextLen, pos)

private theorem diagStage_succ (e : Nat) :
    diagStage (e + 1) =
      let prev := diagStage e
      let curLen := prev.1
      let pos := prev.2
      match decodeBQProg e with
      | none => (curLen + 1, pos)
      | some p =>
        let L := curLen + queryBudget p + 1
        let x := List.replicate L false
        let O_e : BitWord → Bool := fun w => pos.contains w
        let r := evalBQWithLog O_e p x
        let nextLen := maxQueryLen L r.2 + 1
        if r.1 == [true] then
          (nextLen, pos)
        else
          match firstUnqueried L r.2 with
          | some y => (nextLen, y :: pos)
          | none => (nextLen, pos) := rfl

private theorem diagStage_len_lt_succ (e : Nat) : (diagStage e).1 < (diagStage (e + 1)).1 := by
  rw [diagStage_succ]
  dsimp only
  cases decodeBQProg e with
  | none => exact Nat.lt_succ_self _
  | some p =>
    dsimp only
    have hge := maxQueryLen_ge_base ((diagStage e).1 + queryBudget p + 1)
      (evalBQWithLog (fun w => (diagStage e).2.contains w) p
        (List.replicate ((diagStage e).1 + queryBudget p + 1) false)).2
    split
    · dsimp only; omega
    · cases firstUnqueried ((diagStage e).1 + queryBudget p + 1)
        (evalBQWithLog (fun w => (diagStage e).2.contains w) p
          (List.replicate ((diagStage e).1 + queryBudget p + 1) false)).2 <;> dsimp only <;> omega

private theorem diagStage_len_mono {a b : Nat} (h : a ≤ b) : (diagStage a).1 ≤ (diagStage b).1 := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp h
    subst ha0; exact Nat.le_refl _
  | succ b ih =>
    if heq : a = b + 1 then
      subst heq; exact Nat.le_refl _
    else
      have hle : a ≤ b := by omega
      exact Nat.le_trans (ih hle) (Nat.le_of_lt (diagStage_len_lt_succ b))

private theorem diagStage_len_gt_index (e : Nat) : e < (diagStage e).1 := by
  induction e with
  | zero => exact Nat.zero_lt_one
  | succ e ih =>
    have hlt := diagStage_len_lt_succ e
    omega

private theorem diagStage_pos_subset (e : Nat) :
    ∀ w ∈ (diagStage e).2, w ∈ (diagStage (e + 1)).2 := by
  intro w hw
  rw [diagStage_succ]
  dsimp only
  cases decodeBQProg e with
  | none => exact hw
  | some p =>
    dsimp only
    split
    · exact hw
    · cases firstUnqueried ((diagStage e).1 + queryBudget p + 1)
        (evalBQWithLog (fun w => (diagStage e).2.contains w) p
          (List.replicate ((diagStage e).1 + queryBudget p + 1) false)).2 with
      | none => exact hw
      | some y => exact List.mem_cons_of_mem y hw

private theorem diagStage_new_ge (e : Nat) :
    ∀ w ∈ (diagStage (e + 1)).2, w ∈ (diagStage e).2 ∨ (diagStage e).1 ≤ w.length := by
  intro w hw
  rw [diagStage_succ] at hw
  dsimp only at hw
  cases hdec : decodeBQProg e with
  | none =>
    rw [hdec] at hw
    exact Or.inl hw
  | some p =>
    rw [hdec] at hw
    dsimp only at hw
    split at hw
    · exact Or.inl hw
    · let L := (diagStage e).1 + queryBudget p + 1
      have hqb := queries_le_budget (fun u => (diagStage e).2.contains u) p (List.replicate L false)
      have hpow : queryBudget p < 2 ^ L := by
        have hs := self_lt_two_pow L
        omega
      have hlt :
          (evalBQWithLog (fun u => (diagStage e).2.contains u) p (List.replicate L false)).2.length <
            2 ^ L :=
        Nat.lt_of_le_of_lt hqb hpow
      obtain ⟨y, hy_eq, hy_len, _⟩ := firstUnqueried_some hlt
      rw [hy_eq] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · right; omega
      · exact Or.inl hw'

private theorem diagStage_pos_lt_bound (e : Nat) :
    ∀ w ∈ (diagStage e).2, w.length < (diagStage e).1 := by
  induction e with
  | zero => intro _ h; exact nomatch h
  | succ e ih =>
    intro w hw
    rw [diagStage_succ] at hw ⊢
    dsimp only at hw ⊢
    cases hdec : decodeBQProg e with
    | none =>
      rw [hdec] at hw
      dsimp only at hw ⊢
      exact Nat.lt_succ_of_lt (ih w hw)
    | some p =>
      rw [hdec] at hw
      dsimp only at hw ⊢
      let L := (diagStage e).1 + queryBudget p + 1
      let r := evalBQWithLog (fun u => (diagStage e).2.contains u) p (List.replicate L false)
      have hLge : (diagStage e).1 < maxQueryLen L r.2 + 1 := by
        have h1 := maxQueryLen_ge_base L r.2
        omega
      cases hcond : ((evalBQWithLog (fun u => (diagStage e).2.contains u) p
          (List.replicate ((diagStage e).1 + queryBudget p + 1) false)).1 == [true]) with
      | true =>
        simp only [hcond, if_true] at hw ⊢
        exact Nat.lt_trans (ih w hw) hLge
      | false =>
        simp only [hcond, Bool.false_eq_true, if_false] at hw ⊢
        have hqb := queries_le_budget (fun u => (diagStage e).2.contains u) p (List.replicate L false)
        have hpow : queryBudget p < 2 ^ L := by
          have hs := self_lt_two_pow L
          omega
        obtain ⟨y, hy_eq, hy_len, _⟩ := firstUnqueried_some (Nat.lt_of_le_of_lt hqb hpow)
        rw [hy_eq] at hw ⊢
        dsimp only at hw ⊢
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_succ_of_le (hy_len ▸ maxQueryLen_ge_base _ _)
        · exact Nat.lt_trans (ih w hw') hLge

private theorem diagStage_stable {a b : Nat} (hab : a ≤ b) {w : BitWord}
    (hw : w.length < (diagStage a).1) :
    (diagStage b).2.contains w = (diagStage a).2.contains w := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp hab
    subst ha0; rfl
  | succ b ih =>
    if heq : a = b + 1 then
      subst heq; rfl
    else
      have hle : a ≤ b := by omega
      have hprev := ih hle
      have hbound_b : w.length < (diagStage b).1 := Nat.lt_of_lt_of_le hw (diagStage_len_mono hle)
      have hiff : w ∈ (diagStage (b + 1)).2 ↔ w ∈ (diagStage b).2 := by
        constructor
        · intro hmem
          rcases diagStage_new_ge b w hmem with h_old | h_big
          · exact h_old
          · omega
        · exact diagStage_pos_subset b w
      cases hc1 : (diagStage (b + 1)).2.contains w <;> cases hc2 : (diagStage b).2.contains w
      · exact hprev.symm.trans rfl |>.symm |> fun h => hc2 ▸ h
      · exfalso
        have hm2 : w ∈ (diagStage b).2 := List.contains_iff_mem.mp hc2
        have hm1 : w ∈ (diagStage (b + 1)).2 := hiff.mpr hm2
        rw [List.contains_iff_mem.mpr hm1] at hc1
        exact Bool.noConfusion hc1
      · exfalso
        have hm1 : w ∈ (diagStage (b + 1)).2 := List.contains_iff_mem.mp hc1
        have hm2 : w ∈ (diagStage b).2 := hiff.mp hm1
        rw [List.contains_iff_mem.mpr hm2] at hc2
        exact Bool.noConfusion hc2
      · exact hc2 ▸ hprev

/-- Fixed computable diagonal oracle (`0 Classical.choice`). -/
def diagOracle (w : BitWord) : Bool :=
  (diagStage (w.length + 1)).2.contains w

private theorem diagOracle_eq_stage {e : Nat} {w : BitWord} (hw : w.length < (diagStage e).1) :
    diagOracle w = (diagStage e).2.contains w := by
  unfold diagOracle
  if hle : e ≤ w.length + 1 then
    exact diagStage_stable hle hw
  else
    have hle' : w.length + 1 ≤ e := by omega
    have hw_idx : w.length < (diagStage (w.length + 1)).1 :=
      Nat.lt_of_succ_lt (diagStage_len_gt_index (w.length + 1))
    exact (diagStage_stable hle' hw_idx).symm

/-- Explicit diagonal input length assigned to program `p` at stage `encodeBQProg p`. -/
def diagInputLen (p : BoundedQueryProg) : Nat :=
  (diagStage (encodeBQProg p)).1 + queryBudget p + 1

/-- Explicit diagonal input `x_p` assigned to program `p`. -/
def diagInput (p : BoundedQueryProg) : BitWord :=
  List.replicate (diagInputLen p) false

/-- Separating language `L_diag` asking whether some word `y` of length `|x|` receives `true` from `diagOracle`. -/
def L_diag (x : BitWord) : Prop :=
  searchLang diagOracle x

private theorem bq_prog_fails_on_diagInput (p : BoundedQueryProg) :
    queryBudget p < 2 ^ (diagInputLen p) ∧
    (allWordsExact (diagInputLen p)).length = 2 ^ (diagInputLen p) ∧
    ¬ (L_diag (diagInput p) ↔ (bqModel diagOracle).eval p (diagInput p) = [true]) := by
  have hpow : queryBudget p < 2 ^ (diagInputLen p) := by
    have hs := self_lt_two_pow (diagInputLen p)
    unfold diagInputLen at hs ⊢
    omega
  refine ⟨hpow, allWordsExact_card (diagInputLen p), ?_⟩
  intro hiff
  have hdec_e : decodeBQProg (encodeBQProg p) = some p := decode_encodeBQProg p
  have hqb :=
    queries_le_budget
      (fun w => (diagStage (encodeBQProg p)).2.contains w)
      p
      (diagInput p)
  have hlt_q :
      (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2.length <
        2 ^ (diagInputLen p) :=
    Nat.lt_of_le_of_lt hqb hpow
  have hstage_fst :
      (diagStage (encodeBQProg p + 1)).1 =
        maxQueryLen (diagInputLen p)
          (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2 + 1 := by
    rw [diagStage_succ, hdec_e]
    dsimp only [diagInput, diagInputLen]
    cases ((evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p
      (List.replicate ((diagStage (encodeBQProg p)).1 + queryBudget p + 1) false)).1 == [true])
    · cases firstUnqueried ((diagStage (encodeBQProg p)).1 + queryBudget p + 1)
        (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p
          (List.replicate ((diagStage (encodeBQProg p)).1 + queryBudget p + 1) false)).2 <;> rfl
    · rfl
  have hnext_gt_q :
      ∀ q ∈ (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2,
        q.length < (diagStage (encodeBQProg p + 1)).1 := by
    intro q hq
    have hmq :=
      maxQueryLen_ge_mem (diagInputLen p)
        (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2 q hq
    rw [hstage_fst]; omega
  have hnext_gt_L : diagInputLen p < (diagStage (encodeBQProg p + 1)).1 := by
    have hmq :=
      maxQueryLen_ge_base (diagInputLen p)
        (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2
    rw [hstage_fst]; omega
  cases hout :
      ((evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).1 == [true]) with
  | true =>
    have hr1 :
        (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).1 = [true] :=
      beq_iff_eq.mp hout
    have hpos_eq : (diagStage (encodeBQProg p + 1)).2 = (diagStage (encodeBQProg p)).2 := by
      rw [diagStage_succ, hdec_e]
      dsimp only
      have hout' :
          ((evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p
            (List.replicate ((diagStage (encodeBQProg p)).1 + queryBudget p + 1) false)).1 == [true]) = true :=
        hout
      rw [if_pos hout']
    have hag :
        ∀ q ∈ (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2,
          (diagStage (encodeBQProg p)).2.contains q = diagOracle q := by
      intro q hq
      rw [diagOracle_eq_stage (hnext_gt_q q hq), hpos_eq]
    have hrun :=
      (evalBQWithLog_agree (fun w => (diagStage (encodeBQProg p)).2.contains w) diagOracle p (diagInput p) hag).symm
    have htrue : (bqModel diagOracle).eval p (diagInput p) = [true] := by
      dsimp only [bqModel]
      rw [hrun, hr1]
    obtain ⟨y, hyl, hyO⟩ := hiff.mpr htrue
    have hyl' : y.length = diagInputLen p := by simpa [diagInput] using hyl
    have hy_lt : y.length < (diagStage (encodeBQProg p + 1)).1 := hyl' ▸ hnext_gt_L
    rw [diagOracle_eq_stage hy_lt, hpos_eq] at hyO
    have hymem : y ∈ (diagStage (encodeBQProg p)).2 := List.contains_iff_mem.mp hyO
    have hy_small : y.length < (diagStage (encodeBQProg p)).1 :=
      diagStage_pos_lt_bound (encodeBQProg p) y hymem
    unfold diagInputLen at hyl'
    omega
  | false =>
    obtain ⟨y, hy_eq, hy_len, hy_notq⟩ := firstUnqueried_some hlt_q
    have hpos_eq : (diagStage (encodeBQProg p + 1)).2 = y :: (diagStage (encodeBQProg p)).2 := by
      rw [diagStage_succ, hdec_e]
      dsimp only
      have hnot_true :
          ¬ (((evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p
            (List.replicate ((diagStage (encodeBQProg p)).1 + queryBudget p + 1) false)).1 == [true]) = true) := by
        change ¬ (((evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).1 == [true]) = true)
        rw [hout]; exact Bool.noConfusion
      rw [if_neg hnot_true]
      have hy_eq' :
          firstUnqueried ((diagStage (encodeBQProg p)).1 + queryBudget p + 1)
            (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p
              (List.replicate ((diagStage (encodeBQProg p)).1 + queryBudget p + 1) false)).2 = some y :=
        hy_eq
      rw [hy_eq']
    have hag :
        ∀ q ∈ (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2,
          (diagStage (encodeBQProg p)).2.contains q = diagOracle q := by
      intro q hq
      rw [diagOracle_eq_stage (hnext_gt_q q hq), hpos_eq]
      have hqy : q ≠ y := by
        intro heq; subst heq
        rw [List.contains_iff_mem.mpr hq] at hy_notq
        exact Bool.noConfusion hy_notq
      have hbf : (q == y) = false := beq_false_of_ne hqy
      rw [List.contains_cons, hbf, Bool.false_or]
    have hrun :=
      (evalBQWithLog_agree (fun w => (diagStage (encodeBQProg p)).2.contains w) diagOracle p (diagInput p) hag).symm
    have hy_in_diag : diagOracle y = true := by
      rw [diagOracle_eq_stage (hy_len ▸ hnext_gt_L), hpos_eq]
      simp
    have hsearch : L_diag (diagInput p) := ⟨y, by simpa [diagInput] using hy_len, hy_in_diag⟩
    have htrue : (bqModel diagOracle).eval p (diagInput p) = [true] := hiff.mp hsearch
    have hr1 :
        (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).1 = [true] := by
      dsimp only [bqModel] at htrue
      rw [← hrun]; exact htrue
    rw [hr1] at hout
    exact Bool.noConfusion hout

private theorem mem_allWordsExact_self : ∀ u : BitWord, u ∈ allWordsExact u.length
  | [] => by simp [allWordsExact]
  | false :: rest => by simp [allWordsExact, mem_allWordsExact_self rest]
  | true :: rest => by simp [allWordsExact, mem_allWordsExact_self rest]

private theorem L_diag_decidable : Nonempty (DecidablePred L_diag) := by
  refine ⟨fun x => ?_⟩
  cases hb : (allWordsExact x.length).any diagOracle with
  | true =>
    refine isTrue ?_
    obtain ⟨y, hymem, hyO⟩ := List.any_eq_true.mp hb
    exact ⟨y, allWordsExact_length x.length y hymem, hyO⟩
  | false =>
    refine isFalse ?_
    rintro ⟨y, hyl, hyO⟩
    have hymem : y ∈ allWordsExact x.length := hyl ▸ mem_allWordsExact_self y
    have hany : (allWordsExact x.length).any diagOracle = true :=
      List.any_eq_true.mpr ⟨y, hymem, hyO⟩
    rw [hany] at hb
    exact Bool.noConfusion hb

/-- **Theorem 3 (`0 Classical.choice`, at most `[propext, Quot.sound]`):**
    `bqModel diagOracle` instantiates all four calculus/pairing structures (`DeclaredCalculus`,
    `PairLen`, `Pairing`, `PairTransport`) on the **exact same pairing `tpair`** and charges the
    **exact same output-length cost `(eval p w).length`** on every run as `fnModel`, yet:
    1. supplying the second end `(x, y)` checks `|y| = |x|` with `1` oracle query (`queryBudget = 1`)
       and output-length charge `≤ 1`, placing `L_diag` in `InNP`;
    2. erasing the second end (`x` alone): every `p : BoundedQueryProg` makes `≤ queryBudget p < 2^n`
       queries at its diagonal input length `n = diagInputLen p` and fails on `diagInput p`, placing
       `L_diag` outside `InP (bqModel diagOracle)` (hence `¬ PEqualsNP (bqModel diagOracle)`);
    3. `L_diag` is decidable and lies inside `InP fnModel`, separating **(a) admitted program grammar**
       from **(b) run charge** as independent `Terms` choices. -/
theorem boundedQuery_outputLength_inNP_not_inP :
    (Nonempty (PairLen (bqModel diagOracle) tpair) ∧
     Nonempty (Pairing (bqModel diagOracle)) ∧
     Nonempty (PairTransport (bqModel diagOracle) (bqPairing diagOracle))) ∧
    (∀ p : BoundedQueryProg, ∀ w : BitWord,
      (bqModel diagOracle).cost p w = ((bqModel diagOracle).eval p w).length) ∧
    (bqPairing diagOracle).pair = fnPairing.pair ∧
    queryBudget .querySameLen = 1 ∧
    (∀ x y : BitWord, (bqModel diagOracle).cost .querySameLen (tpair x y) ≤ 1) ∧
    InNP (bqModel diagOracle) (bqPairing diagOracle) L_diag ∧
    (∀ p : BoundedQueryProg,
      queryBudget p < 2 ^ (diagInputLen p) ∧
      (allWordsExact (diagInputLen p)).length = 2 ^ (diagInputLen p) ∧
      ¬ (L_diag (diagInput p) ↔ (bqModel diagOracle).eval p (diagInput p) = [true])) ∧
    ¬ InP (bqModel diagOracle) L_diag ∧
    ¬ PEqualsNP (bqModel diagOracle) (bqPairing diagOracle) ∧
    InP fnModel L_diag := by
  have hinNP := searchLang_in_bqNP diagOracle
  have hnotP : ¬ InP (bqModel diagOracle) L_diag := by
    rintro ⟨p, _, hdec⟩
    exact (bq_prog_fails_on_diagInput p).2.2 (hdec (diagInput p))
  have hnotEq : ¬ PEqualsNP (bqModel diagOracle) (bqPairing diagOracle) := by
    intro hEq
    exact hnotP ((hEq L_diag).mpr hinNP)
  have hfnP : InP fnModel L_diag :=
    (fnModel_inP_iff_decidable L_diag).mpr L_diag_decidable
  exact ⟨⟨⟨bqPairLen diagOracle⟩, ⟨bqPairing diagOracle⟩, ⟨bqPairTransport diagOracle⟩⟩,
    fun _ _ => rfl,
    rfl,
    rfl,
    fun x y => querySameLen_cost_le_one diagOracle (tpair x y),
    hinNP,
    bq_prog_fails_on_diagInput,
    hnotP,
    hnotEq,
    hfnP⟩

-- ============================================================================
-- 4. Shared-First-End Two-Occurrence Fano Gambit (`[]` — Zero Axioms)
-- ============================================================================

/-- Minimal two-occurrence carrier sharing a single first end while carrying distinct second ends. -/
inductive SharedFirstEndOcc where
  | o0
  | o1
  deriving DecidableEq, Repr

def occFst : SharedFirstEndOcc → Unit
  | .o0 => ()
  | .o1 => ()

def occSnd : SharedFirstEndOcc → Bool
  | .o0 => false
  | .o1 => true

def occSwap : SharedFirstEndOcc → SharedFirstEndOcc
  | .o0 => .o1
  | .o1 => .o0

/-- **Theorem 4 (`[]` — zero axioms):**
    Smallest ontological example separating the two Fano targets on two witnessed occurrences
    `o0, o1` sharing first end `()` (`occFst o0 = occFst o1`, `occSnd o0 ≠ occSnd o1`) under
    record-exchange involution `occSwap`:
    - **Fano Target 1:** lift-existence (`∃ o, occFst o = x`) holds and is preserved under `occSwap`;
    - **Fano Target 2:** deterministic sections `s` (`occFst (s x) = x`) exist, yet no deterministic
      section commutes with `occSwap`. -/
theorem shared_first_end_section_exists_no_swap_equivariant_section :
    occFst .o0 = occFst .o1 ∧
    occSnd .o0 ≠ occSnd .o1 ∧
    (∀ o : SharedFirstEndOcc, occFst (occSwap o) = occFst o) ∧
    occSwap .o0 = .o1 ∧
    occSwap .o1 = .o0 ∧
    (∀ o : SharedFirstEndOcc, occSwap (occSwap o) = o) ∧
    ((∀ x : Unit, ∃ o : SharedFirstEndOcc, occFst o = x) ∧
     (∀ x : Unit, (∃ o : SharedFirstEndOcc, occFst o = x) ↔
                  (∃ o : SharedFirstEndOcc, occFst (occSwap o) = x))) ∧
    (∃ s : Unit → SharedFirstEndOcc, ∀ x : Unit, occFst (s x) = x) ∧
    ¬ ∃ s : Unit → SharedFirstEndOcc,
        (∀ x : Unit, occFst (s x) = x) ∧
        (∀ o : SharedFirstEndOcc, s (occFst (occSwap o)) = occSwap (s (occFst o))) := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, ?_, ⟨?_, ?_⟩, ⟨fun _ => .o0, ?_⟩, ?_⟩
  · intro h; exact Bool.noConfusion h
  · intro o; cases o <;> rfl
  · intro o; cases o <;> rfl
  · intro x; cases x; exact ⟨.o0, rfl⟩
  · intro x
    refine ⟨fun ⟨o, ho⟩ => ⟨o, ?_⟩, fun ⟨o, ho⟩ => ⟨occSwap o, ho⟩⟩
    cases o <;> exact ho
  · intro x; cases x; rfl
  · rintro ⟨s, _, heq⟩
    have h0 : s (occFst (occSwap .o0)) = occSwap (s (occFst .o0)) := heq .o0
    have hfix : s () = occSwap (s ()) := h0
    cases hs : s () with
    | o0 =>
      have hbad : SharedFirstEndOcc.o0 = occSwap .o0 := hs ▸ hfix
      exact SharedFirstEndOcc.noConfusion hbad
    | o1 =>
      have hbad : SharedFirstEndOcc.o1 = occSwap .o1 := hs ▸ hfix
      exact SharedFirstEndOcc.noConfusion hbad

-- ============================================================================
-- 5. Instantiation of `Chalmers.Core.LocalGlobalObstructionSchema`
-- ============================================================================

/-- Second-end erasure obstruction instance on `SharedFirstEndOcc` (`occFst` erases `occSnd`). -/
def sharedFirstEndObstruction :
    Chalmers.Core.LocalGlobalObstructionSchema SharedFirstEndOcc Unit Bool where
  localProj := occFst
  globalTarget := occSnd
  witnessA := .o0
  witnessB := .o1
  localAgree := rfl
  targetDiffer := fun h => Bool.noConfusion h

/-- Concrete witnessed-pair second-end erasure instance on `(x, y)` where `Prod.fst` erases `y`
    while `witnessedPairCheck` distinguishes `([false], [true])` from `([false], [false])` over
    shared first end `[false]`. -/
def witnessedPairCheck (xy : BitWord × BitWord) : Bool :=
  (xy.1.length == xy.2.length) && xy.2.headD false

def witnessedPairErasureObstruction :
    Chalmers.Core.LocalGlobalObstructionSchema (BitWord × BitWord) BitWord Bool where
  localProj := Prod.fst
  globalTarget := witnessedPairCheck
  witnessA := ([false], [false])
  witnessB := ([false], [true])
  localAgree := rfl
  targetDiffer := fun h => Bool.noConfusion h

/-- **Theorem 5 (`[]` — zero axioms, exercising `import ChalmersCore`):**
    Both `SharedFirstEndOcc` (`occFst` vs `occSnd`) and witnessed-pair second-end erasure
    (`Prod.fst` vs `witnessedPairCheck`) instantiate `Chalmers.Core.LocalGlobalObstructionSchema`,
    so by `Chalmers.Core.core_schema_fiber_constancy_iff` neither target factors through the
    second-end-erased projection and no single-valued reconstruction from the first end alone
    recovers both witnessed evaluations. -/
theorem second_end_erasure_instantiates_core_obstruction_schema :
    (¬ Chalmers.Core.FactorsThrough occFst occSnd ∧
     ¬ ∃ recon : Unit → Bool,
         recon (occFst sharedFirstEndObstruction.witnessA) =
           occSnd sharedFirstEndObstruction.witnessA ∧
         recon (occFst sharedFirstEndObstruction.witnessB) =
           occSnd sharedFirstEndObstruction.witnessB) ∧
    (¬ Chalmers.Core.FactorsThrough (Prod.fst : BitWord × BitWord → BitWord) witnessedPairCheck ∧
     ¬ ∃ recon : BitWord → Bool,
         recon (witnessedPairErasureObstruction.witnessA.1) =
           witnessedPairCheck witnessedPairErasureObstruction.witnessA ∧
         recon (witnessedPairErasureObstruction.witnessB.1) =
           witnessedPairCheck witnessedPairErasureObstruction.witnessB) := by
  have h1 :=
    (Chalmers.Core.core_schema_fiber_constancy_iff occFst occSnd).2
      sharedFirstEndObstruction rfl rfl
  have h2 :=
    (Chalmers.Core.core_schema_fiber_constancy_iff
      (Prod.fst : BitWord × BitWord → BitWord) witnessedPairCheck).2
      witnessedPairErasureObstruction rfl rfl
  exact ⟨h1, h2⟩

end Chalmers.WitnessedSecondEndErasure

#print axioms Chalmers.WitnessedSecondEndErasure.p_equals_np_iff_second_end_erasure
#print axioms Chalmers.WitnessedSecondEndErasure.fnModel_inP_and_inNP_iff_nonempty_decidablePred
#print axioms Chalmers.WitnessedSecondEndErasure.boundedQuery_outputLength_inNP_not_inP
#print axioms Chalmers.WitnessedSecondEndErasure.shared_first_end_section_exists_no_swap_equivariant_section
#print axioms Chalmers.WitnessedSecondEndErasure.second_end_erasure_instantiates_core_obstruction_schema
