import GR002.ExactRat
import GR002.GramSchurCompleteness

/-!
# Container-Free Patch Gluing, Schur Capacity, and `C12` Descent Deficit over `Q`

Formalizes Features F4, F5, and F6 over `GR002.ExactRat.Q` and
`GR002.GramSchurCompleteness` (strictly Mathlib-free, Std-free, `sorry`-free,
`native_decide`-free, custom-axiom-free):

1. **Feature F4 (`OverlapTerms`, `PatchNetwork`, `TermsSupplyLink`):**
   Causal-diamond patches and pairwise overlaps defined solely by shared `Terms`
   (rational effect pairings and intrinsic boundary geometry), with no ambient
   global Hilbert space.
2. **Feature F5a (`glue_weak_lp_duality`, `marginal_lp_dual_lower_bound`):**
   Exact L1 coboundary gluing residual and simplex marginal-polytope LP lower
   bounds, certifying the 3-patch pairwise-compatible yet globally obstructed
   Specker triangle (`three_patch_pairwise_compatible_globally_obstructed`).
3. **Feature F5b (`connected_obs_descends_iff_schur_kernel`):**
   Exact equivalence between `mulVec S β = vzero`, span membership
   `linComb C β ∈ span(P)`, and observable descent `DescendsThrough (piOf P)`.
4. **Feature F5c (`supplies_terms_rank_capacity_bound`, `finite_channel_capacity_lower_bound`):**
   Constructive Gaussian elimination kernel theorem (`exists_nontrivial_kernel_of_lt`)
   proving `r ≤ k` boundary `Terms` necessity for arbitrary (even nonlinear)
   decoders, sufficiency of spanning `T` (`supplies_terms_restores_descent`), and
   finite-alphabet channel bit/symbol capacity lower bounds.
5. **Feature F6 (`c12b_incomplete_vs_complete_witness`, `c12_descent_deficit_witness`):**
   Realizes the `C12` / `C12b` null-cone obligations as exact descent-deficit
   witnesses scoped to the supplied finite product family `(P, C)`.

AuthorityEffect: None.
-/

set_option autoImplicit false

namespace GR002.PatchGluingHorizon

open GR002.ExactRat
open GR002.GramSchurCompleteness

/-! ### Section 1: Decidable `QVec`/`Mat`, `skipFin`, and `appendFamily` Helpers -/

private def forallFinDec : ∀ {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)],
    Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | _ + 1, P, inst =>
    match inst 0, @forallFinDec _ (fun i => P i.succ) (fun i => inst i.succ) with
    | isFalse h0, _ => isFalse (fun hall => h0 (hall 0))
    | _, isFalse hs => isFalse (fun hall => hs (fun i => hall i.succ))
    | isTrue h0, isTrue hs => isTrue (fun i => Fin.cases h0 hs i)

local instance {n : Nat} {P : Fin n → Prop} [∀ i, Decidable (P i)] :
    Decidable (∀ i, P i) := forallFinDec P

local instance {n : Nat} : DecidableEq (QVec n) :=
  fun u v =>
    match forallFinDec (fun i => u i = v i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

local instance {m n : Nat} : DecidableEq (Mat m n) :=
  fun A B =>
    match forallFinDec (fun i => A i = B i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

private def existsFinDec : ∀ {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)],
    Decidable (∃ i, P i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => Fin.elim0 i)
  | _ + 1, P, inst =>
    match inst 0, @existsFinDec _ (fun i => P i.succ) (fun i => inst i.succ) with
    | isTrue h0, _ => isTrue ⟨0, h0⟩
    | _, isTrue hs => isTrue ⟨hs.choose.succ, hs.choose_spec⟩
    | isFalse h0, isFalse hs =>
      isFalse (fun ⟨i, hi⟩ => Fin.cases (fun h => h0 h) (fun j h => hs ⟨j, h⟩) i hi)

theorem dotVec_vzero_left {n : Nat} (v : QVec n) : dotVec (vzero : QVec n) v = 0 := by
  dsimp [dotVec, vzero]
  apply sumOver_eq_zero_of_all_zero
  intro i _
  exact Q.zero_mul (v i)

theorem dotVec_vzero_right {n : Nat} (v : QVec n) : dotVec v (vzero : QVec n) = 0 := by
  rw [dotVec_comm]
  exact dotVec_vzero_left v

theorem linComb_vzero {k d : Nat} (V : Fin k → QVec d) :
    linComb V (vzero : QVec k) = vzero := by
  funext a
  dsimp [linComb, vzero]
  apply sumOver_eq_zero_of_all_zero
  intro i _
  exact Q.zero_mul (V i a)

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → Q) :
    sumFin f = f 0 + sumFin (fun i : Fin n => f i.succ) := by
  dsimp [sumFin]
  rw [List.finRange_succ, sumOver_cons]
  have hmap : sumOver (List.map Fin.succ (List.finRange n)) f =
      sumOver (List.finRange n) (fun i => f i.succ) := by
    induction (List.finRange n) with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, sumOver_cons, ih]
  rw [hmap]

theorem sumFin_succ_last {n : Nat} (f : Fin (n + 1) → Q) :
    sumFin f = sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  induction n with
  | zero =>
    rw [sumFin_succ]
    have h0 : sumFin (fun i : Fin 0 => f i.succ) = 0 :=
      sumOver_eq_zero_of_all_zero _ _ (fun i _ => Fin.elim0 i)
    have h0' : sumFin (fun i : Fin 0 => f i.castSucc) = 0 :=
      sumOver_eq_zero_of_all_zero _ _ (fun i _ => Fin.elim0 i)
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h0, h0', hlast, Q.add_zero, Q.zero_add]
  | succ m ih =>
    rw [sumFin_succ, ih (fun i => f i.succ)]
    have hleft : sumFin (fun i : Fin (m + 1) => f i.castSucc) =
        f 0 + sumFin (fun j : Fin m => f j.succ.castSucc) := by
      rw [sumFin_succ]
      rfl
    have hcast : (fun i : Fin m => f i.castSucc.succ) =
        (fun j : Fin m => f j.succ.castSucc) := by
      funext i
      exact congrArg f (Fin.ext rfl)
    rw [hleft, hcast]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast, Q.add_assoc]

def skipFin {r : Nat} (a0 : Fin (r + 1)) (i : Fin r) : Fin (r + 1) :=
  if _ : i.val < a0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipFin_ne {r : Nat} (a0 : Fin (r + 1)) (i : Fin r) : skipFin a0 i ≠ a0 := by
  intro heq
  dsimp [skipFin] at heq
  split at heq
  · next hlt =>
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  · next hge =>
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega

theorem skipFin_inj {r : Nat} (a0 : Fin (r + 1)) {i j : Fin r}
    (h : skipFin a0 i = skipFin a0 j) : i = j := by
  dsimp [skipFin] at h
  split at h <;> split at h
  · have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv
  · have hv := congrArg Fin.val h; dsimp at hv; omega
  · have hv := congrArg Fin.val h; dsimp at hv; omega
  · have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

theorem skipFin_zero {r : Nat} (i : Fin r) : skipFin (0 : Fin (r + 1)) i = i.succ := rfl

theorem skipFin_succ_zero {r : Nat} (a0 : Fin (r + 1)) :
    skipFin a0.succ (0 : Fin (r + 1)) = 0 := rfl

theorem skipFin_succ_succ {r : Nat} (a0 : Fin (r + 1)) (i : Fin r) :
    skipFin a0.succ i.succ = (skipFin a0 i).succ := by
  apply Fin.ext
  dsimp [skipFin]
  have hi : i.succ.val = i.val + 1 := rfl
  have ha : a0.succ.val = a0.val + 1 := rfl
  split <;> split <;> dsimp <;> omega

theorem sumFin_skipFin :
    ∀ {r : Nat} (a0 : Fin (r + 1)) (f : Fin (r + 1) → Q),
      sumFin f = f a0 + sumFin (fun i : Fin r => f (skipFin a0 i))
  | 0, a0, f => by
    have ha0 : a0 = 0 := Fin.ext (by omega)
    subst ha0
    rw [sumFin_succ]
    have h1 : sumFin (fun i : Fin 0 => f i.succ) = 0 :=
      sumOver_eq_zero_of_all_zero _ _ (fun i _ => Fin.elim0 i)
    have h2 : sumFin (fun i : Fin 0 => f (skipFin 0 i)) = 0 :=
      sumOver_eq_zero_of_all_zero _ _ (fun i _ => Fin.elim0 i)
    rw [h1, h2]
  | r' + 1, a0, f => by
    refine Fin.cases ?_ ?_ a0
    · rw [sumFin_succ]
      rfl
    · intro a0'
      rw [sumFin_succ]
      rw [sumFin_skipFin a0' (fun i : Fin (r' + 1) => f i.succ)]
      have hsplit : sumFin (fun i : Fin (r' + 1) => f (skipFin a0'.succ i)) =
          f 0 + sumFin (fun i : Fin r' => f (skipFin a0' i).succ) := by
        rw [sumFin_succ, skipFin_succ_zero]
        congr 1
        congr 1
        funext i
        rw [skipFin_succ_succ]
      rw [hsplit]
      rat_ring

def appendFamily {p k d : Nat} (P : Fin p → QVec d) (T : Fin k → QVec d) :
    Fin (p + k) → QVec d :=
  fun t =>
    if h : t.val < p then P ⟨t.val, h⟩
    else T ⟨t.val - p, by omega⟩

theorem appendFamily_left {p k d : Nat} (P : Fin p → QVec d) (T : Fin k → QVec d)
    (i : Fin p) : appendFamily P T ⟨i.val, by omega⟩ = P i := by
  dsimp [appendFamily]
  rw [dif_pos i.isLt]

theorem appendFamily_right {p k d : Nat} (P : Fin p → QVec d) (T : Fin k → QVec d)
    (j : Fin k) : appendFamily P T ⟨p + j.val, by omega⟩ = T j := by
  dsimp [appendFamily]
  have hj := j.isLt
  have hnot : ¬ (p + j.val < p) := by omega
  rw [dif_neg hnot]
  have heq : (⟨p + j.val - p, by omega⟩ : Fin k) = j := by
    apply Fin.ext
    dsimp
    omega
  rw [heq]

theorem sumFin_append_split {p : Nat} :
    ∀ {k : Nat} (f : Fin (p + k) → Q),
      sumFin f =
        sumFin (fun i : Fin p => f ⟨i.val, by omega⟩) +
        sumFin (fun j : Fin k => f ⟨p + j.val, by omega⟩)
  | 0, f => by
    have h0 : sumFin (fun j : Fin 0 => f ⟨p + j.val, by omega⟩) = 0 :=
      sumOver_eq_zero_of_all_zero _ _ (fun j _ => Fin.elim0 j)
    rw [h0, Q.add_zero]
    rfl
  | k' + 1, f => by
    rw [sumFin_succ_last (n := p + k') f]
    rw [sumFin_append_split (k := k') (fun t : Fin (p + k') => f t.castSucc)]
    rw [sumFin_succ_last (n := k') (fun j : Fin (k' + 1) => f ⟨p + j.val, by omega⟩)]
    have hleft : (fun i : Fin p => f (Fin.castSucc ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p k')⟩)) =
        (fun i : Fin p => f ⟨i.val, by omega⟩) := by
      funext i; exact congrArg f (Fin.ext rfl)
    have hmid : (fun j : Fin k' => f (Fin.castSucc ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩)) =
        (fun j : Fin k' => f ⟨p + j.castSucc.val, by omega⟩) := by
      funext j; exact congrArg f (Fin.ext rfl)
    have hlast : (Fin.last (p + k') : Fin (p + k' + 1)) =
        ⟨p + (Fin.last k').val, by omega⟩ :=
      Fin.ext rfl
    rw [hleft, hmid, hlast, Q.add_assoc]

theorem linComb_append {p k d : Nat} (P : Fin p → QVec d) (T : Fin k → QVec d)
    (α : QVec p) (γ : QVec k) :
    let β : QVec (p + k) := fun t =>
      if h : t.val < p then α ⟨t.val, h⟩ else γ ⟨t.val - p, by omega⟩
    linComb (appendFamily P T) β = vadd (linComb P α) (linComb T γ) := by
  intro β
  funext a
  dsimp [linComb, vadd]
  rw [sumFin_append_split]
  congr 1
  · congr 1
    funext i
    have hβ : β ⟨i.val, by omega⟩ = α i := by
      dsimp [β]; rw [dif_pos i.isLt]
    rw [hβ, appendFamily_left]
  · congr 1
    funext j
    have hj := j.isLt
    have hβ : β ⟨p + j.val, by omega⟩ = γ j := by
      dsimp [β]
      have hnot : ¬ (p + j.val < p) := by omega
      rw [dif_neg hnot]
      have heq : (⟨p + j.val - p, by omega⟩ : Fin k) = j := by
        apply Fin.ext
        dsimp
        omega
      rw [heq]
    rw [hβ, appendFamily_right]

/-! ### Section 2: Container-Free Causal Diamonds & `OverlapTerms` (Feature F4) -/

/-- Shared overlap `Terms` between two causal diamonds, with zero container coordinates. -/
structure OverlapTerms (nEff nGeom : Nat) where
  effectPairings : QVec nEff
  boundaryGeom : QVec nGeom

def overlapTermsMismatchNorm {nEff nGeom : Nat}
    (t1 t2 : OverlapTerms nEff nGeom) : Q :=
  l1Norm (vsub t1.effectPairings t2.effectPairings) +
    l1Norm (vsub t1.boundaryGeom t2.boundaryGeom)

theorem l1Norm_nonneg {n : Nat} (v : QVec n) : 0 ≤ l1Norm v :=
  sumFin_nonneg _ (fun i => qabs_nonneg (v i))

theorem l1Norm_eq_zero_iff {n : Nat} (v : QVec n) :
    l1Norm v = 0 ↔ v = vzero := by
  constructor
  · intro h
    have hall := (sumOver_nonneg_eq_zero_iff (List.finRange n) (fun i => qabs (v i))
      (fun i _ => qabs_nonneg (v i))).mp h
    funext i
    exact (qabs_eq_zero_iff (v i)).mp (hall i (List.mem_finRange i))
  · intro h
    rw [h]
    dsimp [l1Norm, vzero]
    apply sumOver_eq_zero_of_all_zero
    intro i _
    exact qabs_zero

theorem overlapTermsMismatchNorm_nonneg {nEff nGeom : Nat}
    (t1 t2 : OverlapTerms nEff nGeom) :
    0 ≤ overlapTermsMismatchNorm t1 t2 :=
  Q.add_nonneg (l1Norm_nonneg _) (l1Norm_nonneg _)

theorem overlapTermsMismatchNorm_eq_zero_iff {nEff nGeom : Nat}
    (t1 t2 : OverlapTerms nEff nGeom) :
    overlapTermsMismatchNorm t1 t2 = 0 ↔ t1 = t2 := by
  dsimp [overlapTermsMismatchNorm]
  constructor
  · intro h
    have h1nn := l1Norm_nonneg (vsub t1.effectPairings t2.effectPairings)
    have h2nn := l1Norm_nonneg (vsub t1.boundaryGeom t2.boundaryGeom)
    have h1le : l1Norm (vsub t1.effectPairings t2.effectPairings) ≤ 0 := by
      have := Q.add_le_add_left h2nn (l1Norm (vsub t1.effectPairings t2.effectPairings))
      rw [Q.add_zero, h] at this
      exact this
    have h1z : l1Norm (vsub t1.effectPairings t2.effectPairings) = 0 :=
      Q.le_antisymm h1le h1nn
    have h2z : l1Norm (vsub t1.boundaryGeom t2.boundaryGeom) = 0 := by
      rw [h1z, Q.zero_add] at h
      exact h
    have heff_sub : vsub t1.effectPairings t2.effectPairings = vzero :=
      (l1Norm_eq_zero_iff _).mp h1z
    have hgeom_sub : vsub t1.boundaryGeom t2.boundaryGeom = vzero :=
      (l1Norm_eq_zero_iff _).mp h2z
    have heff : t1.effectPairings = t2.effectPairings := by
      funext i
      exact Q.eq_of_sub_eq_zero (congrFun heff_sub i)
    have hgeom : t1.boundaryGeom = t2.boundaryGeom := by
      funext i
      exact Q.eq_of_sub_eq_zero (congrFun hgeom_sub i)
    cases t1; cases t2; simp at heff hgeom; subst heff; subst hgeom; rfl
  · intro h
    subst h
    have hsub1 : vsub t1.effectPairings t1.effectPairings = vzero := by
      funext i; dsimp [vsub, vzero]; exact Q.sub_self _
    have hsub2 : vsub t1.boundaryGeom t1.boundaryGeom = vzero := by
      funext i; dsimp [vsub, vzero]; exact Q.sub_self _
    rw [hsub1, hsub2, (l1Norm_eq_zero_iff (vzero : QVec nEff)).mpr rfl,
      (l1Norm_eq_zero_iff (vzero : QVec nGeom)).mpr rfl, Q.zero_add]

/-- A finite causal diamond patch carrying no ambient Hilbert container. -/
structure CausalDiamondPatch (nEff nGeom : Nat) where
  patchId : Nat
  localTermCount : Nat
  boundaryObsCount : Nat

/-- An overlap `D_src ∩ D_dst` recorded via each observer's shared `OverlapTerms`. -/
structure OverlapEdge (nP nEff nGeom : Nat) where
  src : Fin nP
  dst : Fin nP
  srcView : OverlapTerms nEff nGeom
  dstView : OverlapTerms nEff nGeom

/-- A finite relational network of causal diamonds and overlap `Terms`. -/
structure PatchNetwork (nP nE nEff nGeom : Nat) where
  patches : Fin nP → CausalDiamondPatch nEff nGeom
  overlaps : Fin nE → OverlapEdge nP nEff nGeom

def networkCoboundaryMat {nP nE nEff nGeom : Nat}
    (net : PatchNetwork nP nE nEff nGeom) : Mat nE nP :=
  fun e p =>
    let edge := net.overlaps e
    if edge.src = edge.dst then 0
    else if p = edge.dst then 1
    else if p = edge.src then -1
    else 0

def networkOverlapMismatch {nP nE nEff nGeom : Nat}
    (net : PatchNetwork nP nE nEff nGeom) (idx : Fin nEff) : QVec nE :=
  fun e => (net.overlaps e).dstView.effectPairings idx -
    (net.overlaps e).srcView.effectPairings idx

/-- Provenance link representing `supplies_terms` between patch observers. -/
structure TermsSupplyLink where
  src : Nat
  dst : Nat
  termId : Nat

/-! ### Section 3: Exact Coboundary & Marginal-Polytope `phiGlue` LP Residuals (Feature F5a) -/

def glueRepairCost {m n : Nat} (D : Mat m n) (ω : QVec m) (α : QVec n) : Q :=
  l1Norm (vsub ω (mulVec D α))

def phiGlue {m n : Nat} (D : Mat m n) (ω : QVec m) (α : QVec n) : Q :=
  glueRepairCost D ω α

theorem phiGlue_nonneg {m n : Nat} (D : Mat m n) (ω : QVec m) (α : QVec n) :
    0 ≤ phiGlue D ω α :=
  l1Norm_nonneg _

theorem phiGlue_weak_duality {m n : Nat} (D : Mat m n) (ω : QVec m)
    (y : QVec m) (α : QVec n)
    (hy_bound : linfBound y 1)
    (hy_div : mulVec (transpose D) y = vzero) :
    dotVec y ω ≤ phiGlue D ω α := by
  have h1 : dotVec y (vsub ω (mulVec D α)) ≤ l1Norm (vsub ω (mulVec D α)) := by
    dsimp [dotVec, l1Norm]
    apply sumFin_le
    intro i
    have hbounds := (qabs_le_iff_neg_le_and_le (y i) 1).mp (hy_bound i)
    have hmul := mul_le_weight_mul_qabs (y i) 1 (vsub ω (mulVec D α) i) hbounds.1 hbounds.2
    rwa [Q.one_mul] at hmul
  have h2 : dotVec y (mulVec D α) = 0 := by
    rw [dotVec_mulVec_transpose, hy_div]
    exact dotVec_vzero_left α
  rw [dotVec_sub_right, h2, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero] at h1
  exact h1

theorem phiGlue_eq_zero_iff_coboundary {m n : Nat} (D : Mat m n) (ω : QVec m) :
    (∃ α : QVec n, phiGlue D ω α = 0) ↔ ∃ α : QVec n, mulVec D α = ω := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α, ?_⟩
    have hsub : vsub ω (mulVec D α) = vzero := (l1Norm_eq_zero_iff _).mp hα
    funext i
    exact (Q.eq_of_sub_eq_zero (congrFun hsub i)).symm
  · rintro ⟨α, hα⟩
    refine ⟨α, ?_⟩
    dsimp [phiGlue, glueRepairCost]
    rw [hα]
    have hsub : vsub ω ω = vzero := by
      funext i; dsimp [vsub, vzero]; exact Q.sub_self _
    rw [hsub]
    exact (l1Norm_eq_zero_iff _).mpr rfl

def IsGlueInf {m n : Nat} (D : Mat m n) (ω : QVec m) (phi : Q) : Prop :=
  (∀ α : QVec n, phi ≤ glueRepairCost D ω α) ∧
  (∀ lb : Q, (∀ α : QVec n, lb ≤ glueRepairCost D ω α) → lb ≤ phi)

def IsGlueMin {m n : Nat} (D : Mat m n) (ω : QVec m) (phi : Q) : Prop :=
  IsGlueInf D ω phi ∧ ∃ α : QVec n, glueRepairCost D ω α = phi

theorem dotVec_le_l1Norm_of_linf_one {m : Nat} (y r : QVec m)
    (hy : linfBound y 1) :
    dotVec y r ≤ l1Norm r := by
  dsimp [dotVec, l1Norm]
  apply sumFin_le
  intro i
  have hbounds := (qabs_le_iff_neg_le_and_le (y i) 1).mp (hy i)
  have hmul := mul_le_weight_mul_qabs (y i) 1 (r i) hbounds.1 hbounds.2
  rwa [Q.one_mul] at hmul

theorem glue_weak_lp_duality {m n : Nat} (D : Mat m n) (ω : QVec m)
    (y : QVec m) (α : QVec n)
    (hy_bound : linfBound y 1)
    (hy_div : mulVec (transpose D) y = vzero) :
    dotVec y ω ≤ glueRepairCost D ω α := by
  have h1 : dotVec y (vsub ω (mulVec D α)) ≤ l1Norm (vsub ω (mulVec D α)) :=
    dotVec_le_l1Norm_of_linf_one y (vsub ω (mulVec D α)) hy_bound
  have h2 : dotVec y (mulVec D α) = 0 := by
    rw [dotVec_mulVec_transpose, hy_div]
    exact dotVec_vzero_left α
  rw [dotVec_sub_right, h2, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero] at h1
  exact h1

theorem glue_inf_ge_dual {m n : Nat} (D : Mat m n) (ω : QVec m)
    (y : QVec m) (phi : Q)
    (hy_bound : linfBound y 1)
    (hy_div : mulVec (transpose D) y = vzero)
    (hinf : IsGlueInf D ω phi) :
    dotVec y ω ≤ phi :=
  hinf.2 (dotVec y ω) (fun α => glue_weak_lp_duality D ω y α hy_bound hy_div)

theorem glue_zero_iff_coboundary {m n : Nat} (D : Mat m n) (ω : QVec m) :
    IsGlueMin D ω 0 ↔ ∃ α : QVec n, mulVec D α = ω := by
  constructor
  · rintro ⟨_, ⟨α, hα⟩⟩
    refine ⟨α, ?_⟩
    have hsub : vsub ω (mulVec D α) = vzero := (l1Norm_eq_zero_iff _).mp hα
    funext i
    exact (Q.eq_of_sub_eq_zero (congrFun hsub i)).symm
  · rintro ⟨α, hα⟩
    refine ⟨⟨?_, ?_⟩, ⟨α, ?_⟩⟩
    · intro α'; exact l1Norm_nonneg _
    · intro lb hlb
      have h0 : glueRepairCost D ω α = 0 := by
        dsimp [glueRepairCost]
        rw [hα]
        have hsub : vsub ω ω = vzero := by
          funext i; dsimp [vsub, vzero]; exact Q.sub_self _
        rw [hsub]
        exact (l1Norm_eq_zero_iff _).mpr rfl
      have hle := hlb α
      rwa [h0] at hle
    · dsimp [glueRepairCost]
      rw [hα]
      have hsub : vsub ω ω = vzero := by
        funext i; dsimp [vsub, vzero]; exact Q.sub_self _
      rw [hsub]
      exact (l1Norm_eq_zero_iff _).mpr rfl

theorem glue_obstructed_of_dual_witness {m n : Nat} (D : Mat m n) (ω : QVec m)
    (y : QVec m) (phi : Q)
    (hy_bound : linfBound y 1)
    (hy_div : mulVec (transpose D) y = vzero)
    (hy_pos : 0 < dotVec y ω)
    (hinf : IsGlueInf D ω phi) :
    0 < phi ∧ ¬ (∃ α : QVec n, mulVec D α = ω) := by
  have hle : dotVec y ω ≤ phi := glue_inf_ge_dual D ω y phi hy_bound hy_div hinf
  have hpos : 0 < phi := Q.lt_of_lt_of_le hy_pos hle
  refine ⟨hpos, ?_⟩
  rintro ⟨α, hα⟩
  have h0 : glueRepairCost D ω α = 0 := by
    dsimp [glueRepairCost]
    rw [hα]
    have hsub : vsub ω ω = vzero := by funext i; dsimp [vsub, vzero]; exact Q.sub_self _
    rw [hsub]
    exact (l1Norm_eq_zero_iff _).mpr rfl
  have hphi0 : phi ≤ 0 := by
    have := hinf.1 α
    rwa [h0] at this
  exact Q.not_lt_of_le hphi0 hpos

/-- Simplex probability distribution over `N` global outcomes. -/
def IsProbabilityDist {N : Nat} (p : QVec N) : Prop :=
  (∀ j : Fin N, 0 ≤ p j) ∧ sumFin p = 1

def marginalResidual {m N : Nat} (M : Mat m N) (b : QVec m) (p : QVec N) : Q :=
  l1Norm (vsub b (mulVec M p))

theorem marginal_lp_dual_lower_bound {m N : Nat} (M : Mat m N) (b : QVec m)
    (y : QVec m) (c : Q) (p : QVec N)
    (hy_bound : linfBound y 1)
    (hy_cap : ∀ j : Fin N, mulVec (transpose M) y j ≤ c)
    (hp : IsProbabilityDist p) :
    dotVec y b - c ≤ marginalResidual M b p := by
  have h1 : dotVec y (vsub b (mulVec M p)) ≤ l1Norm (vsub b (mulVec M p)) :=
    dotVec_le_l1Norm_of_linf_one y (vsub b (mulVec M p)) hy_bound
  have h2 : dotVec y (mulVec M p) ≤ c := by
    rw [dotVec_mulVec_transpose]
    dsimp [dotVec]
    have hsum_le : sumFin (fun j : Fin N => mulVec (transpose M) y j * p j) ≤
        sumFin (fun j : Fin N => c * p j) := by
      apply sumFin_le
      intro j
      exact Q.mul_le_mul_of_nonneg_right (hy_cap j) (hp.1 j)
    have hc : sumFin (fun j : Fin N => c * p j) = c := by
      rw [sumFin_const_mul, hp.2, Q.mul_one]
    rwa [hc] at hsum_le
  rw [dotVec_sub_right] at h1
  have hsub : dotVec y b - c ≤ dotVec y b - dotVec y (mulVec M p) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]
    exact Q.add_le_add_left ((Q.neg_le_neg_iff _ _).mpr h2) (dotVec y b)
  exact Q.le_trans hsub h1

theorem no_global_joint_state_of_dual_gap {m N : Nat} (M : Mat m N) (b : QVec m)
    (y : QVec m) (c : Q)
    (hy_bound : linfBound y 1)
    (hy_cap : ∀ j : Fin N, mulVec (transpose M) y j ≤ c)
    (hgap : c < dotVec y b) :
    ∀ p : QVec N, IsProbabilityDist p →
      0 < dotVec y b - c ∧ dotVec y b - c ≤ marginalResidual M b p ∧ mulVec M p ≠ b := by
  intro p hp
  have hpos : 0 < dotVec y b - c := (Q.lt_iff_sub_pos c (dotVec y b)).mp hgap
  have hlb := marginal_lp_dual_lower_bound M b y c p hy_bound hy_cap hp
  refine ⟨hpos, hlb, ?_⟩
  intro heq
  have hz : marginalResidual M b p = 0 := by
    dsimp [marginalResidual]
    rw [heq]
    have hsub : vsub b b = vzero := by funext i; dsimp [vsub, vzero]; exact Q.sub_self _
    rw [hsub]
    exact (l1Norm_eq_zero_iff _).mpr rfl
  rw [hz] at hlb
  exact Q.not_lt_of_le hlb hpos

/-- 3-patch Specker marginal matrix: global bits `(x0, x1, x2) ∈ {0,1}^3` (index `4*x0 + 2*x1 + x2`)
mapped to anti-correlation pair indicators `x0 ⊕ x1`, `x1 ⊕ x2`, `x0 ⊕ x2`. -/
def speckerMarginalM : Mat 3 8
  | ⟨0, _⟩, j => if (j.val / 4) != ((j.val / 2) % 2) then 1 else 0
  | ⟨1, _⟩, j => if ((j.val / 2) % 2) != (j.val % 2) then 1 else 0
  | ⟨2, _⟩, j => if (j.val / 4) != (j.val % 2) then 1 else 0

/-- All 3 pairs `(x0, x1), (x1, x2), (x0, x2)` have uniform `(1/2, 1/2)` marginals and
anti-correlation `P(xi ≠ xj) = 1`, which agrees identically on every pairwise overlap. -/
def speckerMarginalB : QVec 3 := fun _ => 1

def speckerDualY : QVec 3 := fun _ => 1

theorem three_patch_pairwise_compatible_globally_obstructed :
    linfBound speckerDualY 1 ∧
    (∀ j : Fin 8, mulVec (transpose speckerMarginalM) speckerDualY j ≤ 2) ∧
    (2 : Q) < dotVec speckerDualY speckerMarginalB ∧
    (∀ p : QVec 8, IsProbabilityDist p →
      (1 : Q) ≤ marginalResidual speckerMarginalM speckerMarginalB p ∧
      mulVec speckerMarginalM p ≠ speckerMarginalB) := by
  have hyb : linfBound speckerDualY 1 := by
    change ∀ i : Fin 3, qabs (speckerDualY i) ≤ 1
    decide
  have hcap : ∀ j : Fin 8, mulVec (transpose speckerMarginalM) speckerDualY j ≤ 2 := by decide
  have hgap : (2 : Q) < dotVec speckerDualY speckerMarginalB := by decide
  refine ⟨hyb, hcap, hgap, ?_⟩
  intro p hp
  have hres := no_global_joint_state_of_dual_gap
    speckerMarginalM speckerMarginalB speckerDualY 2 hyb hcap hgap p hp
  have hval : dotVec speckerDualY speckerMarginalB - 2 = 1 := by decide
  rw [hval] at hres
  exact ⟨hres.2.1, hres.2.2⟩

/-! ### Section 4: Schur-Complement Kernel/Rank & Observable Descent `q = qBar ∘ π` (Feature F5b) -/

def piOf {p d : Nat} (P : Fin p → QVec d) (v : QVec d) : QVec p :=
  fun i => dotVec (P i) v

def piAug {p k d : Nat} (P : Fin p → QVec d) (T : Fin k → QVec d) (v : QVec d) :
    QVec p × QVec k :=
  (piOf P v, piOf T v)

def DescendsThrough {X R Y : Type} (π : X → R) (q : X → Y) : Prop :=
  ∃ qBar : R → Y, ∀ x : X, qBar (π x) = q x

def FiberConstant {X R Y : Type} (π : X → R) (q : X → Y) : Prop :=
  ∀ x y : X, π x = π y → q x = q y

theorem descendsThrough_implies_fiberConstant {X R Y : Type} (π : X → R) (q : X → Y)
    (h : DescendsThrough π q) : FiberConstant π q := by
  rcases h with ⟨qBar, hqBar⟩
  intro x y hxy
  rw [← hqBar x, ← hqBar y, hxy]

theorem descendsThrough_iff_fiberConstant {X R Y : Type} [Inhabited Y]
    (π : X → R) (q : X → Y) :
    DescendsThrough π q ↔ FiberConstant π q := by
  classical
  constructor
  · exact descendsThrough_implies_fiberConstant π q
  · intro hfc
    refine ⟨fun r => if h : ∃ x : X, π x = r then q (Classical.choose h) else default, ?_⟩
    intro x
    have hex : ∃ y : X, π y = π x := ⟨x, rfl⟩
    dsimp only
    rw [dif_pos hex]
    exact hfc (Classical.choose hex) x (Classical.choose_spec hex)

theorem descendsThrough_of_linComb {p d : Nat} (P : Fin p → QVec d) (α : QVec p) :
    DescendsThrough (piOf P) (fun v => dotVec (linComb P α) v) := by
  refine ⟨fun r => dotVec α r, ?_⟩
  intro v
  dsimp [piOf]
  rw [dotVec_linComb_left]
  rfl

/-- Main Bridge 1: a connected combination `linComb C β` descends through `piOf P`
if and only if `β ∈ ker(S)` (equivalently `linComb C β ∈ span(P)`). -/
theorem connected_obs_descends_iff_schur_kernel {p c d : Nat}
    (P : Fin p → QVec d) (C : Fin c → QVec d) (G_PP_plus : Mat p p)
    (h_normal : matMul (gramMat P P) (matMul G_PP_plus (gramMat P C)) = gramMat P C)
    (β : QVec c) :
    let S := schurComplement (gramMat C C) (gramMat C P) G_PP_plus (gramMat P C)
    (mulVec S β = vzero) ↔ DescendsThrough (piOf P) (fun v => dotVec (linComb C β) v) := by
  intro S
  have hker := schur_kernel_iff_comb_in_product_span P C G_PP_plus h_normal β
  dsimp only at hker
  constructor
  · intro hSβ
    rcases hker.mp hSβ with ⟨α, hα⟩
    rw [hα]
    exact descendsThrough_of_linComb P α
  · intro hdesc
    let X := matMul G_PP_plus (gramMat P C)
    let r : QVec d := linComb (residualVecs P C X) β
    have hS : S = gramMat (residualVecs P C X) (residualVecs P C X) :=
      schur_eq_residual_gram P C G_PP_plus h_normal
    have horth := residual_orthogonal_to_products P C X h_normal
    have hpi_r : piOf P r = piOf P vzero := by
      funext i
      dsimp [piOf, r]
      rw [dotVec_linComb_right]
      have hz : sumFin (fun k => β k * dotVec (P i) (residualVecs P C X k)) = 0 := by
        apply sumOver_eq_zero_of_all_zero
        intro k _
        rw [horth i k, Q.mul_zero]
      rw [hz, dotVec_vzero_right]
    have hfc := descendsThrough_implies_fiberConstant _ _ hdesc r vzero hpi_r
    rw [dotVec_vzero_right] at hfc
    have hRr_eq : dotVec (linComb C β) r = dotVec r r := by
      dsimp [r]
      have hperp : dotVec (linComb P (fun i => sumFin (fun k => X i k * β k))) r = 0 := by
        rw [dotVec_linComb_left]
        apply sumOver_eq_zero_of_all_zero
        intro i _
        have hPir : dotVec (P i) r = 0 := by
          have := congrFun hpi_r i
          dsimp [piOf] at this
          rwa [dotVec_vzero_right] at this
        rw [hPir, Q.mul_zero]
      have hR_comb : r = vsub (linComb C β) (linComb P (fun i => sumFin (fun k => X i k * β k))) := by
        funext a
        dsimp [r, residualVecs, linComb, vsub]
        calc sumFin (fun k => β k * (C k a - sumFin (fun i => X i k * P i a)))
          _ = sumFin (fun k => β k * C k a - β k * sumFin (fun i => X i k * P i a)) := by
              congr 1; funext k; exact Q.mul_sub _ _ _
          _ = sumFin (fun k => β k * C k a) -
              sumFin (fun k => β k * sumFin (fun i => X i k * P i a)) := sumFin_sub _ _
          _ = sumFin (fun k => β k * C k a) -
              sumFin (fun i => sumFin (fun k => X i k * β k) * P i a) := by
              congr 1
              calc sumFin (fun k => β k * sumFin (fun i => X i k * P i a))
                _ = sumFin (fun k => sumFin (fun i => β k * (X i k * P i a))) := by
                    congr 1; funext k; rw [← sumFin_const_mul]
                _ = sumFin (fun i => sumFin (fun k => β k * (X i k * P i a))) := sumFin_comm _
                _ = sumFin (fun i => sumFin (fun k => X i k * β k) * P i a) := by
                    congr 1; funext i; rw [← sumFin_mul_const]
                    congr 1; funext k; rat_ring
      calc dotVec (linComb C β) r
        _ = dotVec (linComb C β) r -
            dotVec (linComb P (fun i => sumFin (fun k => X i k * β k))) r := by
            rw [hperp, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
        _ = dotVec (vsub (linComb C β) (linComb P (fun i => sumFin (fun k => X i k * β k)))) r := by
            rw [dotVec_sub_left]
        _ = dotVec r r := by rw [← hR_comb]
    have hrr0 : dotVec r r = 0 := by rw [← hRr_eq]; exact hfc
    have hr0 : r = vzero := (dotVec_self_eq_zero_iff r).mp hrr0
    funext k
    rw [hS]
    dsimp [mulVec, gramMat, vzero]
    have hrow : sumFin (fun l => dotVec (residualVecs P C X k) (residualVecs P C X l) * β l) =
        dotVec (residualVecs P C X k) r := by
      dsimp [r]
      rw [dotVec_linComb_right]
      congr 1; funext l; exact Q.mul_comm _ _
    rw [hrow, hr0, dotVec_vzero_right]

private def basisVec {c : Nat} (k : Fin c) : QVec c :=
  fun i => if i = k then 1 else 0

private theorem linComb_basisVec {c d : Nat} (C : Fin c → QVec d) (k : Fin c) :
    linComb C (basisVec k) = C k := by
  funext a
  dsimp [linComb, basisVec]
  exact sumFin_id_left_sym (fun i => C i a) k

/-- Main Bridge 2: `S = 0` iff every connected observable `C k` descends through `piOf P`. -/
theorem schur_zero_iff_all_connected_descend {p c d : Nat}
    (P : Fin p → QVec d) (C : Fin c → QVec d) (G_PP_plus : Mat p p)
    (h_normal : matMul (gramMat P P) (matMul G_PP_plus (gramMat P C)) = gramMat P C) :
    let S := schurComplement (gramMat C C) (gramMat C P) G_PP_plus (gramMat P C)
    (S = zeroMat c c) ↔ (∀ k : Fin c, DescendsThrough (piOf P) (fun v => dotVec (C k) v)) := by
  intro S
  have hspan := schur_zero_iff_connected_in_product_span P C G_PP_plus h_normal
  dsimp only at hspan
  constructor
  · intro hS0 k
    rcases hspan.mp hS0 k with ⟨α, hα⟩
    rw [hα]
    exact descendsThrough_of_linComb P α
  · intro hall
    apply hspan.mpr
    intro k
    have hdesc_k : DescendsThrough (piOf P) (fun v => dotVec (linComb C (basisVec k)) v) := by
      rw [linComb_basisVec C k]
      exact hall k
    have hker_k : mulVec S (basisVec k) = vzero :=
      (connected_obs_descends_iff_schur_kernel P C G_PP_plus h_normal (basisVec k)).mpr hdesc_k
    exact (schur_kernel_iff_comb_in_product_span P C G_PP_plus h_normal (basisVec k)).mp hker_k
      |> fun ⟨α, hα⟩ => ⟨α, by rwa [linComb_basisVec] at hα⟩

/-- Active descent blocker: whenever `S β ≠ 0`, the residual `r` witnesses a collision in
`piOf P` separating `linComb C β` with strictly positive response `0 < dotVec (linComb C β) r`. -/
theorem schur_nonzero_yields_descent_blocker {p c d : Nat}
    (P : Fin p → QVec d) (C : Fin c → QVec d) (G_PP_plus : Mat p p)
    (h_normal : matMul (gramMat P P) (matMul G_PP_plus (gramMat P C)) = gramMat P C)
    (β : QVec c)
    (h_nz : mulVec (schurComplement (gramMat C C) (gramMat C P) G_PP_plus (gramMat P C)) β ≠ vzero) :
    let X := matMul G_PP_plus (gramMat P C)
    let r := linComb (residualVecs P C X) β
    piOf P r = piOf P vzero ∧
    0 < dotVec (linComb C β) r ∧
    ¬ DescendsThrough (piOf P) (fun v => dotVec (linComb C β) v) := by
  intro X r
  let S := schurComplement (gramMat C C) (gramMat C P) G_PP_plus (gramMat P C)
  have horth := residual_orthogonal_to_products P C X h_normal
  have hpi_r : piOf P r = piOf P vzero := by
    funext i
    dsimp [piOf, r]
    rw [dotVec_linComb_right]
    have hz : sumFin (fun k => β k * dotVec (P i) (residualVecs P C X k)) = 0 := by
      apply sumOver_eq_zero_of_all_zero
      intro k _
      rw [horth i k, Q.mul_zero]
    rw [hz, dotVec_vzero_right]
  have hr_ne : r ≠ vzero := by
    intro hr0
    apply h_nz
    funext k
    have hS : S = gramMat (residualVecs P C X) (residualVecs P C X) :=
      schur_eq_residual_gram P C G_PP_plus h_normal
    change mulVec S β k = vzero k
    rw [hS]
    dsimp [mulVec, gramMat, vzero]
    have hrow : sumFin (fun l => dotVec (residualVecs P C X k) (residualVecs P C X l) * β l) =
        dotVec (residualVecs P C X k) r := by
      dsimp [r]
      rw [dotVec_linComb_right]
      congr 1; funext l; exact Q.mul_comm _ _
    rw [hrow, hr0, dotVec_vzero_right]
  have hperp : dotVec (linComb P (fun i => sumFin (fun k => X i k * β k))) r = 0 := by
    rw [dotVec_linComb_left]
    apply sumOver_eq_zero_of_all_zero
    intro i _
    have hPir : dotVec (P i) r = 0 := by
      have := congrFun hpi_r i
      dsimp [piOf] at this
      rwa [dotVec_vzero_right] at this
    rw [hPir, Q.mul_zero]
  have hR_comb : r = vsub (linComb C β) (linComb P (fun i => sumFin (fun k => X i k * β k))) := by
    funext a
    dsimp [r, residualVecs, linComb, vsub]
    calc sumFin (fun k => β k * (C k a - sumFin (fun i => X i k * P i a)))
      _ = sumFin (fun k => β k * C k a - β k * sumFin (fun i => X i k * P i a)) := by
          congr 1; funext k; exact Q.mul_sub _ _ _
      _ = sumFin (fun k => β k * C k a) -
          sumFin (fun k => β k * sumFin (fun i => X i k * P i a)) := sumFin_sub _ _
      _ = sumFin (fun k => β k * C k a) -
          sumFin (fun i => sumFin (fun k => X i k * β k) * P i a) := by
          congr 1
          calc sumFin (fun k => β k * sumFin (fun i => X i k * P i a))
            _ = sumFin (fun k => sumFin (fun i => β k * (X i k * P i a))) := by
                congr 1; funext k; rw [← sumFin_const_mul]
            _ = sumFin (fun i => sumFin (fun k => β k * (X i k * P i a))) := sumFin_comm _
            _ = sumFin (fun i => sumFin (fun k => X i k * β k) * P i a) := by
                congr 1; funext i; rw [← sumFin_mul_const]
                congr 1; funext k; rat_ring
  have hRr_eq : dotVec (linComb C β) r = dotVec r r := by
    calc dotVec (linComb C β) r
      _ = dotVec (linComb C β) r -
          dotVec (linComb P (fun i => sumFin (fun k => X i k * β k))) r := by
          rw [hperp, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
      _ = dotVec (vsub (linComb C β) (linComb P (fun i => sumFin (fun k => X i k * β k)))) r := by
          rw [dotVec_sub_left]
      _ = dotVec r r := by rw [← hR_comb]
  have hpos : 0 < dotVec (linComb C β) r := by
    rw [hRr_eq]
    have hnn := dotVec_self_nonneg r
    have hne : dotVec r r ≠ 0 := fun h0 => hr_ne ((dotVec_self_eq_zero_iff r).mp h0)
    exact Q.pos_of_nonneg_of_ne_zero hnn hne
  have hnot : ¬ DescendsThrough (piOf P) (fun v => dotVec (linComb C β) v) := by
    intro hdesc
    exact h_nz ((connected_obs_descends_iff_schur_kernel P C G_PP_plus h_normal β).mpr hdesc)
  exact ⟨hpi_r, hpos, hnot⟩

/-! ### Section 5: `supplies_terms` Channel & Rank Capacity Lower Bounds (Feature F5c) -/

/-- Constructive Gaussian elimination over `Q`: any underdetermined `k × r` system (`k < r`)
admits a nontrivial kernel vector `c ≠ vzero`. -/
theorem exists_nontrivial_kernel_of_lt :
    ∀ {k r : Nat} (A : Mat k r), k < r → ∃ c : QVec r, c ≠ vzero ∧ mulVec A c = vzero
  | 0, r, A, hr => by
    cases r with
    | zero => omega
    | succ r' =>
      refine ⟨fun j => if j = 0 then 1 else 0, ?_, ?_⟩
      · intro h0
        have h := congrFun h0 0
        dsimp [vzero] at h
        exact (by decide : (1 : Q) ≠ 0) h
      · funext i
        exact Fin.elim0 i
  | k' + 1, r, A, hkr => by
    cases r with
    | zero => omega
    | succ r' =>
      by_cases hex : ∃ j0 : Fin (r' + 1), A 0 j0 ≠ 0
      · rcases hex with ⟨j0, hj0⟩
        let A' : Mat k' r' := fun i t =>
          A i.succ (skipFin j0 t) - (A i.succ j0 / A 0 j0) * A 0 (skipFin j0 t)
        have hklt : k' < r' := by omega
        rcases exists_nontrivial_kernel_of_lt A' hklt with ⟨c', hc'_ne, hc'_ker⟩
        let c : QVec (r' + 1) := fun j =>
          if h : ∃ t : Fin r', skipFin j0 t = j then c' (Classical.choose h)
          else -sumFin (fun t : Fin r' => (A 0 (skipFin j0 t) / A 0 j0) * c' t)
        have hc_skip : ∀ t : Fin r', c (skipFin j0 t) = c' t := by
          intro t
          have hhex : ∃ s : Fin r', skipFin j0 s = skipFin j0 t := ⟨t, rfl⟩
          dsimp [c]
          rw [dif_pos hhex]
          exact congrArg c' (skipFin_inj j0 (Classical.choose_spec hhex))
        have hc_j0 : c j0 = -sumFin (fun t : Fin r' => (A 0 (skipFin j0 t) / A 0 j0) * c' t) := by
          have hnot : ¬ (∃ s : Fin r', skipFin j0 s = j0) := by
            rintro ⟨s, hs⟩
            exact skipFin_ne j0 s hs
          dsimp [c]
          rw [dif_neg hnot]
        have hc_ne : c ≠ vzero := by
          intro hcz
          apply hc'_ne
          funext t
          have ht := congrFun hcz (skipFin j0 t)
          rwa [hc_skip t] at ht
        have hc_ker : mulVec A c = vzero := by
          funext i
          refine Fin.cases ?_ ?_ i
          · dsimp [mulVec, vzero]
            rw [sumFin_skipFin j0 (fun j => A 0 j * c j), hc_j0]
            have hterm : sumFin (fun t : Fin r' => A 0 (skipFin j0 t) * c (skipFin j0 t)) =
                A 0 j0 * sumFin (fun t : Fin r' => (A 0 (skipFin j0 t) / A 0 j0) * c' t) := by
              rw [← sumFin_const_mul]
              congr 1; funext t
              rw [hc_skip t]
              have hdiv : A 0 j0 * (A 0 (skipFin j0 t) / A 0 j0) = A 0 (skipFin j0 t) := by
                rw [Q.mul_comm, Q.div_mul_cancel hj0]
              calc A 0 (skipFin j0 t) * c' t
                _ = (A 0 j0 * (A 0 (skipFin j0 t) / A 0 j0)) * c' t := by rw [hdiv]
                _ = A 0 j0 * ((A 0 (skipFin j0 t) / A 0 j0) * c' t) := by rat_ring
            rw [hterm]
            rat_ring
          · intro i'
            dsimp [mulVec, vzero]
            rw [sumFin_skipFin j0 (fun j => A i'.succ j * c j), hc_j0]
            have hi' := congrFun hc'_ker i'
            dsimp [mulVec, vzero, A'] at hi'
            have h0 : sumFin (fun t : Fin r' => A i'.succ (skipFin j0 t) * c (skipFin j0 t)) +
                A i'.succ j0 * (-sumFin (fun t : Fin r' => (A 0 (skipFin j0 t) / A 0 j0) * c' t)) =
                sumFin (fun t : Fin r' => A' i' t * c' t) := by
              have hs1 : sumFin (fun t : Fin r' => A i'.succ (skipFin j0 t) * c (skipFin j0 t)) =
                  sumFin (fun t : Fin r' => A i'.succ (skipFin j0 t) * c' t) := by
                congr 1; funext t; rw [hc_skip t]
              have hs2 : A i'.succ j0 * (-sumFin (fun t : Fin r' => (A 0 (skipFin j0 t) / A 0 j0) * c' t)) =
                  -sumFin (fun t : Fin r' => (A i'.succ j0 * (A 0 (skipFin j0 t) / A 0 j0)) * c' t) := by
                rw [Q.mul_neg, ← sumFin_const_mul]
                congr 1; congr 1; funext t; rat_ring
              rw [hs1, hs2, ← Q.sub_eq_add_neg, ← sumFin_sub]
              congr 1; funext t
              dsimp [A']
              have hdiv : (A i'.succ j0 / A 0 j0) * A 0 (skipFin j0 t) =
                  A i'.succ j0 * (A 0 (skipFin j0 t) / A 0 j0) := by
                have h1 : (A 0 (skipFin j0 t) / A 0 j0) * A 0 j0 = A 0 (skipFin j0 t) :=
                  Q.div_mul_cancel hj0
                have h2 : (A i'.succ j0 / A 0 j0) * A 0 j0 = A i'.succ j0 :=
                  Q.div_mul_cancel hj0
                have hEq : (A i'.succ j0 / A 0 j0) * A 0 (skipFin j0 t) * A 0 j0 =
                    A i'.succ j0 * (A 0 (skipFin j0 t) / A 0 j0) * A 0 j0 := by
                  calc (A i'.succ j0 / A 0 j0) * A 0 (skipFin j0 t) * A 0 j0
                    _ = ((A i'.succ j0 / A 0 j0) * A 0 j0) * A 0 (skipFin j0 t) := by rat_ring
                    _ = A i'.succ j0 * A 0 (skipFin j0 t) := by rw [h2]
                    _ = A i'.succ j0 * ((A 0 (skipFin j0 t) / A 0 j0) * A 0 j0) := by rw [h1]
                    _ = A i'.succ j0 * (A 0 (skipFin j0 t) / A 0 j0) * A 0 j0 := by rat_ring
                have hsub0 : ((A i'.succ j0 / A 0 j0) * A 0 (skipFin j0 t) -
                    A i'.succ j0 * (A 0 (skipFin j0 t) / A 0 j0)) * A 0 j0 = 0 := by
                  rw [Q.sub_mul, hEq, Q.sub_self]
                rcases Q.mul_eq_zero.mp hsub0 with hdiff | hz
                · exact Q.eq_of_sub_eq_zero hdiff
                · exact absurd hz hj0
              rw [hdiv]
              rat_ring
            rw [Q.add_comm, h0, hi']
        exact ⟨c, hc_ne, hc_ker⟩
      · have hrow0 : ∀ j : Fin (r' + 1), A 0 j = 0 := by
          intro j
          by_cases hj : A 0 j = 0
          · exact hj
          · exact absurd ⟨j, hj⟩ hex
        let A' : Mat k' (r' + 1) := fun i j => A i.succ j
        have hklt : k' < r' + 1 := by omega
        rcases exists_nontrivial_kernel_of_lt A' hklt with ⟨c, hc_ne, hc_ker⟩
        refine ⟨c, hc_ne, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · dsimp [mulVec, vzero]
          apply sumOver_eq_zero_of_all_zero
          intro j _
          rw [hrow0 j, Q.zero_mul]
        · intro i'
          exact congrFun hc_ker i'

def SchurOrthogonalDirections {c : Nat} (S : Mat c c) {r : Nat} (U : Fin r → QVec c) : Prop :=
  (∀ a : Fin r, 0 < dotVec (U a) (mulVec S (U a))) ∧
  (∀ a b : Fin r, a ≠ b → dotVec (U a) (mulVec S (U b)) = 0)

/-- Algebraic Rank Capacity Lower Bound: `r` Schur-orthogonal residual directions require
at least `r ≤ k` additional boundary `Terms` `T : Fin k → QVec d` for all `r` connected
observables `dotVec (linComb C (U a))` to descend through `piAug P T` (even nonlinearly). -/
theorem supplies_terms_rank_capacity_bound {p c d r k : Nat}
    (P : Fin p → QVec d) (C : Fin c → QVec d) (G_PP_plus : Mat p p)
    (h_normal : matMul (gramMat P P) (matMul G_PP_plus (gramMat P C)) = gramMat P C)
    (U : Fin r → QVec c)
    (hU : SchurOrthogonalDirections
      (schurComplement (gramMat C C) (gramMat C P) G_PP_plus (gramMat P C)) U)
    (T : Fin k → QVec d)
    (hdesc : ∀ a : Fin r, DescendsThrough (piAug P T) (fun v => dotVec (linComb C (U a)) v)) :
    r ≤ k := by
  by_cases hle : r ≤ k
  · exact hle
  · exfalso
    have hkr : k < r := by omega
    let X := matMul G_PP_plus (gramMat P C)
    let R := residualVecs P C X
    let S := schurComplement (gramMat C C) (gramMat C P) G_PP_plus (gramMat P C)
    have hS : S = gramMat R R := schur_eq_residual_gram P C G_PP_plus h_normal
    have horth := residual_orthogonal_to_products P C X h_normal
    let W : Fin r → QVec d := fun a => linComb R (U a)
    let A : Mat k r := fun j a => dotVec (T j) (W a)
    rcases exists_nontrivial_kernel_of_lt A hkr with ⟨coef, hcoef_ne, hcoef_ker⟩
    have ha0 : ∃ a0 : Fin r, coef a0 ≠ 0 := by
      by_cases hex : ∃ a0 : Fin r, coef a0 ≠ 0
      · exact hex
      · exfalso
        apply hcoef_ne
        funext a
        by_cases ha : coef a = 0
        · exact ha
        · exact absurd ⟨a, ha⟩ hex
    rcases ha0 with ⟨a0, ha0_ne⟩
    let v : QVec d := linComb W coef
    have hP_v : piOf P v = piOf P vzero := by
      funext i
      dsimp [piOf, v]
      rw [dotVec_linComb_right]
      have hz : sumFin (fun a => coef a * dotVec (P i) (W a)) = 0 := by
        apply sumOver_eq_zero_of_all_zero
        intro a _
        have hPiW : dotVec (P i) (W a) = 0 := by
          dsimp [W]
          rw [dotVec_linComb_right]
          apply sumOver_eq_zero_of_all_zero
          intro l _
          rw [horth i l, Q.mul_zero]
        rw [hPiW, Q.mul_zero]
      rw [hz, dotVec_vzero_right]
    have hT_v : piOf T v = piOf T vzero := by
      funext j
      dsimp [piOf, v]
      rw [dotVec_linComb_right]
      have hj := congrFun hcoef_ker j
      dsimp [mulVec, A, vzero] at hj
      have heq : sumFin (fun a => coef a * dotVec (T j) (W a)) =
          sumFin (fun a => dotVec (T j) (W a) * coef a) := by
        congr 1; funext a; exact Q.mul_comm _ _
      rw [heq, hj, dotVec_vzero_right]
    have hAug_v : piAug P T v = piAug P T vzero := by
      dsimp [piAug]
      rw [hP_v, hT_v]
    have hfc := descendsThrough_implies_fiberConstant _ _ (hdesc a0) v vzero hAug_v
    rw [dotVec_vzero_right] at hfc
    have hW_bilin : ∀ a b : Fin r, dotVec (W a) (W b) = dotVec (U a) (mulVec S (U b)) := by
      intro a b
      dsimp [W]
      rw [dotVec_linComb_left, hS]
      dsimp [dotVec, mulVec, gramMat]
      congr 1; funext l
      congr 1
      change dotVec (R l) (linComb R (U b)) =
        sumFin (fun j => dotVec (R l) (R j) * U b j)
      rw [dotVec_linComb_right]
      congr 1; funext m; exact Q.mul_comm _ _
    have h_C_W : ∀ a b : Fin r, dotVec (linComb C (U a)) (W b) = dotVec (W a) (W b) := by
      intro a b
      have hR_comb : W a = vsub (linComb C (U a))
          (linComb P (fun i => sumFin (fun l => X i l * U a l))) := by
        funext x
        dsimp [W, R, residualVecs, linComb, vsub]
        calc sumFin (fun l => U a l * (C l x - sumFin (fun i => X i l * P i x)))
          _ = sumFin (fun l => U a l * C l x - U a l * sumFin (fun i => X i l * P i x)) := by
              congr 1; funext l; exact Q.mul_sub _ _ _
          _ = sumFin (fun l => U a l * C l x) -
              sumFin (fun l => U a l * sumFin (fun i => X i l * P i x)) := sumFin_sub _ _
          _ = sumFin (fun l => U a l * C l x) -
              sumFin (fun i => sumFin (fun l => X i l * U a l) * P i x) := by
              congr 1
              calc sumFin (fun l => U a l * sumFin (fun i => X i l * P i x))
                _ = sumFin (fun l => sumFin (fun i => U a l * (X i l * P i x))) := by
                    congr 1; funext l; rw [← sumFin_const_mul]
                _ = sumFin (fun i => sumFin (fun l => U a l * (X i l * P i x))) := sumFin_comm _
                _ = sumFin (fun i => sumFin (fun l => X i l * U a l) * P i x) := by
                    congr 1; funext i; rw [← sumFin_mul_const]
                    congr 1; funext l; rat_ring
      have hperp : dotVec (linComb P (fun i => sumFin (fun l => X i l * U a l))) (W b) = 0 := by
        rw [dotVec_linComb_left]
        apply sumOver_eq_zero_of_all_zero
        intro i _
        dsimp [W]
        rw [dotVec_linComb_right]
        have hz : sumFin (fun l => U b l * dotVec (P i) (R l)) = 0 := by
          apply sumOver_eq_zero_of_all_zero
          intro l _
          rw [horth i l, Q.mul_zero]
        rw [hz, Q.mul_zero]
      rw [hR_comb, dotVec_sub_left, hperp, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
    have hval : dotVec (linComb C (U a0)) v =
        coef a0 * dotVec (U a0) (mulVec S (U a0)) := by
      dsimp [v]
      rw [dotVec_linComb_right]
      have hsplit : (fun b : Fin r => coef b * dotVec (linComb C (U a0)) (W b)) =
          (fun b : Fin r => (if b = a0 then (1 : Q) else 0) *
            (coef a0 * dotVec (U a0) (mulVec S (U a0)))) := by
        funext b
        rw [h_C_W a0 b, hW_bilin a0 b]
        by_cases hba : b = a0
        · subst hba; simp [Q.one_mul]
        · have hab : a0 ≠ b := fun h => hba h.symm
          rw [if_neg hba, hU.2 a0 b hab, Q.mul_zero, Q.zero_mul]
      rw [hsplit]
      exact sumFin_id_left_sym (fun _ => coef a0 * dotVec (U a0) (mulVec S (U a0))) a0
    rw [hval] at hfc
    rcases Q.mul_eq_zero.mp hfc with hcz | hposz
    · exact ha0_ne hcz
    · have hS_pos : 0 < dotVec (U a0) (mulVec S (U a0)) := hU.1 a0
      rw [hposz] at hS_pos
      exact Q.lt_irrefl 0 hS_pos

/-- Sufficiency converse: if additional boundary `Terms` `T : Fin k → QVec d` span the
Schur residuals `residualVecs P C X`, every `C j` lies in `span(appendFamily P T)`,
all `C j` descend through `piAug P T`, and the augmented Schur complement vanishes. -/
theorem supplies_terms_restores_descent {p k c d : Nat}
    (P : Fin p → QVec d) (C : Fin c → QVec d) (G_PP_plus : Mat p p)
    (_h_normal : matMul (gramMat P P) (matMul G_PP_plus (gramMat P C)) = gramMat P C)
    (T : Fin k → QVec d)
    (h_span_res : ∀ j : Fin c, ∃ γ : QVec k,
      residualVecs P C (matMul G_PP_plus (gramMat P C)) j = linComb T γ) :
    (∀ j : Fin c, ∃ α : QVec (p + k), C j = linComb (appendFamily P T) α) ∧
    (∀ j : Fin c, DescendsThrough (piAug P T) (fun v => dotVec (C j) v)) ∧
    (∀ G_aug_plus : Mat (p + k) (p + k),
      matMul (gramMat (appendFamily P T) (appendFamily P T))
        (matMul G_aug_plus (gramMat (appendFamily P T) C)) = gramMat (appendFamily P T) C →
      schurComplement (gramMat C C) (gramMat C (appendFamily P T))
        G_aug_plus (gramMat (appendFamily P T) C) = zeroMat c c) := by
  let X := matMul G_PP_plus (gramMat P C)
  have hspan_aug : ∀ j : Fin c, ∃ α : QVec (p + k), C j = linComb (appendFamily P T) α := by
    intro j
    rcases h_span_res j with ⟨γ, hγ⟩
    let αP : QVec p := fun i => X i j
    let α : QVec (p + k) := fun t =>
      if h : t.val < p then αP ⟨t.val, h⟩ else γ ⟨t.val - p, by omega⟩
    refine ⟨α, ?_⟩
    have hC : C j = vadd (linComb P αP) (linComb T γ) := by
      funext a
      have hres := congrFun hγ a
      dsimp [residualVecs, vsub] at hres
      have hadd := Q.eq_of_sub_eq_zero (by
        have heq : C j a - (linComb P αP a + linComb T γ a) =
            (C j a - linComb P αP a) - linComb T γ a := by rat_ring
        rw [heq, hres, Q.sub_self])
      exact hadd
    rw [hC]
    exact (linComb_append P T αP γ).symm
  have hdesc_aug : ∀ j : Fin c, DescendsThrough (piAug P T) (fun v => dotVec (C j) v) := by
    intro j
    rcases h_span_res j with ⟨γ, hγ⟩
    let αP : QVec p := fun i => X i j
    refine ⟨fun rk => dotVec αP rk.1 + dotVec γ rk.2, ?_⟩
    intro v
    dsimp [piAug, piOf]
    have hC : C j = vadd (linComb P αP) (linComb T γ) := by
      funext a
      have hres := congrFun hγ a
      dsimp [residualVecs, vsub] at hres
      exact Q.eq_of_sub_eq_zero (by
        dsimp [vadd]
        have heq : C j a - (linComb P αP a + linComb T γ a) =
            (C j a - linComb P αP a) - linComb T γ a := by rat_ring
        rw [heq, hres, Q.sub_self])
    calc dotVec αP (fun i => dotVec (P i) v) + dotVec γ (fun l => dotVec (T l) v)
      _ = dotVec (linComb P αP) v + dotVec (linComb T γ) v := by
          rw [dotVec_linComb_left, dotVec_linComb_left]; rfl
      _ = dotVec (vadd (linComb P αP) (linComb T γ)) v := by rw [← dotVec_add_left]
      _ = dotVec (C j) v := by rw [← hC]
  refine ⟨hspan_aug, hdesc_aug, ?_⟩
  intro G_aug_plus h_norm_aug
  exact (schur_zero_iff_connected_in_product_span (appendFamily P T) C G_aug_plus h_norm_aug).mpr
    hspan_aug

/-- Core Lean 4 pigeonhole lemma from `BlackHoles/FibreSizeInvariance.lean`. -/
theorem nodup_sub_length_le {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have hnd_tail : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_notin : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hx_mem : x ∈ ys := hsub x List.mem_cons_self
    have htail_sub : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hzx : z ≠ x := fun heq => hx_notin (heq ▸ hz)
      exact (List.mem_erase_of_ne hzx).mpr (hsub z (List.mem_cons_of_mem _ hz))
    have ih := nodup_sub_length_le hnd_tail htail_sub
    have hpos : 0 < ys.length := List.length_pos_of_mem hx_mem
    have ih' : xs.length ≤ ys.length - 1 := by
      simpa [List.length_erase_of_mem hx_mem] using ih
    exact Nat.add_le_of_le_sub hpos ih'

/-- Finite-alphabet channel capacity lower bound: if `ys` distinct `q`-values occur on a
single `π`-fibre `r0`, any channel `τ : X → C` whose codomain lies in `cs` that restores
`DescendsThrough (fun x => (π x, τ x)) q` must satisfy `ys.length ≤ cs.length`. -/
theorem finite_channel_capacity_lower_bound {X R Y C : Type}
    [DecidableEq Y] [DecidableEq C]
    (π : X → R) (q : X → Y) (τ : X → C)
    (r0 : R) (ys : List Y) (cs : List C)
    (hys_nd : ys.Nodup)
    (hys_fibre : ∀ y ∈ ys, ∃ x : X, π x = r0 ∧ q x = y)
    (hτ_range : ∀ x : X, τ x ∈ cs)
    (hdesc : DescendsThrough (fun x => (π x, τ x)) q) :
    ys.length ≤ cs.length := by
  classical
  cases ys with
  | nil => exact Nat.zero_le _
  | cons y0 yrest =>
    rcases hys_fibre y0 List.mem_cons_self with ⟨x0, _, _⟩
    let c0 : C := τ x0
    let ys' : List Y := y0 :: yrest
    let f : Y → C := fun y =>
      if h : ∃ x : X, π x = r0 ∧ q x = y then τ (Classical.choose h) else c0
    have hf_inj : ∀ y1 ∈ ys', ∀ y2 ∈ ys', f y1 = f y2 → y1 = y2 := by
      intro y1 hy1 y2 hy2 hfeq
      rcases hys_fibre y1 hy1 with ⟨x1, _, _⟩
      rcases hys_fibre y2 hy2 with ⟨x2, _, _⟩
      have hex1 : ∃ x : X, π x = r0 ∧ q x = y1 := ⟨x1, by assumption, by assumption⟩
      have hex2 : ∃ x : X, π x = r0 ∧ q x = y2 := ⟨x2, by assumption, by assumption⟩
      dsimp [f] at hfeq
      rw [dif_pos hex1, dif_pos hex2] at hfeq
      let z1 := Classical.choose hex1
      let z2 := Classical.choose hex2
      have hz1 := Classical.choose_spec hex1
      have hz2 := Classical.choose_spec hex2
      have hpair : (π z1, τ z1) = (π z2, τ z2) := by
        ext
        · rw [hz1.1, hz2.1]
        · exact hfeq
      have hqeq := descendsThrough_implies_fiberConstant _ _ hdesc z1 z2 hpair
      rw [← hz1.2, ← hz2.2, hqeq]
    have map_nodup : ∀ (l : List Y), l.Nodup →
        (∀ y1 ∈ l, ∀ y2 ∈ l, f y1 = f y2 → y1 = y2) → (l.map f).Nodup := by
      intro l hnd hinj
      induction l with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha_notin, has_nd⟩
        rw [List.map_cons, List.nodup_cons]
        constructor
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
          have hab := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb
          subst hab
          exact ha_notin hb
        · exact ih has_nd (fun u hu v hv =>
            hinj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
    have hsub : ∀ c ∈ ys'.map f, c ∈ cs := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨y, hy, rfl⟩
      rcases hys_fibre y hy with ⟨x, _, _⟩
      have hex : ∃ z : X, π z = r0 ∧ q z = y := ⟨x, by assumption, by assumption⟩
      dsimp [f]
      rw [dif_pos hex]
      exact hτ_range (Classical.choose hex)
    have hle := nodup_sub_length_le (map_nodup ys' hys_nd hf_inj) hsub
    rwa [List.length_map] at hle

/-- If `S β ≠ 0`, then inside `ker(piOf P)` there exist arbitrarily many (`m`) distinct
`q`-values `k • r`, refuting any finite channel with fewer than `m` symbols. -/
theorem schur_nonzero_refutes_finite_channel {p c d : Nat}
    (P : Fin p → QVec d) (C : Fin c → QVec d) (G_PP_plus : Mat p p)
    (h_normal : matMul (gramMat P P) (matMul G_PP_plus (gramMat P C)) = gramMat P C)
    (β : QVec c)
    (h_nz : mulVec (schurComplement (gramMat C C) (gramMat C P) G_PP_plus (gramMat P C)) β ≠ vzero)
    {Chan : Type} [DecidableEq Chan] (τ : QVec d → Chan) (cs : List Chan)
    (hτ_range : ∀ v, τ v ∈ cs) (m : Nat)
    (hdesc : DescendsThrough (fun v => (piOf P v, τ v)) (fun v => dotVec (linComb C β) v)) :
    m ≤ cs.length := by
  have hblock := schur_nonzero_yields_descent_blocker P C G_PP_plus h_normal β h_nz
  let r := linComb (residualVecs P C (matMul G_PP_plus (gramMat P C))) β
  let q0 := dotVec (linComb C β) r
  have hq0_pos : 0 < q0 := hblock.2.1
  have hpi_r : piOf P r = vzero := by
    have h0 := hblock.1
    have hp0 : piOf P (vzero : QVec d) = vzero := by
      funext i; dsimp [piOf, vzero]; exact dotVec_vzero_right _
    rwa [hp0] at h0
  let ys : List Q := (List.range m).map (fun k : Nat => (k : Int) * q0)
  have hys_len : ys.length = m := by simp [ys]
  have hys_nd : ys.Nodup := by
    have hrange_nd : (List.range m).Nodup := List.nodup_range
    have hnat_inj : ∀ k1 k2 : Nat, ((k1 : Int) : Q) * q0 = ((k2 : Int) : Q) * q0 → k1 = k2 := by
      intro k1 k2 heq
      have hsub : (((k1 : Int) : Q) - ((k2 : Int) : Q)) * q0 = 0 := by
        calc (((k1 : Int) : Q) - ((k2 : Int) : Q)) * q0
          _ = ((k1 : Int) : Q) * q0 - ((k2 : Int) : Q) * q0 := Q.sub_mul _ _ _
          _ = 0 := by rw [heq, Q.sub_self]
      rcases Q.mul_eq_zero.mp hsub with hk | hqz
      · have hqeq : ((k1 : Int) : Q) = ((k2 : Int) : Q) := Q.eq_of_sub_eq_zero hk
        have hieq : (k1 : Int) = (k2 : Int) := by
          have : Quotient.mk RawRat.setoid (RawRat.ofInt k1) =
              Quotient.mk RawRat.setoid (RawRat.ofInt k2) := hqeq
          have hrel := Quotient.exact this
          change (k1 : Int) * ((1 : Nat) : Int) = (k2 : Int) * ((1 : Nat) : Int) at hrel
          omega
        exact Int.ofNat.inj hieq
      · exact absurd hqz (fun h => Q.lt_irrefl 0 (h ▸ hq0_pos))
    have aux : ∀ (l : List Nat), l.Nodup → (l.map (fun k : Nat => ((k : Int) : Q) * q0)).Nodup := by
      intro l hnd
      induction l with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
        rw [List.map_cons, List.nodup_cons]
        constructor
        · intro hm
          rcases List.mem_map.mp hm with ⟨b, hb, hbeq⟩
          have hab := hnat_inj b a hbeq
          subst hab
          exact ha hb
        · exact ih has
    exact aux (List.range m) hrange_nd
  have hys_fibre : ∀ y ∈ ys, ∃ v : QVec d, piOf P v = vzero ∧ dotVec (linComb C β) v = y := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
    refine ⟨vsmul ((k : Int) : Q) r, ?_, ?_⟩
    · funext i
      dsimp [piOf]
      rw [dotVec_smul_right]
      have hi := congrFun hpi_r i
      dsimp [piOf, vzero] at hi
      rw [hi, Q.mul_zero]
      rfl
    · rw [dotVec_smul_right]
  have hle := finite_channel_capacity_lower_bound
    (piOf P) (fun v => dotVec (linComb C β) v) τ vzero ys cs hys_nd hys_fibre hτ_range hdesc
  rwa [hys_len] at hle

/-! ### Section 6: Null-Cone `C12` & `C12b` Descent-Deficit Witnesses (Feature F6) -/

def P_c12b : Fin 1 → QVec 4
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

def C_c12b : Fin 1 → QVec 4
  | ⟨0, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

def T_c12b : Fin 3 → QVec 4
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

def G_c12b_plus : Mat 1 1 := fun _ _ => 1

def G_c12b_aug_plus : Mat 4 4 := idMat 4

/-- `C12b` scope witness on `C^2 ⊗ C^2`: incomplete product sample `P = {|00⟩}` leaves
`S = [[1]] ≠ 0` and blocks `|11⟩` descent; augmenting with the remaining 3 product basis
vectors (`T_c12b`) zeroes `S_aug` and restores descent. -/
theorem c12b_incomplete_vs_complete_witness :
    matMul (gramMat P_c12b P_c12b) (matMul G_c12b_plus (gramMat P_c12b C_c12b)) =
      gramMat P_c12b C_c12b ∧
    schurComplement (gramMat C_c12b C_c12b) (gramMat C_c12b P_c12b)
      G_c12b_plus (gramMat P_c12b C_c12b) = (fun _ _ => (1 : Q)) ∧
    ¬ DescendsThrough (piOf P_c12b) (fun v => dotVec (C_c12b 0) v) ∧
    (∀ {k : Nat} (T : Fin k → QVec 4),
      DescendsThrough (piAug P_c12b T) (fun v => dotVec (C_c12b 0) v) → 1 ≤ k) ∧
    matMul (gramMat (appendFamily P_c12b T_c12b) (appendFamily P_c12b T_c12b))
      (matMul G_c12b_aug_plus (gramMat (appendFamily P_c12b T_c12b) C_c12b)) =
      gramMat (appendFamily P_c12b T_c12b) C_c12b ∧
    schurComplement (gramMat C_c12b C_c12b) (gramMat C_c12b (appendFamily P_c12b T_c12b))
      G_c12b_aug_plus (gramMat (appendFamily P_c12b T_c12b) C_c12b) = zeroMat 1 1 ∧
    DescendsThrough (piAug P_c12b T_c12b) (fun v => dotVec (C_c12b 0) v) := by
  have hnorm : matMul (gramMat P_c12b P_c12b) (matMul G_c12b_plus (gramMat P_c12b C_c12b)) =
      gramMat P_c12b C_c12b := by decide
  have hschur : schurComplement (gramMat C_c12b C_c12b) (gramMat C_c12b P_c12b)
      G_c12b_plus (gramMat P_c12b C_c12b) = (fun _ _ => (1 : Q)) := by decide
  let U : Fin 1 → QVec 1 := fun _ _ => 1
  have hS_nz : mulVec (schurComplement (gramMat C_c12b C_c12b) (gramMat C_c12b P_c12b)
      G_c12b_plus (gramMat P_c12b C_c12b)) (U 0) ≠ vzero := by
    rw [hschur]
    intro h0
    have hz := congrFun h0 0
    exact (by decide : ((1 : Q) * 1 + 0) ≠ 0) hz
  have hnot : ¬ DescendsThrough (piOf P_c12b) (fun v => dotVec (C_c12b 0) v) := by
    have hlin : linComb C_c12b (U 0) = C_c12b 0 := by
      funext a; dsimp [linComb, U]; exact sumFin_id_left_sym (fun i => C_c12b i a) 0
    rw [← hlin]
    intro hdesc
    exact hS_nz ((connected_obs_descends_iff_schur_kernel P_c12b C_c12b G_c12b_plus hnorm (U 0)).mpr hdesc)
  have hU : SchurOrthogonalDirections (schurComplement (gramMat C_c12b C_c12b) (gramMat C_c12b P_c12b)
      G_c12b_plus (gramMat P_c12b C_c12b)) U := by
    rw [hschur]
    constructor
    · intro a; decide
    · intro a b hab; exfalso; apply hab; exact Fin.ext (by omega)
  have hcap : ∀ {k : Nat} (T : Fin k → QVec 4),
      DescendsThrough (piAug P_c12b T) (fun v => dotVec (C_c12b 0) v) → 1 ≤ k := by
    intro k T hdesc
    have hlin : ∀ a : Fin 1, linComb C_c12b (U a) = C_c12b 0 := by
      intro a; funext i; dsimp [linComb, U]; exact sumFin_id_left_sym (fun j => C_c12b j i) 0
    exact supplies_terms_rank_capacity_bound P_c12b C_c12b G_c12b_plus hnorm U hU T
      (fun a => by rw [hlin a]; exact hdesc)
  have hspan_res : ∀ j : Fin 1, ∃ γ : QVec 3,
      residualVecs P_c12b C_c12b (matMul G_c12b_plus (gramMat P_c12b C_c12b)) j = linComb T_c12b γ := by
    intro j
    refine ⟨fun i => if i = 2 then 1 else 0, ?_⟩
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    decide
  have hnorm_aug : matMul (gramMat (appendFamily P_c12b T_c12b) (appendFamily P_c12b T_c12b))
      (matMul G_c12b_aug_plus (gramMat (appendFamily P_c12b T_c12b) C_c12b)) =
      gramMat (appendFamily P_c12b T_c12b) C_c12b := by decide
  have hrest := supplies_terms_restores_descent P_c12b C_c12b G_c12b_plus hnorm T_c12b hspan_res
  exact ⟨hnorm, hschur, hnot, hcap, hnorm_aug, hrest.2.2 G_c12b_aug_plus hnorm_aug, hrest.2.1 0⟩

def T_c12 : Fin 1 → QVec 3
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

def G_c12_aug_plus : Mat 4 4 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 1
  | 1, 1 => 1
  | 3, 3 => 1
  | _, _ => 0

def vec3_010 : QVec 3
  | ⟨1, _⟩ => 1
  | _ => 0

/-- `C12` Descent-Deficit Witness on the `gram_example.json` 6×6 family + 3-patch Specker
overlap network: `C_ex 0` descends on `P_ex` alone, `C_ex 1` and `C_ex 2` fail (`r = 1`),
any `T` restoring `C_ex 1` satisfies `1 ≤ k`, supplying `T_c12 = [(0,0,1)]` zeroes `S_aug` and
restores descent for all `C_ex`, while the 3-patch Specker overlap network has `phiGlue ≥ 1`. -/
theorem c12_descent_deficit_witness :
    DescendsThrough (piOf P_ex) (fun v => dotVec (C_ex 0) v) ∧
    ¬ DescendsThrough (piOf P_ex) (fun v => dotVec (C_ex 1) v) ∧
    ¬ DescendsThrough (piOf P_ex) (fun v => dotVec (C_ex 2) v) ∧
    (∀ {k : Nat} (T : Fin k → QVec 3),
      DescendsThrough (piAug P_ex T) (fun v => dotVec (C_ex 1) v) → 1 ≤ k) ∧
    matMul (gramMat (appendFamily P_ex T_c12) (appendFamily P_ex T_c12))
      (matMul G_c12_aug_plus (gramMat (appendFamily P_ex T_c12) C_ex)) =
      gramMat (appendFamily P_ex T_c12) C_ex ∧
    schurComplement (gramMat C_ex C_ex) (gramMat C_ex (appendFamily P_ex T_c12))
      G_c12_aug_plus (gramMat (appendFamily P_ex T_c12) C_ex) = zeroMat 3 3 ∧
    (∀ j : Fin 3, DescendsThrough (piAug P_ex T_c12) (fun v => dotVec (C_ex j) v)) ∧
    (∀ p : QVec 8, IsProbabilityDist p →
      (1 : Q) ≤ marginalResidual speckerMarginalM speckerMarginalB p) := by
  have h_norm := gram_example_witness.2.1
  have h_schur := gram_example_witness.2.2.1
  have hC0_span : C_ex 0 = linComb P_ex (fun i => match i.1 with | 0 => 2 | 1 => 1 | _ => 0) := by
    decide
  have hC0_desc : DescendsThrough (piOf P_ex) (fun v => dotVec (C_ex 0) v) := by
    rw [hC0_span]
    exact descendsThrough_of_linComb P_ex _
  have hC1_not : ¬ DescendsThrough (piOf P_ex) (fun v => dotVec (C_ex 1) v) := by
    intro hdesc
    have hlin : linComb C_ex (basisVec (1 : Fin 3)) = C_ex 1 := linComb_basisVec C_ex 1
    rw [← hlin] at hdesc
    have hker := (connected_obs_descends_iff_schur_kernel P_ex C_ex G_PP_plus_ex h_norm (basisVec 1)).mpr hdesc
    rw [h_schur] at hker
    have h1 := (gram_example_witness.2.2.2.2 (basisVec 1)).mp hker
    exact (by decide : basisVec (1 : Fin 3) 1 + 2 * basisVec (1 : Fin 3) 2 ≠ 0) h1
  have hC2_not : ¬ DescendsThrough (piOf P_ex) (fun v => dotVec (C_ex 2) v) := by
    intro hdesc
    have hlin : linComb C_ex (basisVec (2 : Fin 3)) = C_ex 2 := linComb_basisVec C_ex 2
    rw [← hlin] at hdesc
    have hker := (connected_obs_descends_iff_schur_kernel P_ex C_ex G_PP_plus_ex h_norm (basisVec 2)).mpr hdesc
    rw [h_schur] at hker
    have h2 := (gram_example_witness.2.2.2.2 (basisVec 2)).mp hker
    exact (by decide : basisVec (2 : Fin 3) 1 + 2 * basisVec (2 : Fin 3) 2 ≠ 0) h2
  let U : Fin 1 → QVec 3 := fun _ => vec3_010
  have hU : SchurOrthogonalDirections
      (schurComplement (gramMat C_ex C_ex) (gramMat C_ex P_ex) G_PP_plus_ex (gramMat P_ex C_ex)) U := by
    rw [h_schur]
    constructor
    · intro a; decide
    · intro a b hab; exfalso; apply hab; exact Fin.ext (by omega)
  have hcap : ∀ {k : Nat} (T : Fin k → QVec 3),
      DescendsThrough (piAug P_ex T) (fun v => dotVec (C_ex 1) v) → 1 ≤ k := by
    intro k T hdesc
    have hlin : ∀ a : Fin 1, linComb C_ex (U a) = C_ex 1 := by
      intro a; decide
    exact supplies_terms_rank_capacity_bound P_ex C_ex G_PP_plus_ex h_norm U hU T
      (fun a => by rw [hlin a]; exact hdesc)
  have hspan_res : ∀ j : Fin 3, ∃ γ : QVec 1,
      residualVecs P_ex C_ex (matMul G_PP_plus_ex (gramMat P_ex C_ex)) j = linComb T_c12 γ := by
    intro j
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ ?_ j') j
    · refine ⟨fun _ => 0, ?_⟩; decide
    · refine ⟨fun _ => 1, ?_⟩; decide
    · intro j''
      have hj : j'' = 0 := Fin.ext (by omega)
      subst hj
      refine ⟨fun _ => 2, ?_⟩; decide
  have hnorm_aug : matMul (gramMat (appendFamily P_ex T_c12) (appendFamily P_ex T_c12))
      (matMul G_c12_aug_plus (gramMat (appendFamily P_ex T_c12) C_ex)) =
      gramMat (appendFamily P_ex T_c12) C_ex := by decide
  have hrest := supplies_terms_restores_descent P_ex C_ex G_PP_plus_ex h_norm T_c12 hspan_res
  have hspecker : ∀ p : QVec 8, IsProbabilityDist p →
      (1 : Q) ≤ marginalResidual speckerMarginalM speckerMarginalB p :=
    fun p hp => (three_patch_pairwise_compatible_globally_obstructed.2.2.2 p hp).1
  exact ⟨hC0_desc, hC1_not, hC2_not, hcap, hnorm_aug, hrest.2.2 G_c12_aug_plus hnorm_aug,
    hrest.2.1, hspecker⟩

end GR002.PatchGluingHorizon
