import AnomalonV000.Core
import AnomalonV000.Acquisition

set_option autoImplicit false

/-!
# AnomalonV000.GenerativeAndConservative

AuthorityEffect: None.
Terms: `AnomalonV000.Core`, `AnomalonV000.Acquisition` (`Init` only).
Covers:
1. Finite generative closure via `lfpFin` (`F353`, `F365`, `F366`, `F367`).
2. Invariant escape theorem (`F353`) + maximal-invariant reduction (`F365`).
3. Higher-arity antitonicity failure countermodel (`CM43`).
4. Reachable protection vs universal preservation countermodel (`F366`).
5. Bipolar protected generative acquisition (`F367`).
6. Strong deterministic conservative lifting (`F392`) + forward-only countermodel.
7. Conservative exactness obstruction (`F386`) & quantitative seminorm bound (`F387`).
8. Model-conservative extension persistence (`F383`).
9. Atomic macro conservativity (`F371`) + bypass countermodel (`F355`).
-/

namespace AnomalonV000.GenerativeAndConservative

open AnomalonV000.Core
open AnomalonV000.Core.BitSet
open AnomalonV000.Acquisition

/-! ## 1. Finite generative closure & invariant escape (`F353`, `F365`–`F367`) -/

/-- A finite operation over `Fin n` represented by its explicit guarded transitions:
    `eval args = some y` means applying the operation to `args` yields `y`. -/
structure FinOp (n : Nat) where
  arity : Nat
  /-- Explicit trigger: list of `(input_set_needed, output)` rules. -/
  rules : List (BitSet n × Fin n)

def opApplies {n : Nat} (op : FinOp n) (I : BitSet n) (y : Fin n) : Prop :=
  ∃ r ∈ op.rules, subset r.1 I ∧ r.2 = y

def opStep {n : Nat} (ops : List (FinOp n)) (I : BitSet n) : BitSet n :=
  fun y => decide (∃ op ∈ ops, ∃ r ∈ op.rules, subset r.1 I ∧ r.2 = y)

def OpClosed {n : Nat} (op : FinOp n) (I : BitSet n) : Prop :=
  ∀ r ∈ op.rules, subset r.1 I → I r.2 = true

def OpsClosed {n : Nat} (ops : List (FinOp n)) (I : BitSet n) : Prop :=
  ∀ op ∈ ops, OpClosed op I

theorem opStep_mono {n : Nat} (ops : List (FinOp n)) : OpMono (opStep ops) := by
  intro A B hAB y hy
  simp only [opStep, decide_eq_true_eq] at hy ⊢
  obtain ⟨op, hop, r, hr, hsub, hyEq⟩ := hy
  exact ⟨op, hop, r, hr, subset_trans hsub hAB, hyEq⟩

theorem opStep_subset_iff_opsClosed {n : Nat} (ops : List (FinOp n)) (I : BitSet n) :
    subset (opStep ops I) I ↔ OpsClosed ops I := by
  constructor
  · intro h op hop r hr hsub
    apply h r.2
    simp only [opStep, decide_eq_true_eq]
    exact ⟨op, hop, r, hr, hsub, rfl⟩
  · intro h y hy
    simp only [opStep, decide_eq_true_eq] at hy
    obtain ⟨op, hop, r, hr, hsub, rfl⟩ := hy
    exact h op hop r hr hsub

def genClosure {n : Nat} (ops : List (FinOp n)) (L : BitSet n) : BitSet n :=
  lfpFin (closeOp L (opStep ops))

theorem genClosure_contains_L {n : Nat} (ops : List (FinOp n)) (L : BitSet n) :
    subset L (genClosure ops L) := by
  have hcl := lfpFin_closed (closeOp L (opStep ops)) (closeOp_ext _ _)
  exact ((closeOp_closed_iff _ _ _).mp hcl).1

theorem genClosure_closed {n : Nat} (ops : List (FinOp n)) (L : BitSet n) :
    OpsClosed ops (genClosure ops L) := by
  have hcl := lfpFin_closed (closeOp L (opStep ops)) (closeOp_ext _ _)
  exact (opStep_subset_iff_opsClosed ops _).mp ((closeOp_closed_iff _ _ _).mp hcl).2

theorem genClosure_least {n : Nat} (ops : List (FinOp n)) (L I : BitSet n)
    (hLI : subset L I) (hCl : OpsClosed ops I) :
    subset (genClosure ops L) I := by
  apply lfpFin_least _ (closeOp_mono L (opStep_mono ops))
  exact (closeOp_closed_iff L _ I).mpr ⟨hLI, (opStep_subset_iff_opsClosed ops I).mpr hCl⟩

theorem genClosure_mono_ops {n : Nat} {ops₁ ops₂ : List (FinOp n)} (L : BitSet n)
    (hsub : ∀ op ∈ ops₁, op ∈ ops₂) :
    subset (genClosure ops₁ L) (genClosure ops₂ L) := by
  apply genClosure_least ops₁ L (genClosure ops₂ L) (genClosure_contains_L ops₂ L)
  intro op hop; exact genClosure_closed ops₂ L op (hsub op hop)

/-- Candidate selection helper over `Fin m`. -/
def selectOps {n m : Nat} (menu : Fin m → FinOp n) (B : BitSet m) : List (FinOp n) :=
  ((List.finRange m).filter (fun i => B i)).map menu

theorem mem_selectOps_iff {n m : Nat} (menu : Fin m → FinOp n) (B : BitSet m) (op : FinOp n) :
    op ∈ selectOps menu B ↔ ∃ i : Fin m, B i = true ∧ menu i = op := by
  unfold selectOps
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]

instance {n : Nat} (op : FinOp n) (I : BitSet n) : Decidable (OpClosed op I) := by
  unfold OpClosed; exact inferInstance

def escapeSet {n m : Nat} (menu : Fin m → FinOp n) (I : BitSet n) : BitSet m :=
  fun i => decide (¬ OpClosed (menu i) I)

def IsTargetExclInv {n : Nat} (base : List (FinOp n)) (L T I : BitSet n) : Prop :=
  subset L I ∧ OpsClosed base I ∧ disjoint I T

/-- (`F353`) Exact Invariant-Escape Theorem. -/
theorem invariant_escape_iff {n m : Nat}
    (base : List (FinOp n)) (menu : Fin m → FinOp n) (L T : BitSet n) (B : BitSet m) :
    intersects (genClosure (base ++ selectOps menu B) L) T ↔
      ∀ I : BitSet n, IsTargetExclInv base L T I → intersects B (escapeSet menu I) := by
  constructor
  · intro hHit I hI
    exact Classical.byContradiction fun hNo => by
      have hdis := not_intersects_iff_disjoint.mp hNo
      have hClAll : OpsClosed (base ++ selectOps menu B) I := by
        intro op hop
        rcases List.mem_append.mp hop with hb | hs
        · exact hI.2.1 op hb
        · obtain ⟨i, hiB, rfl⟩ := (mem_selectOps_iff menu B op).mp hs
          exact Classical.byContradiction fun hNotCl => hdis i hiB (decide_eq_true hNotCl)
      have hSub := genClosure_least (base ++ selectOps menu B) L I hI.1 hClAll
      obtain ⟨t, htG, htT⟩ := hHit
      exact hI.2.2 t (hSub t htG) htT
  · intro hAll
    exact Classical.byContradiction fun hNo => by
      have hdisT := not_intersects_iff_disjoint.mp hNo
      let I := genClosure (base ++ selectOps menu B) L
      have hInv : IsTargetExclInv base L T I :=
        ⟨genClosure_contains_L _ L,
         fun op hop => genClosure_closed _ L op (List.mem_append_left _ hop),
         hdisT⟩
      obtain ⟨i, hiB, hEsc⟩ := hAll I hInv
      have hNotCl : ¬ OpClosed (menu i) I := of_decide_eq_true hEsc
      have hMem : menu i ∈ base ++ selectOps menu B :=
        List.mem_append_right _ ((mem_selectOps_iff menu B (menu i)).mpr ⟨i, hiB, rfl⟩)
      exact hNotCl (genClosure_closed _ L (menu i) hMem)

/-- (`F365`) Maximal-invariant reduction holds under antitonicity of `escapeSet`. -/
theorem maximal_invariant_reduction {n m : Nat}
    (base : List (FinOp n)) (menu : Fin m → FinOp n) (L T : BitSet n) (B : BitSet m)
    (hAnti : ∀ I J : BitSet n, subset I J → subset (escapeSet menu J) (escapeSet menu I))
    (hMaxHit : ∀ J : BitSet n,
      IsTargetExclInv base L T J →
      (∀ K : BitSet n, ssubset J K → ¬ IsTargetExclInv base L T K) →
      intersects B (escapeSet menu J)) :
    intersects (genClosure (base ++ selectOps menu B) L) T := by
  rw [invariant_escape_iff]
  intro I hI
  -- Extend `I` to a maximal target-excluding invariant (via `exists_maximal_infeasible_superset`).
  let Fbad : BitSet n → Prop := fun X => ¬ IsTargetExclInv base L T X
  obtain ⟨J, hIJ, hJmax⟩ := exists_maximal_infeasible_superset Fbad (fun h => h hI)
  have hJ : IsTargetExclInv base L T J := Classical.not_not.mp hJmax.1
  have hJmaximal : ∀ K, ssubset J K → ¬ IsTargetExclInv base L T K := fun K hJK => hJmax.2 K hJK
  obtain ⟨i, hiB, hiJ⟩ := hMaxHit J hJ hJmaximal
  exact ⟨i, hiB, hAnti I J hIJ i hiJ⟩

/-- (`CM43`) Higher-arity antitonicity failure countermodel:
    `I = {0} ⊂ J = {0, 1}`, binary rule `{0, 1} → 2` escapes `J` but NOT `I`. -/
theorem cm43_binary_escape_not_antitone :
    let pair01 : BitSet 3 := fun x => decide (x.val = 0 ∨ x.val = 1)
    let op : FinOp 3 := ⟨2, [(pair01, ⟨2, by omega⟩)]⟩
    let menu : Fin 1 → FinOp 3 := fun _ => op
    let I : BitSet 3 := BitSet.singleton ⟨0, by omega⟩
    let J : BitSet 3 := pair01
    subset I J ∧ ¬ subset (escapeSet menu J) (escapeSet menu I) := by
  refine ⟨by decide, ?_⟩
  intro hsub
  have hJ : escapeSet (fun _ : Fin 1 => ⟨2, [(fun x => decide (x.val = 0 ∨ x.val = 1), (2 : Fin 3))]⟩)
      (fun x => decide (x.val = 0 ∨ x.val = 1)) (0 : Fin 1) = true := by
    decide
  have hI : escapeSet (fun _ : Fin 1 => ⟨2, [(fun x => decide (x.val = 0 ∨ x.val = 1), (2 : Fin 3))]⟩)
      (BitSet.singleton (0 : Fin 3)) (0 : Fin 1) = false := by
    decide
  have hbad : escapeSet (fun _ : Fin 1 => ⟨2, [(fun x => decide (x.val = 0 ∨ x.val = 1), (2 : Fin 3))]⟩)
      (BitSet.singleton (0 : Fin 3)) (0 : Fin 1) = true := hsub (0 : Fin 1) hJ
  rw [hI] at hbad; cases hbad

/-- (`F366` countermodel) Reachable protection holds while universal preservation fails:
    `L = {0}`, `T = {1}`, `P = {0, 1, 2}`, unary `g`: `0 → 1`, `2 → 3`.
    Closure `{0, 1} ⊆ P` hits `T`, yet `g(2) = 3 ∉ P`! -/
theorem f366_reachable_protection_not_universal :
    let g : FinOp 4 := ⟨1, [(singleton ⟨0, by omega⟩, ⟨1, by omega⟩),
                            (singleton ⟨2, by omega⟩, ⟨3, by omega⟩)]⟩
    let L : BitSet 4 := singleton ⟨0, by omega⟩
    let T : BitSet 4 := singleton ⟨1, by omega⟩
    let P : BitSet 4 := fun x => decide (x.val ≤ 2)
    intersects (genClosure [g] L) T ∧
    subset (genClosure [g] L) P ∧
    ¬ OpClosed g P := by
  refine ⟨by decide, by decide, ?_⟩
  intro hCl
  have h3 := hCl (singleton ⟨2, by omega⟩, ⟨3, by omega⟩) (by decide) (by decide)
  simp at h3

/-- (`F367`) Bipolar protected generative acquisition is order-convex. -/
theorem protected_gen_orderConvex {n m : Nat}
    (base : List (FinOp n)) (menu : Fin m → FinOp n) (L T P : BitSet n) :
    OrderConvex (fun B : BitSet m =>
      intersects (genClosure (base ++ selectOps menu B) L) T ∧
      subset (genClosure (base ++ selectOps menu B) L) P) := by
  intro A B C hAB hBC ⟨hAT, _⟩ ⟨_, hCP⟩
  have hMono : ∀ X Y : BitSet m, subset X Y →
      subset (genClosure (base ++ selectOps menu X) L)
             (genClosure (base ++ selectOps menu Y) L) := by
    intro X Y hXY
    apply genClosure_mono_ops
    intro op hop
    rcases List.mem_append.mp hop with hb | hs
    · exact List.mem_append_left _ hb
    · obtain ⟨i, hiX, rfl⟩ := (mem_selectOps_iff menu X op).mp hs
      exact List.mem_append_right _ ((mem_selectOps_iff menu Y (menu i)).mpr ⟨i, hXY i hiX, rfl⟩)
  refine ⟨?_, subset_trans (hMono B C hBC) hCP⟩
  obtain ⟨t, htA, htT⟩ := hAT
  exact ⟨t, hMono A B hAB t htA, htT⟩

/-! ## 2. Conservative extension & lifting (`F371`, `F383`, `F386`, `F387`, `F392`) -/

section ConservativeLifting

variable {X X' A : Type}

def runPartial (step : A → X → Option X) : List A → X → Option X
  | [], x => some x
  | a :: w, x => match step a x with
    | none => none
    | some y => runPartial step w y

/-- (`F392`) Strong deterministic conservative lifting preserves enabledness and
    projection across all finite words. -/
theorem strong_conservative_lift_word
    (π : X' → X) (step : A → X → Option X) (step' : A → X' → Option X')
    (hNone : ∀ a x', step' a x' = none ↔ step a (π x') = none)
    (hSome : ∀ a x' y', step' a x' = some y' → step a (π x') = some (π y')) :
    ∀ (w : List A) (x' : X'),
      (runPartial step' w x').map π = runPartial step w (π x') := by
  intro w
  induction w with
  | nil => intro x'; rfl
  | cons a w ih =>
    intro x'
    cases h' : step' a x' with
    | none =>
      have h := (hNone a x').mp h'
      simp [runPartial, h', h]
    | some y' =>
      have h := hSome a x' y' h'
      simp only [runPartial, h', h]
      exact ih y'

/-- (`F392` countermodel) Forward-only lifting allows phantom transitions. -/
theorem forward_only_lift_phantom_countermodel :
    let π : Bool → Bool := id
    let step : Unit → Bool → Option Bool := fun _ _ => none
    let step' : Unit → Bool → Option Bool := fun _ _ => some true
    (∀ a x' y, step a (π x') = some y → ∃ y', step' a x' = some y' ∧ π y' = y) ∧
    (step' () false).isSome = true ∧ (step () (π false)).isSome = false := by
  refine ⟨?_, rfl, rfl⟩
  intro _ _ _ h; cases h

/-- (`F386`) Conservative exactness obstruction (zero axioms). -/
theorem conservative_exactness_obstruction {C C' E E' : Type}
    (d0 : C → E) (d0' : C' → E') (ρ0 : C' → C) (ρ1 : E' → E)
    (hComm : ∀ y', ρ1 (d0' y') = d0 (ρ0 y'))
    {x : E} {x' : E'} (hProj : ρ1 x' = x)
    (hNotExact : ¬ ∃ y, d0 y = x) :
    ¬ ∃ y', d0' y' = x' := by
  rintro ⟨y', hy'⟩
  exact hNotExact ⟨ρ0 y', by rw [← hComm y', hy', hProj]⟩

/-- (`F387`) Quantitative conservative lift lower bound over exact `QFrac`. -/
theorem quantitative_conservative_lift_bound {C C' E E' : Type}
    (d0 : C → E) (d0' : C' → E') (ρ0 : C' → C) (ρ1 : E' → E)
    (sub : E → E → E) (sub' : E' → E' → E')
    (p : E → QFrac) (p' : E' → QFrac) (L Φ : QFrac)
    (hL : 0 ≤ L.num)
    (hBound : ∀ v', QFrac.le (p (ρ1 v')) (QFrac.mul L (p' v')))
    (hSubComm : ∀ a' b', ρ1 (sub' a' b') = sub (ρ1 a') (ρ1 b'))
    (hComm : ∀ y', ρ1 (d0' y') = d0 (ρ0 y'))
    {x : E} {x' : E'} (hProj : ρ1 x' = x)
    (hPhi : ∀ y, QFrac.le Φ (p (sub x (d0 y)))) :
    ∀ y', QFrac.le Φ (QFrac.mul L (p' (sub' x' (d0' y')))) := by
  intro y'
  have h1 := hPhi (ρ0 y')
  have h2 := hBound (sub' x' (d0' y'))
  rw [hSubComm, hProj, hComm] at h2
  have _ := hL
  unfold QFrac.le at h1 h2 ⊢
  -- Cross-multiply transitivity with positive denominators.
  have hd : (0 : Int) < ((p (sub x (d0 (ρ0 y')))).den : Int) := by
    exact Int.natCast_pos.mpr (p (sub x (d0 (ρ0 y')))).den_pos
  have hA := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg (QFrac.mul L (p' (sub' x' (d0' y')))).den)
  have hB := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg Φ.den)
  have hAB : Φ.num * ((p (sub x (d0 (ρ0 y')))).den : Int) *
      ((QFrac.mul L (p' (sub' x' (d0' y')))).den : Int) ≤
      (QFrac.mul L (p' (sub' x' (d0' y')))).num *
      ((p (sub x (d0 (ρ0 y')))).den : Int) * (Φ.den : Int) := by
    calc _ ≤ (p (sub x (d0 (ρ0 y')))).num * (Φ.den : Int) *
            ((QFrac.mul L (p' (sub' x' (d0' y')))).den : Int) := hA
      _ = (p (sub x (d0 (ρ0 y')))).num *
            ((QFrac.mul L (p' (sub' x' (d0' y')))).den : Int) * (Φ.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (Φ.den : Int), ← Int.mul_assoc]
      _ ≤ _ := hB
  have hAB' : ((p (sub x (d0 (ρ0 y')))).den : Int) *
      (Φ.num * ((QFrac.mul L (p' (sub' x' (d0' y')))).den : Int)) ≤
      ((p (sub x (d0 (ρ0 y')))).den : Int) *
      ((QFrac.mul L (p' (sub' x' (d0' y')))).num * (Φ.den : Int)) := by
    calc _ = Φ.num * ((p (sub x (d0 (ρ0 y')))).den : Int) *
            ((QFrac.mul L (p' (sub' x' (d0' y')))).den : Int) := by
          rw [Int.mul_left_comm, Int.mul_assoc]
      _ ≤ (QFrac.mul L (p' (sub' x' (d0' y')))).num *
            ((p (sub x (d0 (ρ0 y')))).den : Int) * (Φ.den : Int) := hAB
      _ = _ := by
          rw [Int.mul_left_comm, Int.mul_assoc]
  exact Int.le_of_mul_le_mul_left hAB' hd

/-- (`F383`) Model-conservative extension preserves semantic countermodels. -/
theorem model_conservative_obstruction_persists {M M' Formula : Type}
    (sat : M → Formula → Prop) (sat' : M' → Formula → Prop)
    (expand : M → M') (hCons : ∀ m φ, sat' (expand m) φ ↔ sat m φ)
    {φ : Formula} (hCounter : ∃ m : M, ¬ sat m φ) :
    ∃ m' : M', ¬ sat' m' φ :=
  let ⟨m, hm⟩ := hCounter
  ⟨expand m, fun h => hm ((hCons m φ).mp h)⟩

/-- (`F371` / `F355` countermodel) Atomic macro bypassing an unprotected state
    preserves endpoint reachability yet violates intermediate protection. -/
theorem atomic_macro_bypass_countermodel :
    let P : BitSet 3 := fun x => decide (x.val = 0 ∨ x.val = 2)
    let step : Fin 3 → Fin 3 → Bool := fun x y =>
      decide ((x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 2))
    let macroStep : Fin 3 → Fin 3 → Bool := fun x y => decide (x.val = 0 ∧ y.val = 2)
    macroStep ⟨0, by omega⟩ ⟨2, by omega⟩ = true ∧
    (∃ u : Fin 3, step ⟨0, by omega⟩ u = true ∧ step u ⟨2, by omega⟩ = true ∧ P u = false) := by
  exact ⟨by decide, ⟨⟨1, by omega⟩, by decide, by decide, by decide⟩⟩

end ConservativeLifting

end AnomalonV000.GenerativeAndConservative
