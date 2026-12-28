import AnomalonV000.Core

set_option autoImplicit false

/-!
# AnomalonV000.ContextualRewritingAndTapes

AuthorityEffect: None.
Terms: `AnomalonV000.Core` (`Init` only).
Note: canonical owner for single-table partial-action future fidelity is
`Aleph.Discovery.Pfp.FutureTable` (`fm/lean/Aleph/0.2.3.1.5.FutureFaithfulCompression.lean`).
This module adds the distinct corpus results:
1. Paper 000 Lemma S6 contradiction (`F318-S6`).
2. Two-sided congruence envelope & dual adjunction `(-)^+ ⊣ J ⊣ (-)^-` (`F336`, `F346`, `F360`).
3. Restricted-context stability (`F361`) + non-concat-closed countermodel.
4. Witness-specific refinement non-uniqueness (`F337`).
5. Future observation obstruction (`F388`) & canonical future-sufficient carrier (`F389`).
6. DDC tape semantics: endpoint-vs-protection (`F390`), contextual two-sided congruence
   (`F391`, `F414`), subadditivity & non-compositionality of local optima (`F415`, `F416`),
   and boundary-indexed optimal factorization (`F483`, `CM24`).
-/

namespace AnomalonV000.ContextualRewritingAndTapes

open AnomalonV000.Core

/-! ## 1. Paper 000 Lemma S6 impossibility (`F318-S6`) -/

/-- (`F318-S6`) A context-intertwining map into a congruent target cannot
    simultaneously preserve and reflect `ker p` when `c` exposes a collision. -/
theorem lemma_s6_contradiction {X X' R R' : Type}
    (p : X → R) (p' : X' → R') (c : X → X) (c' : X' → X') (η : X → X')
    (hInter : ∀ u, η (c u) = c' (η u))
    (hTargetCong : ∀ u' v', p' u' = p' v' → p' (c' u') = p' (c' v'))
    (hPreserve : ∀ u v, p u = p v → p' (η u) = p' (η v))
    (hReflect : ∀ u v, p u ≠ p v → p' (η u) ≠ p' (η v))
    {x y : X} (hSame : p x = p y) (hDiff : p (c x) ≠ p (c y)) : False := by
  have h1 : p' (η x) = p' (η y) := hPreserve x y hSame
  have h2 : p' (η (c x)) = p' (η (c y)) := by
    rw [hInter x, hInter y]
    exact hTargetCong (η x) (η y) h1
  exact hReflect (c x) (c y) hDiff h2

/-! ## 2. Two-sided congruence envelope & dual adjunction (`F336`, `F346`, `F360`) -/

section CongruenceAdjunction

variable {X Sig : Type}

def IsEquiv (R : X → X → Prop) : Prop :=
  (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧ (∀ x y z, R x y → R y z → R x z)

def IsCong (ops : Sig → X → X) (R : X → X → Prop) : Prop :=
  IsEquiv R ∧ ∀ c x y, R x y → R (ops c x) (ops c y)

def applyWord (ops : Sig → X → X) : List Sig → X → X
  | [], x => x
  | c :: w, x => applyWord ops w (ops c x)

theorem applyWord_append (ops : Sig → X → X) (w₁ w₂ : List Sig) (x : X) :
    applyWord ops (w₁ ++ w₂) x = applyWord ops w₂ (applyWord ops w₁ x) := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons c w₁ ih => exact ih (ops c x)

def RelSub (R S : X → X → Prop) : Prop := ∀ x y, R x y → S x y

/-- Greatest congruence contained in `R`: `R⁻`. -/
def congInterior (ops : Sig → X → X) (R : X → X → Prop) : X → X → Prop :=
  fun x y => ∀ w : List Sig, R (applyWord ops w x) (applyWord ops w y)

/-- Least congruence containing `R`: `R⁺`. -/
def congClosure (ops : Sig → X → X) (R : X → X → Prop) : X → X → Prop :=
  fun x y => ∀ Q : X → X → Prop, IsCong ops Q → RelSub R Q → Q x y

theorem congInterior_isCong (ops : Sig → X → X) {R : X → X → Prop} (hR : IsEquiv R) :
    IsCong ops (congInterior ops R) := by
  refine ⟨⟨fun x w => hR.1 _, fun x y h w => hR.2.1 _ _ (h w),
           fun x y z h1 h2 w => hR.2.2 _ _ _ (h1 w) (h2 w)⟩, ?_⟩
  intro c x y h w
  exact h (c :: w)

theorem congClosure_isCong (ops : Sig → X → X) (R : X → X → Prop) :
    IsCong ops (congClosure ops R) := by
  refine ⟨⟨fun x Q hQ _ => hQ.1.1 x,
           fun x y h Q hQ hRQ => hQ.1.2.1 _ _ (h Q hQ hRQ),
           fun x y z h1 h2 Q hQ hRQ => hQ.1.2.2 _ _ _ (h1 Q hQ hRQ) (h2 Q hQ hRQ)⟩, ?_⟩
  intro c x y h Q hQ hRQ
  exact hQ.2 c _ _ (h Q hQ hRQ)

theorem congInterior_sub (ops : Sig → X → X) (R : X → X → Prop) :
    RelSub (congInterior ops R) R := fun _ _ h => h []

theorem sub_congClosure (ops : Sig → X → X) (R : X → X → Prop) :
    RelSub R (congClosure ops R) := fun _ _ h _ _ hRQ => hRQ _ _ h

/-- (`F360` left adjoint) `R⁺ ⊆ Q ↔ R ⊆ Q` for every congruence `Q`. -/
theorem congClosure_left_adjoint (ops : Sig → X → X) (R Q : X → X → Prop)
    (hQ : IsCong ops Q) :
    RelSub (congClosure ops R) Q ↔ RelSub R Q :=
  ⟨fun h _ _ hxy => h _ _ (sub_congClosure ops R _ _ hxy),
   fun h _ _ hxy => hxy Q hQ h⟩

/-- (`F360` right adjoint) `Q ⊆ R⁻ ↔ Q ⊆ R` for every congruence `Q`. -/
theorem congInterior_right_adjoint (ops : Sig → X → X) (Q R : X → X → Prop)
    (hQ : IsCong ops Q) :
    RelSub Q (congInterior ops R) ↔ RelSub Q R := by
  constructor
  · intro h x y hxy; exact h x y hxy []
  · intro h x y hxy w
    have hword : ∀ (u : List Sig) (a b : X), Q a b → Q (applyWord ops u a) (applyWord ops u b) := by
      intro u
      induction u with
      | nil => intro _ _ hab; exact hab
      | cons c u ih => intro a b hab; exact ih (ops c a) (ops c b) (hQ.2 c a b hab)
    exact h _ _ (hword w x y hxy)

/-- (`F336`) Fixed-point equivalence: `R⁻ = R ↔ R = R⁺ ↔ IsCong ops R`. -/
theorem cong_fixed_iff (ops : Sig → X → X) {R : X → X → Prop} (hR : IsEquiv R) :
    (RelSub R (congInterior ops R) ↔ IsCong ops R) ∧
    (RelSub (congClosure ops R) R ↔ IsCong ops R) := by
  constructor
  · constructor
    · intro h
      refine ⟨hR, fun c x y hxy => h x y hxy [c]⟩
    · intro hC
      exact (congInterior_right_adjoint ops R R hC).mpr (fun _ _ h => h)
  · constructor
    · intro h
      refine ⟨hR, fun c x y hxy => h _ _ ((congClosure_isCong ops R).2 c x y (sub_congClosure ops R x y hxy))⟩
    · intro hC
      exact (congClosure_left_adjoint ops R R hC).mpr (fun _ _ h => h)

/-- (`F361`) Exact restricted-context stability. -/
def restrictedKernel {Rval : Type} (ops : Sig → X → X) (p : X → Rval) (W : List Sig → Prop) :
    X → X → Prop :=
  fun x y => ∀ w, W w → p (applyWord ops w x) = p (applyWord ops w y)

theorem restrictedKernel_isCong_iff {Rval : Type} (ops : Sig → X → X) (p : X → Rval)
    (W : List Sig → Prop) :
    IsCong ops (restrictedKernel ops p W) ↔
      ∀ c x y, restrictedKernel ops p W x y → restrictedKernel ops p W (ops c x) (ops c y) := by
  constructor
  · exact fun h => h.2
  · intro hstep
    exact ⟨⟨fun _ _ _ => rfl, fun _ _ h w hw => (h w hw).symm,
            fun _ _ _ h1 h2 w hw => (h1 w hw).trans (h2 w hw)⟩, hstep⟩

/-- (`F361` countermodel) Concatenation closure of `W` is NOT necessary for congruence:
    `W = {[]}` with injective `p = id` gives `Eq`, which is a congruence for every op. -/
theorem f361_non_concat_closed_still_cong :
    let W : List Unit → Prop := fun w => w = []
    let ops : Unit → Bool → Bool := fun _ b => !b
    ¬ W [()] ∧ IsCong ops (restrictedKernel ops id W) := by
  refine ⟨?_, ?_⟩
  · intro h; cases h
  · rw [restrictedKernel_isCong_iff]
    intro _ x y h w hw
    subst hw
    have hxy : x = y := h [] rfl
    simp [applyWord, hxy]

end CongruenceAdjunction

/-! ## 3. Witness-specific refinement non-uniqueness (`F337`) -/

/-- (`F337` countermodel) On `Fin 4`, `p = [0,0,0,1]`, `c = [0,3,0,3]`, two incomparable
    refinements `{{0,2},{1},{3}}` and `{{0},{1,2},{3}}` both refine `p` and separate `(0,1)`. -/
theorem f337_witness_refinement_nonunique :
    let p : Fin 4 → Nat := fun u => if u.val = 3 then 1 else 0
    let r₁ : Fin 4 → Nat := fun u => if u.val = 0 ∨ u.val = 2 then 0 else if u.val = 1 then 1 else 2
    let r₂ : Fin 4 → Nat := fun u => if u.val = 1 ∨ u.val = 2 then 1 else if u.val = 0 then 0 else 2
    (∀ u v, r₁ u = r₁ v → p u = p v) ∧
    (∀ u v, r₂ u = r₂ v → p u = p v) ∧
    (r₁ (0 : Fin 4) ≠ r₁ (1 : Fin 4)) ∧
    (r₂ (0 : Fin 4) ≠ r₂ (1 : Fin 4)) ∧
    (¬ ∀ u v, r₁ u = r₁ v → r₂ u = r₂ v) ∧
    (¬ ∀ u v, r₂ u = r₂ v → r₁ u = r₁ v) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro h; have := h (0 : Fin 4) (2 : Fin 4) rfl; exact absurd this (by decide)
  · intro h; have := h (1 : Fin 4) (2 : Fin 4) rfl; exact absurd this (by decide)

/-! ## 4. Future observation obstruction (`F388`) & canonical carrier (`F389`) -/

/-- (`F388` countermodel) Equal current obs + equal constant future demand verdicts
    do NOT imply preserved future observations after one step `c`. -/
theorem f388_future_observation_obstruction :
    let p : Fin 4 → Nat := fun u => if u.val ≤ 1 then 0 else if u.val = 2 then 1 else 2
    let c : Fin 4 → Fin 4 := fun u => if u.val = 0 then 2 else if u.val = 1 then 3 else u
    let d : Fin 4 → List Unit → Nat := fun _ _ => 0
    p (0 : Fin 4) = p (1 : Fin 4) ∧
    (∀ w, d (0 : Fin 4) w = d (1 : Fin 4) w) ∧
    p (c (0 : Fin 4)) ≠ p (c (1 : Fin 4)) := by
  exact ⟨by decide, fun _ => rfl, by decide⟩

/-- (`F389`) Canonical future-sufficient relation on combined observations (with `none` for refusal). -/
def runObs {X A O : Type} (step : A → X → Option X) (obs : X → O) :
    List A → X → Option O
  | [], x => some (obs x)
  | a :: w, x => match step a x with
    | none => none
    | some y => runObs step obs w y

def FutureObsEq {X A O : Type} (step : A → X → Option X) (obs : X → O) (x y : X) : Prop :=
  ∀ w : List A, runObs step obs w x = runObs step obs w y

theorem futureObsEq_equiv {X A O : Type} (step : A → X → Option X) (obs : X → O) :
    IsEquiv (FutureObsEq step obs) :=
  ⟨fun _ _ => rfl, fun _ _ h w => (h w).symm, fun _ _ _ h1 h2 w => (h1 w).trans (h2 w)⟩

theorem futureObsEq_step_preserved {X A O : Type} (step : A → X → Option X) (obs : X → O)
    {x y : X} (h : FutureObsEq step obs x y) (a : A) :
    (step a x = none ↔ step a y = none) ∧
    (∀ x' y', step a x = some x' → step a y = some y' → FutureObsEq step obs x' y') := by
  constructor
  · constructor
    · intro hx
      have h1 := h [a]
      cases hy : step a y with
      | none => rfl
      | some y' => simp [runObs, hx, hy] at h1
    · intro hy
      have h1 := h [a]
      cases hx : step a x with
      | none => rfl
      | some x' => simp [runObs, hx, hy] at h1
  · intro x' y' hx hy w
    have hw := h (a :: w)
    simpa [runObs, hx, hy] using hw

/-- Helper: if `obs` and `step` factor through `r : X → Z`, then `runObs` factors through `r`. -/
private theorem runObs_factor {X A O Z : Type}
    (step : A → X → Option X) (obs : X → O)
    (r : X → Z) (stepZ : A → Z → Option Z) (g : Z → O)
    (hObs : ∀ x, obs x = g (r x))
    (hStep : ∀ a x, (step a x).map r = stepZ a (r x)) :
    ∀ (w : List A) (x : X), runObs step obs w x = runObs stepZ g w (r x) := by
  intro w
  induction w with
  | nil =>
    intro x
    simp [runObs, hObs x]
  | cons a w ih =>
    intro x
    have hs := hStep a x
    cases hx : step a x with
    | none =>
      rw [hx] at hs
      simp [runObs, hx, ← hs]
    | some y =>
      rw [hx] at hs
      simp only [Option.map_some] at hs
      simp only [runObs, hx, ← hs]
      exact ih y

/-- (`F389`, Myhill–Nerode coarseness) Any representation `r : X → Z` through which
    both `obs` and `step` factor necessarily refines `FutureObsEq`. -/
theorem futureObsEq_coarsest {X A O Z : Type}
    (step : A → X → Option X) (obs : X → O)
    (r : X → Z) (stepZ : A → Z → Option Z) (g : Z → O)
    (hObs : ∀ x, obs x = g (r x))
    (hStep : ∀ a x, (step a x).map r = stepZ a (r x)) :
    ∀ x y, r x = r y → FutureObsEq step obs x y := by
  intro x y hr w
  rw [runObs_factor step obs r stepZ g hObs hStep w x,
      runObs_factor step obs r stepZ g hObs hStep w y, hr]

/-! ## 5. DDC tape semantics (`F390`, `F391`, `F414`, `F415`, `F416`, `F483`, `CM24`) -/

/-- (`F390` countermodel) Same endpoints `0 → 2`, different intermediate protection (`1 ∉ P`). -/
theorem f390_endpoint_eq_not_tape_eq :
    let P : Fin 3 → Bool := fun x => decide (x.val ≠ 1)
    let t1 : List (Fin 3) := [0, 2]
    let t2 : List (Fin 3) := [0, 1, 2]
    t1.head? = t2.head? ∧ t1.getLast? = t2.getLast? ∧
    t1.all P = true ∧ t2.all P = false := by
  decide

section TapeCongruence

variable {T Obs : Type}

structure PartialTapeMonoid (T : Type) where
  id : T
  comp : T → T → Option T
  comp_id_left : ∀ t, comp id t = some t
  comp_id_right : ∀ t, comp t id = some t

def CtxTapeEq (M : PartialTapeMonoid T) (obs : Option T → Obs) (u v : T) : Prop :=
  ∀ l r : T,
    obs (match M.comp l u with | none => none | some lu => M.comp lu r) =
    obs (match M.comp l v with | none => none | some lv => M.comp lv r)

/-- (`F391`, `F414`) Contextual tape equivalence is contained in `ker obs` and
    is the greatest two-sided context-stable relation contained in `ker obs`. -/
theorem ctxTapeEq_sound_rewrite (M : PartialTapeMonoid T) (obs : Option T → Obs)
    {u v : T} (h : CtxTapeEq M obs u v) : obs (some u) = obs (some v) := by
  have := h M.id M.id
  simpa [M.comp_id_left, M.comp_id_right] using this

theorem ctxTapeEq_greatest (M : PartialTapeMonoid T) (obs : Option T → Obs)
    (R : T → T → Prop)
    (hSub : ∀ u v, R u v → obs (some u) = obs (some v))
    (hCongL : ∀ l u v, R u v →
      (M.comp l u = none ↔ M.comp l v = none) ∧
      (∀ lu lv, M.comp l u = some lu → M.comp l v = some lv → R lu lv))
    (hCongR : ∀ u v r, R u v →
      (M.comp u r = none ↔ M.comp v r = none) ∧
      (∀ ur vr, M.comp u r = some ur → M.comp v r = some vr → R ur vr)) :
    ∀ u v, R u v → CtxTapeEq M obs u v := by
  intro u v huv l r
  have ⟨hLn, hLs⟩ := hCongL l u v huv
  cases hu : M.comp l u with
  | none =>
    have hv := hLn.mp hu
    simp [hv]
  | some lu =>
    cases hv : M.comp l v with
    | none =>
      have := hLn.mpr hv
      rw [hu] at this; cases this
    | some lv =>
      have hluv := hLs lu lv hu hv
      have ⟨hRn, hRs⟩ := hCongR lu lv r hluv
      cases hur : M.comp lu r with
      | none =>
        have hvr := hRn.mp hur
        simp only [hur, hvr]
      | some w₁ =>
        cases hvr : M.comp lv r with
        | none =>
          have := hRn.mpr hvr
          rw [hur] at this; cases this
        | some w₂ =>
          simp only [hur, hvr]
          exact hSub w₁ w₂ (hRs w₁ w₂ hur hvr)

end TapeCongruence

/-- Composable weighted tape system indexed by entry/exit boundaries `B`. -/
structure ComposableCost (B T : Type) where
  src : T → B
  dst : T → B
  cost : T → Nat
  comp : T → T → Option T
  comp_valid : ∀ t₁ t₂, dst t₁ = src t₂ →
    ∃ t, comp t₁ t₂ = some t ∧ src t = src t₁ ∧ dst t = dst t₂ ∧ cost t = cost t₁ + cost t₂

def IsMinCost {B T : Type} (M : ComposableCost B T) (a c : B) (k : Nat) : Prop :=
  (∃ t, M.src t = a ∧ M.dst t = c ∧ M.cost t = k) ∧
  (∀ t, M.src t = a → M.dst t = c → k ≤ M.cost t)

/-- (`F415`, `F483`) Boundary-indexed minimum cost satisfies the triangle inequality
    across every composable intermediate boundary `b`. -/
theorem boundary_subadditivity {B T : Type} (M : ComposableCost B T)
    {a b c : B} {kac kab kbc : Nat}
    (hac : IsMinCost M a c kac) (hab : IsMinCost M a b kab) (hbc : IsMinCost M b c kbc) :
    kac ≤ kab + kbc := by
  obtain ⟨t₁, hs1, hd1, hc1⟩ := hab.1
  obtain ⟨t₂, hs2, hd2, hc2⟩ := hbc.1
  obtain ⟨t, _, hst, hdt, hct⟩ := M.comp_valid t₁ t₂ (hd1.trans hs2.symm)
  have hle := hac.2 t (hst.trans hs1) (hdt.trans hd2)
  omega

/-- (`F416`, `F483`, `CM24`) Greedy local choice picks boundary `A` (cost `1 + 5 = 6`),
    while boundary-indexed optimum picks boundary `B` (cost `2 + 1 = 3 < 6`). -/
theorem cm24_boundary_indexed_opt_beats_greedy :
    let cf : Bool → Nat := fun b => if b then 1 else 2  -- true = A, false = B
    let cg : Bool → Nat := fun b => if b then 5 else 1
    cf true < cf false ∧
    cf false + cg false < cf true + cg true ∧
    cf false + cg false = 3 ∧
    cf true + cg true = 6 := by
  decide

end AnomalonV000.ContextualRewritingAndTapes
