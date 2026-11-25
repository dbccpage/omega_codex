import Init

namespace Chalmers.Prop2DarkCopyResolution

/-!
Standalone Lean 4.33.0 formalization resolving Proposition 2's dark-copy question
(`CH-11`, `UM-07`, `UMS-08`, plus `SD-08`-style cross-basis carrier invariance)
without an independent constitutive law.

Axiom discipline: `import Init` only, zero `sorry`, zero custom `axiom`,
zero `Classical.choice`, and every public theorem audited via `#print axioms`
strictly within `{propext, Quot.sound}`.
-/

-- ============================================================================
-- Section 1: Generalized Dark-Copy Invariance over Mealy Transducers (M_refl)
-- ============================================================================

structure Mealy (S I O : Type) where
  step : S → I → S
  out : S → I → O

def runMealy {S I O : Type} (m : Mealy S I O) : S → List I → List O
  | _, [] => []
  | s, i :: rest => m.out s i :: runMealy m (m.step s i) rest

def liftMealy {S I O : Type} (m : Mealy S I O) : Mealy (S × Bool) I O where
  step sb i := (m.step sb.1 i, sb.2)
  out sb i := m.out sb.1 i

theorem lifted_mealy_trace_eq_base
    {S I O : Type} (m : Mealy S I O) :
    ∀ (s : S) (b : Bool) (w : List I),
      runMealy (liftMealy m) (s, b) w = runMealy m s w
  | _, _, [] => rfl
  | s, b, i :: rest => by
      simp only [runMealy, liftMealy]
      exact congrArg (fun tail => m.out s i :: tail)
        (lifted_mealy_trace_eq_base m (m.step s i) b rest)

theorem lifted_mealy_dark_copy_invariant
    {S I O : Type} (m : Mealy S I O) (s : S) (w : List I) :
    runMealy (liftMealy m) (s, false) w = runMealy (liftMealy m) (s, true) w := by
  rw [lifted_mealy_trace_eq_base m s false w, lifted_mealy_trace_eq_base m s true w]

inductive ReflMode where
  | direct
  | inverted
  | faultZ
  deriving DecidableEq, Repr

def evalReflMode : ReflMode → Bool → Bool → Bool
  | .direct, x, _ => x
  | .inverted, x, _ => !x
  | .faultZ, _, z => z

inductive ReflInput where
  | eval (x z : Bool)
  | warrant (vAtX1 auth : Bool)
  | perturb (target : ReflMode)
  | selfAudit
  deriving DecidableEq, Repr

structure ReflState9 where
  rho : ReflMode
  selfTag : ReflMode
  deriving DecidableEq, Repr

abbrev ReflOutput := Option (Bool × ReflMode)

-- ReflectiveRevisionBoundary.stepInternalProbe9 uses these two x = true probes.
def classifyMode (rho : ReflMode) : ReflMode :=
  match evalReflMode rho true false, evalReflMode rho true true with
  | true, true => .direct
  | false, false => .inverted
  | false, true => .faultZ
  | true, false => .direct

def mRefl : Mealy ReflState9 ReflInput ReflOutput where
  step s i :=
    match i with
    | .eval _ _ => s
    | .warrant vAtX1 auth =>
        if auth then
          let newRho := if vAtX1 then ReflMode.direct else .inverted
          ⟨newRho, classifyMode newRho⟩
        else s
    | .perturb target => { s with rho := target }
    | .selfAudit => { s with selfTag := classifyMode s.rho }
  out s i :=
    match i with
    | .eval x z => some (evalReflMode s.rho x z, s.selfTag)
    | _ => none

theorem classify_mode_exact (m : ReflMode) : classifyMode m = m := by
  cases m <;> rfl

theorem mRefl_dark_copy_all_traces_invariant (s : ReflState9) (w : List ReflInput) :
    runMealy (liftMealy mRefl) (s, false) w = runMealy (liftMealy mRefl) (s, true) w :=
  lifted_mealy_dark_copy_invariant mRefl s w

theorem mRefl_self_audit_detects_perturb_yet_invariant_across_dark_bit :
    runMealy (liftMealy mRefl) (⟨.direct, .direct⟩, false) [.perturb .faultZ, .selfAudit, .eval false true] =
      [none, none, some (true, .faultZ)] ∧
    runMealy (liftMealy mRefl) (⟨.direct, .direct⟩, true) [.perturb .faultZ, .selfAudit, .eval false true] =
      [none, none, some (true, .faultZ)] := by
  decide

-- ============================================================================
-- Section 2: GR-BIND Tuple Incidence & SD-08 Cross-Basis Carrier Invariance
-- ============================================================================

inductive Hue where
  | red
  | blue
  deriving DecidableEq, Repr

inductive Shape where
  | square
  | circle
  deriving DecidableEq, Repr

def scene1 : List (Hue × Shape) := [(.red, .square), (.blue, .circle)]
def scene2 : List (Hue × Shape) := [(.blue, .square), (.red, .circle)]

def hueBag (sc : List (Hue × Shape)) (h : Hue) : Bool :=
  sc.any (fun hs => hs.1 == h)

def shapeBag (sc : List (Hue × Shape)) (sh : Shape) : Bool :=
  sc.any (fun hs => hs.2 == sh)

def liftReadout {U O : Type} (f : U → O) (ub : U × Bool) : O :=
  f ub.1

/-- Scope note (`LA2-03`): the 4th conjunct holds for any readout `sceneOf : U → List (Hue × Shape)`
by product-projection `liftReadout`, independent of the `scene1 ≠ scene2` bag witness. -/
theorem gr_bind_separates_swapped_pairs_yet_dark_copy_invariant
    {U : Type} (sceneOf : U → List (Hue × Shape)) (u : U) :
    (∀ h : Hue, hueBag scene1 h = hueBag scene2 h) ∧
    (∀ sh : Shape, shapeBag scene1 sh = shapeBag scene2 sh) ∧
    scene1 ≠ scene2 ∧
    liftReadout sceneOf (u, false) = liftReadout sceneOf (u, true) := by
  refine ⟨?_, ?_, by decide, rfl⟩
  · intro h; cases h <;> decide
  · intro sh; cases sh <;> decide

structure CleanBasisIso (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a : A, invFun (toFun a) = a
  right_inv : ∀ b : B, toFun (invFun b) = b
  countA : A → Nat
  countB : B → Nat
  count_iso : ∀ a : A, countB (toFun a) = countA a

def liftBasisIso {A B : Type} (iso : CleanBasisIso A B) (ab : A × Bool) : B × Bool :=
  (iso.toFun ab.1, ab.2)

theorem sd08_cross_basis_count_invariant_preserves_dark_copy
    {A B : Type} (iso : CleanBasisIso A B) (a : A) :
    iso.countA (a, false).1 = iso.countA (a, true).1 ∧
    iso.countB (liftBasisIso iso (a, false)).1 = iso.countB (liftBasisIso iso (a, true)).1 ∧
    iso.countB (liftBasisIso iso (a, false)).1 = iso.countA a := by
  refine ⟨rfl, ?_, iso.count_iso a⟩
  simp only [liftBasisIso, iso.count_iso]

/-- Consumes `CleanBasisIso.invFun`, `left_inv`, and `right_inv` (`LA2-01`) to verify
two-sided inverse roundtrip and inverse count preservation while dark-copy invariance remains. -/
theorem sd08_basis_iso_roundtrip_preserves_count
    {A B : Type} (iso : CleanBasisIso A B) (a : A) (b : B) :
    iso.invFun (iso.toFun a) = a ∧
    iso.toFun (iso.invFun b) = b ∧
    iso.countA (iso.invFun b) = iso.countB b := by
  refine ⟨iso.left_inv a, iso.right_inv b, ?_⟩
  have hc := iso.count_iso (iso.invFun b)
  rw [iso.right_inv b] at hc
  exact hc.symm

-- ============================================================================
-- Section 3: Pullback Underdetermination & Non-Factoring Equivalence
-- ============================================================================

structure Pullback (U V X : Type) (r : U → X) (s : V → X) where
  phys : U
  phen : V
  compat : r phys = s phen

def InImage {α β : Type} (f : α → β) (pred : α → Prop) (y : β) : Prop :=
  ∃ a : α, pred a ∧ f a = y

def CompatibleNullLift {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) : Prop :=
  ∃ p : Pullback U V X r s, p.phys = u ∧ nullSet p.phen

theorem compatible_null_lift_iff_in_image
    {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) :
    CompatibleNullLift r s nullSet u ↔ InImage s nullSet (r u) := by
  constructor
  · rintro ⟨p, hp, hnull⟩
    exact ⟨p.phen, hnull, p.compat.symm.trans (congrArg r hp)⟩
  · rintro ⟨v, hnull, hv⟩
    exact ⟨⟨u, v, hv.symm⟩, rfl, hnull⟩

def FactorsThrough {U P X : Type} (phys : U → P) (r : U → X) : Prop :=
  ∀ u₁ u₂ : U, phys u₁ = phys u₂ → r u₁ = r u₂

theorem physical_parity_stalk_preserves_null_lift
    {U V X P : Type} (phys : U → P) (r : U → X) (s : V → X) (nullSet : V → Prop)
    (hfac : FactorsThrough phys r) (u c : U) (hpar : phys c = phys u) :
    CompatibleNullLift r s nullSet u ↔ CompatibleNullLift r s nullSet c := by
  have hr : r c = r u := hfac c u hpar
  constructor
  · intro ⟨p, hpu, hv0⟩
    have hcomp : r c = s p.phen := hr.trans ((congrArg r hpu).symm.trans p.compat)
    exact ⟨⟨c, p.phen, hcomp⟩, rfl, hv0⟩
  · intro ⟨p, hpc, hv0⟩
    have hcomp : r u = s p.phen := hr.symm.trans ((congrArg r hpc).symm.trans p.compat)
    exact ⟨⟨u, p.phen, hcomp⟩, rfl, hv0⟩

theorem excluding_u_over_parity_excludes_comparator
    {U V X P : Type} (phys : U → P) (r : U → X) (s : V → X) (nullSet : V → Prop)
    (hfac : FactorsThrough phys r) (u c : U) (hpar : phys c = phys u)
    (hno : ¬ CompatibleNullLift r s nullSet u) :
    ¬ CompatibleNullLift r s nullSet c := by
  intro hc
  exact hno ((physical_parity_stalk_preserves_null_lift phys r s nullSet hfac u c hpar).mpr hc)

theorem factors_through_fst_iff_dark_lit_equal
    {U X : Type} (r : U × Bool → X) :
    FactorsThrough Prod.fst r ↔ ∀ u : U, r (u, false) = r (u, true) := by
  constructor
  · intro hfac u
    exact hfac (u, false) (u, true) rfl
  · intro heq x y hxy
    cases x with
    | mk ux bx =>
        cases y with
        | mk uy by_ =>
            have huxy : ux = uy := hxy
            subst huxy
            cases bx <;> cases by_
            · rfl
            · exact heq ux
            · exact (heq ux).symm
            · rfl

theorem non_factoring_stalk_iff_dark_lit_not_all_equal
    {U X : Type} (r : U × Bool → X) :
    (¬ FactorsThrough Prod.fst r) ↔ ¬ (∀ u : U, r (u, false) = r (u, true)) := by
  have h := factors_through_fst_iff_dark_lit_equal r
  exact ⟨fun hn hall => hn (h.mpr hall), fun hn hfac => hn (h.mp hfac)⟩

def finAnyBool : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ || finAnyBool n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

theorem fin_any_bool_eq_true_iff :
    ∀ (n : Nat) (f : Fin n → Bool), finAnyBool n f = true ↔ ∃ i : Fin n, f i = true
  | 0, _ => by
      constructor
      · intro h
        exact Bool.noConfusion h
      · intro ⟨i, _⟩
        exact Fin.elim0 i
  | n + 1, f => by
      simp only [finAnyBool, Bool.or_eq_true]
      constructor
      · intro h
        cases h with
        | inl h0 => exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
        | inr hr =>
            have ⟨j, hj⟩ := (fin_any_bool_eq_true_iff n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).mp hr
            exact ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, hj⟩
      · intro ⟨i, hi⟩
        cases i with
        | mk val isLt =>
            cases val with
            | zero => exact Or.inl hi
            | succ k =>
                apply Or.inr
                exact (fin_any_bool_eq_true_iff n (fun j => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).mpr
                  ⟨⟨k, Nat.lt_of_succ_lt_succ isLt⟩, hi⟩

theorem finite_non_factoring_stalk_iff_exists_witness
    {n : Nat} {X : Type} [DecidableEq X] (r : Fin n × Bool → X) :
    (¬ FactorsThrough Prod.fst r) ↔ ∃ u : Fin n, r (u, false) ≠ r (u, true) := by
  constructor
  · intro hnfac
    have hall : ¬ (∀ u : Fin n, r (u, false) = r (u, true)) :=
      (non_factoring_stalk_iff_dark_lit_not_all_equal r).mp hnfac
    cases h : finAnyBool n (fun u => decide (r (u, false) ≠ r (u, true))) with
    | true =>
        have ⟨u, hu⟩ := (fin_any_bool_eq_true_iff n (fun u => decide (r (u, false) ≠ r (u, true)))).mp h
        rw [decide_eq_true_eq] at hu
        exact ⟨u, hu⟩
    | false =>
        exfalso
        apply hall
        intro u
        cases heq : decide (r (u, false) = r (u, true)) with
        | true =>
            exact of_decide_eq_true heq
        | false =>
            exfalso
            have hne : decide (r (u, false) ≠ r (u, true)) = true :=
              decide_eq_true (of_decide_eq_false heq)
            have htrue : finAnyBool n (fun j => decide (r (j, false) ≠ r (j, true))) = true :=
              (fin_any_bool_eq_true_iff n (fun j => decide (r (j, false) ≠ r (j, true)))).mpr ⟨u, hne⟩
            rw [h] at htrue
            exact Bool.noConfusion htrue
  · intro ⟨u, hne⟩ hfac
    exact hne (hfac (u, false) (u, true) rfl)

theorem no_u_factoring_stalk_separates_dark_copy
    {U V X : Type} (r : U × Bool → X) (s : V → X) (nullSet : V → Prop)
    (hfac : FactorsThrough Prod.fst r) (u : U) :
    CompatibleNullLift r s nullSet (u, false) ↔ CompatibleNullLift r s nullSet (u, true) :=
  physical_parity_stalk_preserves_null_lift Prod.fst r s nullSet hfac (u, false) (u, true) rfl

theorem pullback_separation_entails_non_factoring_stalk
    {U V X : Type} (r : U × Bool → X) (s : V → X) (nullSet : V → Prop)
    (u : U) (b : Bool)
    (hasNull : CompatibleNullLift r s nullSet (u, b))
    (excludesNull : ¬ CompatibleNullLift r s nullSet (u, !b)) :
    r (u, b) ≠ r (u, !b) ∧ ¬ FactorsThrough Prod.fst r := by
  have hne : r (u, b) ≠ r (u, !b) := by
    intro heq
    have himage := (compatible_null_lift_iff_in_image r s nullSet (u, b)).mp hasNull
    rw [heq] at himage
    exact excludesNull ((compatible_null_lift_iff_in_image r s nullSet (u, !b)).mpr himage)
  exact ⟨hne, fun hfac => hne (hfac (u, b) (u, !b) rfl)⟩

-- ============================================================================
-- Section 4: Non-Product Coupling Equivalence for Adaptive Protocols
-- ============================================================================

inductive AdaptiveProtocol (I O : Type) where
  | halt : AdaptiveProtocol I O
  | act : I → (O → AdaptiveProtocol I O) → AdaptiveProtocol I O

def runStepTrace {I S O : Type} (step : I → S → S) (readout : S → O) :
    AdaptiveProtocol I O → S → List O
  | .halt, _ => []
  | .act i next, s =>
      let s' := step i s
      let o := readout s'
      o :: runStepTrace step readout (next o) s'

def FactorsAsProduct {I U O : Type}
    (step : I → U × Bool → U × Bool) (readout : U × Bool → O) : Prop :=
  (∀ i : I, ∀ u : U, ∀ b : Bool, step i (u, b) = ((step i (u, false)).1, b)) ∧
  (∀ u : U, ∀ b : Bool, readout (u, b) = readout (u, false))

theorem product_factors_preserve_all_step_traces
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O)
    (hprod : FactorsAsProduct step readout) :
    ∀ (p : AdaptiveProtocol I O) (u : U),
      runStepTrace step readout p (u, false) = runStepTrace step readout p (u, true) := by
  intro p
  induction p with
  | halt =>
      intro _
      rfl
  | act i next ih =>
      intro u
      have hf := hprod.1 i u false
      have ht := hprod.1 i u true
      have hro_f : readout (step i (u, false)) = readout ((step i (u, false)).1, false) := by
        rw [hf]
      have hro_t : readout (step i (u, true)) = readout ((step i (u, false)).1, false) := by
        rw [ht]
        exact hprod.2 (step i (u, false)).1 true
      have ho_eq : readout (step i (u, false)) = readout (step i (u, true)) :=
        hro_f.trans hro_t.symm
      change readout (step i (u, false)) ::
          runStepTrace step readout (next (readout (step i (u, false)))) (step i (u, false)) =
        readout (step i (u, true)) ::
          runStepTrace step readout (next (readout (step i (u, true)))) (step i (u, true))
      rw [hf, ht, hprod.2 (step i (u, false)).1 true]
      exact congrArg (fun tail => readout ((step i (u, false)).1, false) :: tail)
        (ih (readout ((step i (u, false)).1, false)) (step i (u, false)).1)

theorem trace_separation_entails_non_product_coupling
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O)
    (p : AdaptiveProtocol I O) (u : U)
    (hsep : runStepTrace step readout p (u, false) ≠ runStepTrace step readout p (u, true)) :
    ¬ FactorsAsProduct step readout := by
  intro hprod
  exact hsep (product_factors_preserve_all_step_traces step readout hprod p u)

-- Even if an update flips the unobservable bit `b` (`b ↦ !b`) while keeping
-- the U-component `stepU i ub.1` and U-factored readout `readout ub.1` unchanged,
-- every finite adaptive physical trace remains identical across `false` and `true`.
def uFactoredStep {I U : Type} (stepU : I → U → U) (flipB : I → Bool → Bool)
    (i : I) (ub : U × Bool) : U × Bool :=
  (stepU i ub.1, flipB i ub.2)

theorem e_flip_only_preserves_physical_traces
    {I U O : Type} (stepU : I → U → U) (flipB : I → Bool → Bool) (readout : U → O) :
    ∀ (p : AdaptiveProtocol I O) (u : U) (b : Bool),
      runStepTrace (uFactoredStep stepU flipB) (liftReadout readout) p (u, b) =
        runStepTrace stepU readout p u
  | .halt, _, _ => rfl
  | .act i next, u, b => by
      simp only [runStepTrace, uFactoredStep, liftReadout]
      exact congrArg (fun tail => readout (stepU i u) :: tail)
        (e_flip_only_preserves_physical_traces stepU flipB readout
          (next (readout (stepU i u))) (stepU i u) (flipB i b))

theorem pullback_product_rebracket_coexistence
    {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U)
    (v1 v0 : V) (hlit : r u = s v1) (hnlit : ¬ nullSet v1)
    (hnull : r u = s v0) (hv0 : nullSet v0) :
    (∃ p1 : Pullback (U × Bool) V X (fun ub => r ub.1) s,
      p1.phys = (u, true) ∧ ¬ nullSet p1.phen) ∧
    CompatibleNullLift (fun ub => r ub.1) s nullSet (u, false) ∧
    CompatibleNullLift (fun ub => r ub.1) s nullSet (u, true) := by
  exact ⟨⟨⟨(u, true), v1, hlit⟩, rfl, hnlit⟩,
         ⟨⟨(u, false), v0, hnull⟩, rfl, hv0⟩,
         ⟨⟨(u, true), v0, hnull⟩, rfl, hv0⟩⟩

-- Bidirectional full-physical-state trace equivalence (swarm refinement):
-- Splitting `FactorsAsProduct` into `PhysicalFactors` + `KeepsBit` and exposing
-- the full physical state `(ub.1, readout ub)` yields a constructive `↔`!
def PhysicalFactors {I U O : Type}
    (step : I → U × Bool → U × Bool) (readout : U × Bool → O) : Prop :=
  (∀ i : I, ∀ u : U, ∀ b : Bool, (step i (u, b)).1 = (step i (u, false)).1) ∧
  (∀ u : U, ∀ b : Bool, readout (u, b) = readout (u, false))

def KeepsBit {I U : Type} (step : I → U × Bool → U × Bool) : Prop :=
  ∀ i : I, ∀ u : U, ∀ b : Bool, (step i (u, b)).2 = b

def FullPhysicalReadout {U O : Type} (readout : U × Bool → O) (ub : U × Bool) : U × O :=
  (ub.1, readout ub)

def fullInitAndTrace {I U O : Type}
    (step : I → U × Bool → U × Bool) (readout : U × Bool → O)
    (p : AdaptiveProtocol I (U × O)) (ub : U × Bool) : List (U × O) :=
  FullPhysicalReadout readout ub :: runStepTrace step (FullPhysicalReadout readout) p ub

def FullTraceInvariant {I U O : Type}
    (step : I → U × Bool → U × Bool) (readout : U × Bool → O) : Prop :=
  ∀ (p : AdaptiveProtocol I (U × O)) (u : U),
    fullInitAndTrace step readout p (u, false) =
      fullInitAndTrace step readout p (u, true)

theorem factors_as_product_iff_physical_and_keeps_bit
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O) :
    FactorsAsProduct step readout ↔ PhysicalFactors step readout ∧ KeepsBit step := by
  constructor
  · intro ⟨hstep, hro⟩
    refine ⟨⟨?_, hro⟩, ?_⟩
    · intro i u b
      have h := congrArg Prod.fst (hstep i u b)
      exact h
    · intro i u b
      have h := congrArg Prod.snd (hstep i u b)
      exact h
  · intro ⟨⟨hphys, hro⟩, hbit⟩
    refine ⟨?_, hro⟩
    · intro i u b
      exact Prod.ext (hphys i u b) (hbit i u b)

theorem physical_factors_trace_eq_base
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O)
    (hphys : PhysicalFactors step readout) :
    ∀ (p : AdaptiveProtocol I (U × O)) (u : U) (b : Bool),
      runStepTrace step (FullPhysicalReadout readout) p (u, b) =
        runStepTrace (fun i u' => (step i (u', false)).1)
          (fun u' => (u', readout (u', false))) p u := by
  intro p
  induction p with
  | halt =>
      intro _ _
      rfl
  | act i next ih =>
      intro u b
      have hf1 : (step i (u, b)).1 = (step i (u, false)).1 := hphys.1 i u b
      have ho : FullPhysicalReadout readout (step i (u, b)) =
          ((step i (u, false)).1, readout ((step i (u, false)).1, false)) := by
        refine Prod.ext hf1 ?_
        calc
          readout (step i (u, b))
              = readout ((step i (u, b)).1, false) := hphys.2 (step i (u, b)).1 (step i (u, b)).2
          _ = readout ((step i (u, false)).1, false) := by rw [hf1]
      change FullPhysicalReadout readout (step i (u, b)) ::
          runStepTrace step (FullPhysicalReadout readout)
            (next (FullPhysicalReadout readout (step i (u, b)))) (step i (u, b)) =
        ((step i (u, false)).1, readout ((step i (u, false)).1, false)) ::
          runStepTrace (fun i u' => (step i (u', false)).1)
            (fun u' => (u', readout (u', false)))
            (next ((step i (u, false)).1, readout ((step i (u, false)).1, false)))
            (step i (u, false)).1
      rw [ho]
      refine congrArg (fun tail => ((step i (u, false)).1, readout ((step i (u, false)).1, false)) :: tail) ?_
      have hstep : step i (u, b) = ((step i (u, false)).1, (step i (u, b)).2) :=
        Prod.ext hf1 rfl
      rw [hstep]
      exact ih ((step i (u, false)).1, readout ((step i (u, false)).1, false))
        (step i (u, false)).1 (step i (u, b)).2

theorem physical_factors_iff_full_trace_invariant
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O) :
    PhysicalFactors step readout ↔ FullTraceInvariant step readout := by
  constructor
  · intro hphys p u
    simp only [fullInitAndTrace]
    have hhead : FullPhysicalReadout readout (u, false) = FullPhysicalReadout readout (u, true) :=
      Prod.ext rfl (hphys.2 u true).symm
    rw [hhead, physical_factors_trace_eq_base step readout hphys p u false,
        physical_factors_trace_eq_base step readout hphys p u true]
  · intro hinv
    refine ⟨?_, ?_⟩
    · intro i u b
      cases b with
      | false => rfl
      | true =>
          have h1 := hinv (.act i (fun _ => .halt)) u
          simp only [fullInitAndTrace, runStepTrace, FullPhysicalReadout] at h1
          have hfst := congrArg
            (fun xs => match xs with | _ :: x :: _ => x.1 | _ => (step i (u, false)).1) h1
          exact hfst.symm
    · intro u b
      cases b with
      | false => rfl
      | true =>
          have h0 := hinv .halt u
          simp only [fullInitAndTrace, runStepTrace, FullPhysicalReadout] at h0
          have hsnd := congrArg
            (fun xs => match xs with | x :: _ => x.2 | [] => readout (u, false)) h0
          exact hsnd.symm

theorem product_factors_iff_full_trace_given_keeps_bit
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O)
    (hbit : KeepsBit step) :
    FactorsAsProduct step readout ↔ FullTraceInvariant step readout := by
  constructor
  · intro hprod
    exact (physical_factors_iff_full_trace_invariant step readout).mp
      ((factors_as_product_iff_physical_and_keeps_bit step readout).mp hprod).1
  · intro hinv
    exact (factors_as_product_iff_physical_and_keeps_bit step readout).mpr
      ⟨(physical_factors_iff_full_trace_invariant step readout).mpr hinv, hbit⟩

-- Finite Countermodel [F] (swarm): bit-preserving, bit-dependent physical step
-- with a mute readout preserves all emitted readout traces while failing `FullTraceInvariant`.
def hiddenCoupledStep (_ : Unit) (ub : Bool × Bool) : Bool × Bool := (ub.2, ub.2)
def muteReadout (_ : Bool × Bool) : Bool := false

theorem mute_readout_coupled_step_witness :
    KeepsBit hiddenCoupledStep ∧
    (∀ (p : AdaptiveProtocol Unit Bool) (u : Bool),
      runStepTrace hiddenCoupledStep muteReadout p (u, false) =
        runStepTrace hiddenCoupledStep muteReadout p (u, true)) ∧
    ¬ FactorsAsProduct hiddenCoupledStep muteReadout ∧
    ¬ FullTraceInvariant hiddenCoupledStep muteReadout := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ b; rfl
  · have hconst : ∀ (p : AdaptiveProtocol Unit Bool) (z1 z2 : Bool × Bool),
        runStepTrace hiddenCoupledStep muteReadout p z1 =
          runStepTrace hiddenCoupledStep muteReadout p z2 := by
      intro p
      induction p with
      | halt => intro _ _; rfl
      | act _ next ih =>
          intro z1 z2
          simp only [runStepTrace, muteReadout]
          exact congrArg (fun tail => false :: tail)
            (ih false (hiddenCoupledStep () z1) (hiddenCoupledStep () z2))
    intro p u
    exact hconst p (u, false) (u, true)
  · intro hprod
    have hstep := hprod.1 () false true
    have hfst := congrArg Prod.fst hstep
    exact Bool.noConfusion hfst
  · intro hinv
    have h1 := hinv (.act () (fun _ => .halt)) false
    simp only [fullInitAndTrace, runStepTrace, FullPhysicalReadout, hiddenCoupledStep] at h1
    have hfst := congrArg (fun xs => match xs with | _ :: x :: _ => x.1 | _ => false) h1
    exact Bool.noConfusion hfst

-- Finite Countermodel [D] (swarm): excluding one designated null label `v0`
-- does not exclude all null lifts when `V_0` has multiple elements with distinct stalk values.
inductive MultiNullQual where
  | bot0
  | bot1
  | vivid
  deriving DecidableEq, Repr

def isMultiNull : MultiNullQual → Prop
  | .bot0 => True
  | .bot1 => True
  | .vivid => False

def rConstTrue (_ : Unit) : Bool := true
def sMultiNull : MultiNullQual → Bool
  | .bot0 => false
  | .bot1 => true
  | .vivid => true

theorem designated_null_vs_all_null_separation :
    (∃ pLit : Pullback Unit MultiNullQual Bool rConstTrue sMultiNull,
      pLit.phys = () ∧ ¬ isMultiNull pLit.phen) ∧
    rConstTrue () ≠ sMultiNull .bot0 ∧
    CompatibleNullLift rConstTrue sMultiNull isMultiNull () := by
  exact ⟨⟨⟨(), .vivid, rfl⟩, rfl, (fun h => h)⟩,
         by decide,
         ⟨⟨(), .bot1, rfl⟩, rfl, trivial⟩⟩

-- Concrete finite non-product witness: if physical readout flips with `b`,
-- single-step protocol separates `(u, false)` from `(u, true)`, violating `FactorsAsProduct`.
def coupledStep (_ : Unit) (ub : Unit × Bool) : Unit × Bool := ub
def coupledReadout (ub : Unit × Bool) : Bool := ub.2
def oneShotProtocol : AdaptiveProtocol Unit Bool := .act () (fun _ => .halt)

theorem non_product_readout_separates_witness :
    runStepTrace coupledStep coupledReadout oneShotProtocol ((), false) ≠
      runStepTrace coupledStep coupledReadout oneShotProtocol ((), true) ∧
    ¬ FactorsAsProduct coupledStep coupledReadout := by
  refine ⟨by decide, ?_⟩
  apply trace_separation_entails_non_product_coupling coupledStep coupledReadout oneShotProtocol ()
  decide

-- ============================================================================
-- Section 5: Explicit Finite Countermodels for Non-Constitutive Escapes
-- ============================================================================

-- 5a. Multi-path Re-probing Invariance (X_reprobe) vs 2-State Comparator Horn
inductive ReprobeAgent where
  | subjO
  | comparatorC
  deriving DecidableEq, Repr

inductive ReprobeQual where
  | bot
  | vividRim
  deriving DecidableEq, Repr

def isNullBot : ReprobeQual → Prop
  | .bot => True
  | .vividRim => False

def rReprobe : ReprobeAgent → Bool := fun _ => true
def sOpen : ReprobeQual → Bool := fun _ => true
def sCoupled : ReprobeQual → Bool
  | .bot => false
  | .vividRim => true

theorem reprobing_invariance_countermodel :
    (∃ pLit : Pullback ReprobeAgent ReprobeQual Bool rReprobe sOpen,
      pLit.phys = .subjO ∧ ¬ isNullBot pLit.phen) ∧
    CompatibleNullLift rReprobe sOpen isNullBot .subjO ∧
    (∃ pLit : Pullback ReprobeAgent ReprobeQual Bool rReprobe sCoupled,
      pLit.phys = .subjO ∧ ¬ isNullBot pLit.phen) ∧
    ¬ CompatibleNullLift rReprobe sCoupled isNullBot .subjO ∧
    ¬ CompatibleNullLift rReprobe sCoupled isNullBot .comparatorC := by
  refine ⟨⟨⟨.subjO, .vividRim, rfl⟩, rfl, (fun h => h)⟩,
          ⟨⟨.subjO, .bot, rfl⟩, rfl, trivial⟩,
          ⟨⟨.subjO, .vividRim, rfl⟩, rfl, (fun h => h)⟩,
          ?_, ?_⟩
  · intro ⟨p, hpu, hv0⟩
    have hcomp : rReprobe .subjO = sCoupled p.phen := (congrArg rReprobe hpu).symm.trans p.compat
    cases hp : p.phen
    · rw [hp] at hcomp; exact Bool.noConfusion hcomp
    · rw [hp] at hv0; exact hv0
  · exact excluding_u_over_parity_excludes_comparator rReprobe rReprobe sCoupled isNullBot
      (fun _ _ h => h) .subjO .comparatorC rfl (by
        intro ⟨p, hpu, hv0⟩
        have hcomp : rReprobe .subjO = sCoupled p.phen := (congrArg rReprobe hpu).symm.trans p.compat
        cases hp : p.phen
        · rw [hp] at hcomp; exact Bool.noConfusion hcomp
        · rw [hp] at hv0; exact hv0)

-- 5b. Lexical Revision (Live Looking omega_1 vs Occluded Replay omega_2) on U x Bool
inductive WordState where
  | glowed
  | haloed
  deriving DecidableEq, Repr

inductive LookMode where
  | liveEdgeContrast   -- omega_1: edge contrast live
  | occludedReplay     -- omega_2: caption-only replay
  deriving DecidableEq, Repr

def reviseWordStep : LookMode → WordState → WordState
  | .liveEdgeContrast, .glowed => .haloed
  | .liveEdgeContrast, .haloed => .haloed
  | .occludedReplay, w => w

theorem referential_lexical_revision_separates_omega1_omega2_yet_preserves_dark_copy :
    reviseWordStep .liveEdgeContrast .glowed = .haloed ∧
    reviseWordStep .occludedReplay .glowed = .glowed ∧
    runStepTrace (fun lm (ub : WordState × Bool) => (reviseWordStep lm ub.1, ub.2))
      (fun ub => ub.1) (.act .liveEdgeContrast (fun _ => .halt)) (.glowed, false) =
      runStepTrace (fun lm (ub : WordState × Bool) => (reviseWordStep lm ub.1, ub.2))
        (fun ub => ub.1) (.act .liveEdgeContrast (fun _ => .halt)) (.glowed, true) := by
  decide

-- 5c. Fading / Dancing Qualia Coherence Premise Boundary
structure QualiaCoherenceModel where
  bioLevel : ReprobeQual
  siliconLevel : ReprobeQual
  psychophysicalLaw : Prop
  noticedShift : Prop
  coherenceLaw : psychophysicalLaw → bioLevel ≠ siliconLevel → noticedShift

def darkBothModel : QualiaCoherenceModel where
  bioLevel := .bot
  siliconLevel := .bot
  psychophysicalLaw := False
  noticedShift := False
  coherenceLaw := fun hlaw _ => False.elim hlaw

def darkSiliconUnnoticedModel : QualiaCoherenceModel where
  bioLevel := .vividRim
  siliconLevel := .bot
  psychophysicalLaw := False
  noticedShift := False
  coherenceLaw := fun hlaw _ => False.elim hlaw

theorem coherence_clause_allows_unnoticed_gap_without_law :
    darkBothModel.siliconLevel = .bot ∧
    darkSiliconUnnoticedModel.bioLevel = .vividRim ∧
    darkSiliconUnnoticedModel.siliconLevel = .bot ∧
    ¬ darkSiliconUnnoticedModel.noticedShift := by
  refine ⟨rfl, rfl, rfl, (fun h => h)⟩

/-- Consumes `QualiaCoherenceModel.coherenceLaw` and `psychophysicalLaw` (`LA2-02`):
whenever `psychophysicalLaw` holds and `bioLevel ≠ siliconLevel`, `noticedShift` follows;
in `darkSiliconUnnoticedModel`, `psychophysicalLaw` is absent (`False`). -/
theorem coherence_law_forces_noticed_shift_when_active
    (m : QualiaCoherenceModel)
    (hlaw : m.psychophysicalLaw) (hneq : m.bioLevel ≠ m.siliconLevel) :
    m.noticedShift :=
  m.coherenceLaw hlaw hneq

end Chalmers.Prop2DarkCopyResolution

#print axioms Chalmers.Prop2DarkCopyResolution.lifted_mealy_trace_eq_base
#print axioms Chalmers.Prop2DarkCopyResolution.lifted_mealy_dark_copy_invariant
#print axioms Chalmers.Prop2DarkCopyResolution.classify_mode_exact
#print axioms Chalmers.Prop2DarkCopyResolution.mRefl_dark_copy_all_traces_invariant
#print axioms Chalmers.Prop2DarkCopyResolution.mRefl_self_audit_detects_perturb_yet_invariant_across_dark_bit
#print axioms Chalmers.Prop2DarkCopyResolution.gr_bind_separates_swapped_pairs_yet_dark_copy_invariant
#print axioms Chalmers.Prop2DarkCopyResolution.sd08_cross_basis_count_invariant_preserves_dark_copy
#print axioms Chalmers.Prop2DarkCopyResolution.sd08_basis_iso_roundtrip_preserves_count
#print axioms Chalmers.Prop2DarkCopyResolution.compatible_null_lift_iff_in_image
#print axioms Chalmers.Prop2DarkCopyResolution.physical_parity_stalk_preserves_null_lift
#print axioms Chalmers.Prop2DarkCopyResolution.excluding_u_over_parity_excludes_comparator
#print axioms Chalmers.Prop2DarkCopyResolution.factors_through_fst_iff_dark_lit_equal
#print axioms Chalmers.Prop2DarkCopyResolution.non_factoring_stalk_iff_dark_lit_not_all_equal
#print axioms Chalmers.Prop2DarkCopyResolution.fin_any_bool_eq_true_iff
#print axioms Chalmers.Prop2DarkCopyResolution.finite_non_factoring_stalk_iff_exists_witness
#print axioms Chalmers.Prop2DarkCopyResolution.no_u_factoring_stalk_separates_dark_copy
#print axioms Chalmers.Prop2DarkCopyResolution.pullback_separation_entails_non_factoring_stalk
#print axioms Chalmers.Prop2DarkCopyResolution.product_factors_preserve_all_step_traces
#print axioms Chalmers.Prop2DarkCopyResolution.trace_separation_entails_non_product_coupling
#print axioms Chalmers.Prop2DarkCopyResolution.e_flip_only_preserves_physical_traces
#print axioms Chalmers.Prop2DarkCopyResolution.pullback_product_rebracket_coexistence
#print axioms Chalmers.Prop2DarkCopyResolution.factors_as_product_iff_physical_and_keeps_bit
#print axioms Chalmers.Prop2DarkCopyResolution.physical_factors_trace_eq_base
#print axioms Chalmers.Prop2DarkCopyResolution.physical_factors_iff_full_trace_invariant
#print axioms Chalmers.Prop2DarkCopyResolution.product_factors_iff_full_trace_given_keeps_bit
#print axioms Chalmers.Prop2DarkCopyResolution.mute_readout_coupled_step_witness
#print axioms Chalmers.Prop2DarkCopyResolution.designated_null_vs_all_null_separation
#print axioms Chalmers.Prop2DarkCopyResolution.non_product_readout_separates_witness
#print axioms Chalmers.Prop2DarkCopyResolution.reprobing_invariance_countermodel
#print axioms Chalmers.Prop2DarkCopyResolution.referential_lexical_revision_separates_omega1_omega2_yet_preserves_dark_copy
#print axioms Chalmers.Prop2DarkCopyResolution.coherence_clause_allows_unnoticed_gap_without_law
#print axioms Chalmers.Prop2DarkCopyResolution.coherence_law_forces_noticed_shift_when_active
