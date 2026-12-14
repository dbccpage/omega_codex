import Aleph

/-!
# AlephSynthesis — the descent obstruction calculus and its additive dual

AuthorityEffect: None.

Pinned source revision: `44c8016b6aeeeac6b95c7d5e09e56a1899dc4950`
(`dbccpage/omega_codex`, branch `chatgpt/big-thing-fu-roundtrip`).
The vendored `Aleph` library of this package is the Init-only core subset
of that revision; every bridge below is proved against those owners.

## What this file establishes

The corpus repeatedly instantiates one demand-side theorem, here called
the **descent obstruction calculus (DOC)**:

  `Factors pi need ↔ (∀ a b, pi a = pi b → need a = need b)`

with its witnessed contrapositive `O pi need a b := pi a = pi b ∧
need a ≠ need b`, its canonical repair `Joint pi need`, and its order
`Refines`. Part 1 isolates that interface and proves that the whole
demand-side calculus is a function of the kernel relation alone
(`factors_congr_kernel`, `kernelPattern_eq_iff`).

The corpus also repeatedly instantiates the *dual*, source-side problem:
lifting a point through a difference report (`IsExact g := ∃ f, d0 f = g`),
whose criterion is not fiber constancy but the vanishing of a cokernel
detector (`exact_iff_period_zero`). Part 3 gives the minimal interface for
this additive layer (an observer `(X, delta, zero)` with equivalence laws)
and the two round-trip constructions L (report → observer) and U
(observer → class report). Parts 3–5 prove that the two layers are
genuinely different:

* `UL_factors` — U ∘ L preserves every decoding problem.
* `LU_not_injective`, `LU_same_decode` — L ∘ U forgets the difference
  arithmetic while preserving every decoding problem.
* `ir1_does_not_determine_ir2` — the separating witness: `d0` and
  `d0twice` have the same kernel relation (identical demand-side content)
  while a cochain lifts through one and not through the other.

Part 5 records the left-side kernel ambiguity and the anchor that kills
it. Part 6 proves bridges to the vendored Aleph owners. Part 7 is the
generator dichotomy: free elimination or paid witness.

No `sorry`, no custom axioms. The axiom footprint of every principal
result is printed at the end.
-/

namespace AlephSynthesis

open Aleph.Report Aleph.Obstruction Aleph.Refinement Aleph.CyclePeriod

universe u v w z

/-! ## Part 1 — The descent obstruction calculus (IR-1) -/

/-- Fiber constancy of a demand on a report. -/
def FiberConstant {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) : Prop :=
  ∀ a b, pi a = pi b → need a = need b

/-- A decoder exists only if the demand is fiber constant. No hypothesis
is needed for this direction. -/
theorem fiberConstant_of_factors {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q} (h : Factors pi need) : FiberConstant pi need := by
  obtain ⟨d, hd⟩ := h
  intro a b hab
  exact (hd a).symm.trans ((congrArg d hab).trans (hd b))

/-- Fiber constancy gives a decoder once a default answer exists for
unrealized reports. This is the classical direction; the empty-demand
counterexample (no decoder `Unit → Empty`) is owned by
`Aleph.Discovery.FiberDescent.fiberConstant_not_factors_empty_demand`. -/
theorem factors_of_fiberConstant {X : Type u} {R : Type v} {Q : Type w} [Nonempty Q]
    {pi : X → R} {need : X → Q} (h : FiberConstant pi need) : Factors pi need := by
  classical
  refine ⟨fun r => if hr : ∃ a, pi a = r then need (Classical.choose hr)
    else Classical.choice inferInstance, ?_⟩
  intro a
  have hr : ∃ b, pi b = pi a := ⟨a, rfl⟩
  simp only [dif_pos hr]
  exact h _ a (Classical.choose_spec hr)

/-- The descent theorem: decoding is fiber constancy. Statement-level
content of `Aleph.Obstruction.realized_fiber_decode_iff` and of
`Aleph.Discovery.FiberDescent.factors_iff_fiberConstant` (owner). -/
theorem factors_iff_fiberConstant {X : Type u} {R : Type v} {Q : Type w} [Nonempty Q]
    (pi : X → R) (need : X → Q) : Factors pi need ↔ FiberConstant pi need :=
  ⟨fiberConstant_of_factors, factors_of_fiberConstant⟩

/-- Absence of an obstruction pair is exactly fiber constancy.
Constructive. Owner: `Aleph.Discovery.FiberDescent.no_obstruction_iff_fiberConstant`. -/
theorem no_O_iff_fiberConstant {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) :
    (∀ a b, ¬ O pi need a b) ↔ FiberConstant pi need := by
  constructor
  · intro h a b hab
    by_cases hn : need a = need b
    · exact hn
    · exact absurd ⟨hab, hn⟩ (h a b)
  · intro h a b hO
    exact hO.2 (h a b hO.1)

/-- The kernel relation of a report. -/
def KernelRel {X : Type u} {R : Type v} (pi : X → R) : X → X → Prop :=
  fun a b => pi a = pi b

/-- The kernel pattern of a report: which pairs read equal. -/
def kernelPattern {X : Type u} {R : Type v} [DecidableEq R] (pi : X → R) :
    X → X → Bool :=
  fun a b => decide (pi a = pi b)

/-- Completeness of the kernel pattern: the pattern is a normal form for
the demand-side content of a report — it determines, and is determined
by, the kernel relation. The compressed label-word normal form is owned
by `Aleph.FiniteReport.canonicalLabels_eq_iff` (not vendored here). -/
theorem kernelPattern_eq_iff {X : Type u} {R : Type v} [DecidableEq R] (pi pi' : X → R) :
    kernelPattern pi = kernelPattern pi' ↔
      ∀ a b : X, (pi a = pi b ↔ pi' a = pi' b) := by
  constructor
  · intro h a b
    have hb : (kernelPattern pi) a b = (kernelPattern pi') a b :=
      congrFun (congrFun h a) b
    dsimp only [kernelPattern] at hb
    by_cases hp : pi a = pi b
    · rw [decide_eq_true hp] at hb
      exact ⟨fun _ => of_decide_eq_true hb.symm, fun _ => hp⟩
    · have hf : decide (pi a = pi b) = false := by simp [hp]
      rw [hf] at hb
      have hp' : ¬ (pi' a = pi' b) := by
        intro hc
        rw [decide_eq_true hc] at hb
        exact Bool.noConfusion hb
      exact ⟨fun hc => absurd hc hp, fun hc => absurd hc hp'⟩
  · intro h
    funext a b
    dsimp only [kernelPattern]
    by_cases hp : pi a = pi b
    · rw [decide_eq_true hp, decide_eq_true ((h a b).mp hp)]
    · have hp' : ¬ (pi' a = pi' b) := fun hc => hp ((h a b).mpr hc)
      have h1 : decide (pi a = pi b) = false := by simp [hp]
      have h2 : decide (pi' a = pi' b) = false := by simp [hp']
      rw [h1, h2]

/-- The demand-side calculus is a function of the kernel relation alone:
kernel-equivalent reports pose the same decoding problems. -/
theorem factors_congr_kernel {X : Type u} {R : Type v} {R' : Type z} {Q : Type w} [Nonempty Q]
    (need : X → Q) {pi : X → R} {pi' : X → R'}
    (h : ∀ a b, pi a = pi b ↔ pi' a = pi' b) :
    Factors pi need ↔ Factors pi' need := by
  constructor
  · intro hf
    exact factors_of_fiberConstant
      (fun a b hab => fiberConstant_of_factors hf a b ((h a b).mpr hab))
  · intro hf
    exact factors_of_fiberConstant
      (fun a b hab => fiberConstant_of_factors hf a b ((h a b).mp hab))

/-! ### The refinement order -/

/-- `Refines p q`: `p` distinguishes at least everything `q` does. -/
def Refines {X : Type u} {R : Type v} {S : Type w} (p : X → R) (q : X → S) : Prop :=
  ∀ a b, p a = p b → q a = q b

/-- Postprocessing a report coarsens it. -/
theorem postprocess_coarsens {X : Type u} {R : Type v} {S : Type w}
    (pi : X → R) (g : R → S) : Refines pi (fun x => g (pi x)) :=
  fun _ _ h => congrArg g h

/-- Obstruction persists under coarsening. -/
theorem obstruction_persists_coarsening {X : Type u} {R : Type v} {S : Type w} {Q : Type z}
    {p : X → R} {q : X → S} {need : X → Q}
    (h : Refines p q) {a b : X} (ho : O p need a b) : O q need a b :=
  ⟨h a b ho.1, ho.2⟩

/-- The canonical repair: pairing the report with the demand always
decodes the demand. Owner: `Aleph.Refinement.joint_adequate`. -/
theorem joint_repair {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) : Factors (Joint pi need) need :=
  (joint_adequate pi need).2

/-- The joint report is the coarsest common refinement: every report that
refines both components refines the joint. -/
theorem joint_coarsest {X : Type u} {R : Type v} {S : Type w} {T : Type z}
    (p : X → R) (q : X → S) (r : X → T)
    (hp : Refines r p) (hq : Refines r q) : Refines r (Joint p q) :=
  fun a b h => (joint_eq_iff p q a b).mpr ⟨hp a b h, hq a b h⟩

/-! ## Part 3 — IR-2: the additive difference layer -/

/-- A difference observer: differences with a zero predicate and the three
laws making the zero relation an equivalence. Minimal Init-only interface;
corpus owner of the general form: `DiffObs` in
`Aleph.«1.2.0.0.8.ObsDescent»` (not vendored here). -/
structure Observer (X : Type u) (A : Type v) where
  delta : X → X → A
  zero : A → Prop
  refl : ∀ x, zero (delta x x)
  symm : ∀ a b, zero (delta a b) → zero (delta b a)
  trans : ∀ a b c, zero (delta a b) → zero (delta b c) → zero (delta a c)

/-- The zero relation of an observer. -/
def Observer.ZeroRel {X : Type u} {A : Type v} (obs : Observer X A) :
    X → X → Prop :=
  fun a b => obs.zero (obs.delta a b)

/-- The setoid induced by an observer. -/
def Observer.zeroSetoid {X : Type u} {A : Type v} (obs : Observer X A) : Setoid X where
  r := obs.ZeroRel
  iseqv := {
    refl := fun x => obs.refl x
    symm := fun {_ _} h => obs.symm _ _ h
    trans := fun {_ _ _} h1 h2 => obs.trans _ _ _ h1 h2
  }

/-- U: the class report of an observer. -/
def Observer.classReport {X : Type u} {A : Type v} (obs : Observer X A) :
    X → Quotient (Observer.zeroSetoid obs) :=
  fun x => Quotient.mk (Observer.zeroSetoid obs) x

/-- Descent through the class report is constancy on zero classes — the
observer form of the descent theorem. Owner of the general statement:
`Aleph.QuotientDescent.factors_iff_class_constant`. -/
theorem Observer.classReport_decode_iff {X : Type u} {A : Type v} {Q : Type w}
    (obs : Observer X A) (need : X → Q) :
    Factors obs.classReport need ↔ ∀ a b, obs.ZeroRel a b → need a = need b := by
  constructor
  · rintro ⟨d, hd⟩ a b hab
    have hq : obs.classReport a = obs.classReport b := Quotient.sound hab
    exact (hd a).symm.trans ((congrArg d hq).trans (hd b))
  · intro h
    exact ⟨Quotient.lift need (fun a b hab => h a b hab), fun a => rfl⟩

/-- L: every report induces an observer (pair differences, equality zero). -/
def Observer.ofReport {X : Type u} {R : Type v} (pi : X → R) : Observer X (R × R) where
  delta := fun a b => (pi a, pi b)
  zero := fun p => p.1 = p.2
  refl := fun _ => rfl
  symm := fun _ _ h => h.symm
  trans := fun _ _ _ h1 h2 => h1.trans h2

theorem Observer.ofReport_zeroRel {X : Type u} {R : Type v} (pi : X → R) (a b : X) :
    (Observer.ofReport pi).ZeroRel a b ↔ pi a = pi b := Iff.rfl

/-- U ∘ L preserves the kernel: decoding through a report and decoding
through the class report of its induced observer are the same problem. -/
theorem UL_factors {X : Type u} {R : Type v} {Q : Type w} [Nonempty Q]
    (pi : X → R) (need : X → Q) :
    Factors pi need ↔ Factors (Observer.ofReport pi).classReport need := by
  constructor
  · intro h
    refine (Observer.classReport_decode_iff _ need).mpr ?_
    intro a b hab
    exact fiberConstant_of_factors h a b ((Observer.ofReport_zeroRel pi a b).mp hab)
  · intro h
    refine factors_of_fiberConstant ?_
    intro a b hab
    exact (Observer.classReport_decode_iff _ need).mp h a b
      ((Observer.ofReport_zeroRel pi a b).mpr hab)

/-- Observers with the same zero relation pose the same decoding problems:
L ∘ U preserves the class-report problem while forgetting the difference
arithmetic. -/
theorem LU_same_decode {X : Type u} {A : Type v} {Q : Type w}
    (obs obs' : Observer X A) (h : ∀ a b, obs.ZeroRel a b ↔ obs'.ZeroRel a b)
    (need : X → Q) :
    Factors obs.classReport need ↔ Factors obs'.classReport need := by
  rw [Observer.classReport_decode_iff, Observer.classReport_decode_iff]
  constructor
  · intro hc a b hab
    exact hc a b ((h a b).mpr hab)
  · intro hc a b hab
    exact hc a b ((h a b).mp hab)

/-- The unit rescaling witness: doubling the differences. -/
def obsId : Observer Bool Int where
  delta := fun a b => if a = b then (0 : Int) else 1
  zero := fun z => z = 0
  refl := fun _ => by simp
  symm := fun a b h => by
    by_cases hab : a = b
    · simp [hab]
    · simp only [if_neg hab] at h
      omega
  trans := fun a b c h1 h2 => by
    by_cases hab : a = b
    · have hbc : b = c := by
        by_cases hbc : b = c
        · exact hbc
        · simp only [if_neg hbc] at h2
          omega
      simp [hab, hbc]
    · simp only [if_neg hab] at h1
      omega

/-- Doubling the differences of `obsId`. -/
def obsDouble : Observer Bool Int where
  delta := fun a b => 2 * (if a = b then (0 : Int) else 1)
  zero := fun z => z = 0
  refl := fun _ => by simp
  symm := fun a b h => by
    by_cases hab : a = b
    · simp [hab]
    · simp only [if_neg hab] at h
      omega
  trans := fun a b c h1 h2 => by
    by_cases hab : a = b
    · have hbc : b = c := by
        by_cases hbc : b = c
        · exact hbc
        · simp only [if_neg hbc] at h2
          omega
      simp [hab, hbc]
    · simp only [if_neg hab] at h1
      omega

theorem obsId_obsDouble_same_ZeroRel :
    ∀ a b : Bool, obsId.ZeroRel a b ↔ obsDouble.ZeroRel a b := by
  intro a b
  by_cases hab : a = b
  · constructor <;> intro _ <;> simp [Observer.ZeroRel, obsId, obsDouble, hab]
  · constructor
    · intro h
      simp only [Observer.ZeroRel, obsId, if_neg hab] at h
      omega
    · intro h
      simp only [Observer.ZeroRel, obsDouble, if_neg hab] at h
      omega

/-- L ∘ U is not injective: two observers with the same zero relation
(the same class report problem) and different difference arithmetic. -/
theorem LU_not_injective :
    ∃ obs obs' : Observer Bool Int,
      (∀ a b, obs.ZeroRel a b ↔ obs'.ZeroRel a b) ∧ obs.delta ≠ obs'.delta := by
  refine ⟨obsId, obsDouble, obsId_obsDouble_same_ZeroRel, ?_⟩
  intro h
  have h2 := congrFun (congrFun h false) true
  simp [obsId, obsDouble] at h2

/-! ## Part 4 — The separating witness: IR-1 does not determine IR-2 -/

open Aleph.CyclePeriod

/-- Doubling the difference report of the three-edge cycle. -/
def d0twice (f : C0) : C1 := fun e => 2 * (d0 f e)

/-- `d0` and `d0twice` have the same kernel relation: they identify the
same pairs of potentials. -/
theorem d0_d0twice_same_kernel (f g : C0) :
    d0 f = d0 g ↔ d0twice f = d0twice g := by
  constructor
  · intro h
    funext e
    have he := congrFun h e
    dsimp only [d0twice]
    rw [he]
  · intro h
    funext e
    have he := congrFun h e
    dsimp only [d0twice] at he
    have : d0 f e = d0 g e := by omega
    exact this

/-- Consequently the two reports pose exactly the same demand-side
problems: the DOC cannot tell them apart. -/
theorem d0_d0twice_same_demand_content (need : C0 → Int) :
    Factors d0 need ↔ Factors d0twice need :=
  factors_congr_kernel need d0_d0twice_same_kernel

/-- The witness cochain: differences of the identity potential. -/
def liftF : C0 := fun v => (v.val : Int)

def witnessG : C1 := d0 liftF

theorem witnessG_lifts_through_d0 : ∃ f : C0, d0 f = witnessG :=
  ⟨liftF, rfl⟩

theorem witnessG_not_through_d0twice : ¬ ∃ f : C0, d0twice f = witnessG := by
  rintro ⟨f, hf⟩
  have h0 := congrFun hf ⟨0, by decide⟩
  dsimp only [d0twice, witnessG, d0, liftF, tgt, src] at h0
  omega

/-- **The separating witness.** Two reports with the same kernel relation
— hence the same decoding problems for every demand — but divergent
point-lifting: a cochain lifts through `d0` and not through `d0twice`.
The demand-side calculus (IR-1) does not determine the additive layer
(IR-2). -/
theorem ir1_does_not_determine_ir2 :
    (∀ need : C0 → Int, Factors d0 need ↔ Factors d0twice need) ∧
      (∃ g : C1, (∃ f : C0, d0 f = g) ∧ ¬ ∃ f : C0, d0twice f = g) :=
  ⟨d0_d0twice_same_demand_content,
    ⟨witnessG, witnessG_lifts_through_d0, witnessG_not_through_d0twice⟩⟩

/-- The exactness criterion is the source-side (IR-2) lifting criterion:
point-lifting through the difference report is detected by the cokernel
functional `period`. -/
theorem lifts_iff_period_zero (g : C1) : (∃ f : C0, d0 f = g) ↔ period g = 0 :=
  exact_iff_period_zero g

/-! ## Part 5 — The left-side kernel ambiguity and the anchor -/

/-- Potentials with equal differences differ by a constant. -/
theorem d0_eq_iff_const_shift (f g : C0) :
    d0 f = d0 g ↔ ∃ c : Int, ∀ v : Fin 3, f v = g v + c := by
  constructor
  · intro h
    refine ⟨f ⟨0, by decide⟩ - g ⟨0, by decide⟩, ?_⟩
    intro v
    have h0 := congrFun h ⟨0, by decide⟩
    have h1 := congrFun h ⟨1, by decide⟩
    have h2 := congrFun h ⟨2, by decide⟩
    dsimp only [d0, src, tgt] at h0 h1 h2
    match v with
    | ⟨0, _⟩ => omega
    | ⟨1, _⟩ => omega
    | ⟨2, _⟩ => omega
  · rintro ⟨c, hc⟩
    funext e
    have ht := hc (tgt e)
    have hs := hc (src e)
    dsimp only [d0]
    rw [ht, hs]
    omega

/-- Without an anchor, potentials are not unique. -/
theorem unanchored_nonunique :
    ∃ f g : C0, d0 f = d0 g ∧ f ≠ g := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_⟩
  · funext e
    simp [d0]
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    exact absurd h0 (by decide)

/-- The anchor kills the ambiguity: equal differences and equal anchor
value force equal potentials. -/
theorem anchor_unique (f g : C0) (hd : d0 f = d0 g)
    (h0 : f ⟨0, by decide⟩ = g ⟨0, by decide⟩) : f = g := by
  obtain ⟨c, hc⟩ := (d0_eq_iff_const_shift f g).mp hd
  have hc0 := hc ⟨0, by decide⟩
  have hcz : c = 0 := by omega
  subst hcz
  funext v
  have hcv := hc v
  omega

/-! ## Part 6 — Bridges to the vendored Aleph owners -/

/-- The authorization-incompleteness core is the DOC at `Bool`: a
splitting fiber is an `O` pair and blocks every report-only authorizer,
which is a decoder. -/
theorem auth_incompleteness_is_DOC {P R : Type}
    (report : P → R) (valid : P → Bool) (a b : P) (h : O report valid a b) :
    ¬ ∃ authorize : R → Bool,
      AuthorizationIncompleteness.FactorsThrough report valid authorize :=
  O_blocks_factors report valid h

/-- Their adequacy is fiber constancy, definitionally. -/
theorem auth_adequate_is_fiberConstant {P R : Type} (report : P → R) (valid : P → Bool) :
    AuthorizationIncompleteness.Adequate report valid ↔ FiberConstant report valid :=
  Iff.rfl

/-- `ReportCapacity.Resolves` is fiber constancy of the stage report. -/
theorem resolves_is_fiberConstant {X Y : Type} (need : X → Y)
    (S : Aleph.ReportCapacity.Stage X) :
    Aleph.ReportCapacity.Resolves need S ↔ FiberConstant S.rep need :=
  Iff.rfl

/-- The capacity obstruction structure is the `O` pair. -/
theorem capacity_obstruction_is_O {X P Y : Type}
    (T : Aleph.ReportCapacity.ReportTask X P Y)
    (o : Aleph.ReportCapacity.Obstruction T) : O T.rep T.need o.x o.y :=
  ⟨o.sameRep, o.diffNeed⟩

/-- The pigeonhole counting obstruction at capacity `n` on `n + 1` cases
is an `ExistsPair` witness for the stage report. -/
theorem ch03_counting_gives_O {n : Nat}
    (S : Aleph.ReportCapacity.Stage.{0, 0} (Fin (n + 1)))
    (hCnt : S.glyphCount = n) (hCap : Aleph.ReportCapacity.HasCapacity id S) :
    ExistsPair S.rep (id : Fin (n + 1) → Fin (n + 1)) := by
  obtain ⟨⟨obs, _⟩, _, _⟩ :=
    Aleph.ReportCapacity.ch03_counting_obstruction_at_stage S hCnt hCap
  exact ⟨obs.x, obs.y, obs.sameRep, obs.diffNeed⟩

/-- The teaching interface's equality obstruction is `O`. -/
theorem teaching_obstruction_is_O {A X : Type} (report need : A → X) (a b : A) :
    Aleph.Teaching.obstruction (Aleph.Teaching.equalityInterface report need) a b ↔
      O report need a b :=
  Aleph.Teaching.equality_obstruction_iff_O report need a b

/-- Quotient well-definedness of the pushed need-apartness is the absence
of an obstruction pair. -/
theorem quotient_welldefined_iff_no_O {H : Type u} {R : Type v} {A : Type w}
    (report : H → R) (need : H → A) :
    Aleph.Relation.Irrefl (Aleph.Push (Aleph.NeedApart need) report) ↔
      ∀ a b, ¬ O report need a b :=
  Aleph.push_irrefl_iff_no_collision report need

/-- A Woland depth certificate stores an `O` pair. -/
theorem woland_depthCert_is_O {X : Type u} {R : Type v} {Q : Type w}
    (c : Aleph.Woland.DepthCert X R Q) : O c.base.report c.need c.a c.b :=
  c.obstructs

/-! ## Part 7 — The generator dichotomy -/

/-- For any report and demand: either the demand already decodes through
the report (free elimination), or an obstruction pair exists (a paid
witness must be supplied). The priced form of this dichotomy — the
`EvolutionStep.eliminate` / `minimalLift` / `stuck` trichotomy of
`Aleph.ReportCapacity` — is the generator discipline of the corpus. -/
theorem free_or_paid {X : Type u} {R : Type v} {Q : Type w} [Nonempty Q]
    (pi : X → R) (need : X → Q) :
    Factors pi need ∨ ExistsPair pi need := by
  by_cases h : Factors pi need
  · exact Or.inl h
  · right
    refine Classical.byContradiction (fun hno => ?_)
    exact h (factors_of_fiberConstant
      ((no_O_iff_fiberConstant pi need).mp (fun a b hO => hno ⟨a, b, hO⟩)))

/-! ## Axiom audit -/

#print axioms fiberConstant_of_factors
#print axioms factors_of_fiberConstant
#print axioms factors_iff_fiberConstant
#print axioms no_O_iff_fiberConstant
#print axioms kernelPattern_eq_iff
#print axioms factors_congr_kernel
#print axioms postprocess_coarsens
#print axioms obstruction_persists_coarsening
#print axioms joint_repair
#print axioms joint_coarsest
#print axioms Observer.classReport_decode_iff
#print axioms UL_factors
#print axioms LU_same_decode
#print axioms LU_not_injective
#print axioms d0_d0twice_same_kernel
#print axioms d0_d0twice_same_demand_content
#print axioms witnessG_lifts_through_d0
#print axioms witnessG_not_through_d0twice
#print axioms ir1_does_not_determine_ir2
#print axioms lifts_iff_period_zero
#print axioms d0_eq_iff_const_shift
#print axioms unanchored_nonunique
#print axioms anchor_unique
#print axioms auth_incompleteness_is_DOC
#print axioms auth_adequate_is_fiberConstant
#print axioms resolves_is_fiberConstant
#print axioms capacity_obstruction_is_O
#print axioms ch03_counting_gives_O
#print axioms teaching_obstruction_is_O
#print axioms quotient_welldefined_iff_no_O
#print axioms woland_depthCert_is_O
#print axioms free_or_paid

end AlephSynthesis
