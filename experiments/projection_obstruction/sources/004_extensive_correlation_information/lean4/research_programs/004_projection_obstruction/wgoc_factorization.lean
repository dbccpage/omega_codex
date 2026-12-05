/-
  WGOC packet — Setting AF: claim factorization and local representational
  admissibility; plus the W2c amplification instance.

  Packet: WGOC-20260730. Frozen statements:
  research/proof_packets/wgoc_witness_observer_convergence/001_frozen_formal_statements.md

  Contents (frozen labels):
    AFa  `stable_iff_factors`, `factor_unique`
                                  — B_I ⊆ ker f ⟺ f factors through Q_I,
                                    uniquely.
    AFb  `not_stable_iff_witness` — failure produces a NATIVE witness
                                    (q_I x = q_I y ∧ f x ≠ f y).
    AFc  `stable_comp`            — admissibility survives post-processing.
    W2c  `Amp3.*`                 — contextual amplification is strict at a
                                    concrete instance: probes agree NOW, one
                                    context word later they do not, and the
                                    observer separates the states.

  ────────────────────────────────────────────────────────────────────────
  FENCE (load-bearing; repeated in the ledger and the paper proof).

  `StableClaim` is the STRUCTURAL KERNEL of authority, not authority. It says
  exactly one thing: the claim is well-defined on the observer's states.

  Full GTLA / CODA-FDA authority additionally requires provenance, evidence
  ceilings, declared scope, domain adapters, promotion rules and an `IsAuth`
  guard. Those live in `001_gt001_gtfda_authority_core.lean`
  (`Authority`, `IsAuth`, `authority_non_construction`,
  `authority_non_generation`, `failed_guard_non_creation`) and are NEITHER
  imported NOR modified NOR discharged here. Nothing below promotes anything.

  What IS established: authority's structural kernel is a DEPENDENT PROPERTY
  of a proposed map relative to a declared observer — not a primitive
  ontological substance sitting alongside Primitive Difference or Structure.
  The dependency order mechanized by the packet is

    typed difference → contextual closure → observer quotient
                    → claim factorization → local admissibility

  and that order is DEFINITIONAL, not a genesis story: nothing here explains
  why a carrier, a probe family, or a context monoid exists.
  ────────────────────────────────────────────────────────────────────────

  AuthorityEffect: None.
-/
import «004_wgoc_nogo»

namespace WGOC

open PCC

universe u v w uI y z

variable {C : Type u} {X : Type v} {I : Type uI} {O : I → Type w}

/-! ## AF — claim factorization -/

/-- A proposed claim `f : X → Y` is *stable for the observer* when the
observer's own congruence already implies agreement of `f`: no two states the
observer cannot tell apart receive different claim values. -/
def StableClaim (M : MAction C X) (d : (i : I) → X → O i) {Y : Type y}
    (f : X → Y) : Prop :=
  Sub (bI M d) (kerF f)

/-- The canonical factorization of a stable claim through the observer. -/
def claimBar (M : MAction C X) (d : (i : I) → X → O i) {Y : Type y}
    {f : X → Y} (hf : StableClaim M d f) : QI M d → Y :=
  Quotient.lift f (fun x y h => hf x y (bo_sub_bI M d x y h))

@[simp] theorem claimBar_qI (M : MAction C X) (d : (i : I) → X → O i)
    {Y : Type y} {f : X → Y} (hf : StableClaim M d f) (x : X) :
    claimBar M d hf (qI M d x) = f x :=
  rfl

/-- **AFa (factorization equivalence).** A claim is stable for the observer
exactly when it factors through the observer's states. -/
theorem stable_iff_factors (M : MAction C X) (d : (i : I) → X → O i)
    {Y : Type y} (f : X → Y) :
    StableClaim M d f ↔ ∃ fbar : QI M d → Y, ∀ x, fbar (qI M d x) = f x := by
  constructor
  · intro hf
    exact ⟨claimBar M d hf, fun _ => rfl⟩
  · intro h x y hxy
    match h with
    | ⟨fbar, hbar⟩ =>
      show f x = f y
      rw [← hbar x, ← hbar y, (qI_eq_iff M d x y).mpr hxy]

/-- **AFa (uniqueness).** Any two factorizations of the same claim agree
pointwise — the factor map is unique, because the class map is surjective.
Together with `stable_iff_factors` this is the frozen `∃!` statement. -/
theorem factor_unique (M : MAction C X) (d : (i : I) → X → O i)
    {Y : Type y} {f : X → Y} (g h : QI M d → Y)
    (hg : ∀ x, g (qI M d x) = f x) (hh : ∀ x, h (qI M d x) = f x) :
    ∀ q, g q = h q := by
  intro q
  refine Quotient.inductionOn q (fun x => ?_)
  rw [hg x, hh x]

/-- **AFb (witness).** When a claim is NOT stable, the failure is exhibited by
a concrete pair: two states the observer itself identifies (`q_I x = q_I y`),
on which the claim disagrees.

READ THE VANTAGE CAREFULLY. The disagreement is read in the claim's codomain
`Y`, which is NOT part of the observer's vocabulary `(i : I) → C → O i`, and
the pair is quantified over carrier states the observer cannot tell apart —
that is the hypothesis. So detecting the failure requires a vantage able to
evaluate `f` on two carrier states. No absolute observer is claimed and none
is available; the witness is native to the *packet's* setting, not to `Q_I`'s
internal language. -/
theorem not_stable_iff_witness (M : MAction C X) (d : (i : I) → X → O i)
    {Y : Type y} (f : X → Y) :
    ¬ StableClaim M d f ↔ ∃ x y : X, qI M d x = qI M d y ∧ f x ≠ f y := by
  constructor
  · intro hns
    apply Classical.byContradiction
    intro hno
    apply hns
    intro x y hxy
    apply Classical.byContradiction
    intro hfne
    exact hno ⟨x, y, (qI_eq_iff M d x y).mpr hxy, hfne⟩
  · intro h hst
    match h with
    | ⟨x, y, hq, hne⟩ =>
      exact hne (hst x y ((qI_eq_iff M d x y).mp hq))

/-- The witness of AFb, packaged as the failing pair of a specific claim. -/
theorem witness_of_not_stable (M : MAction C X) (d : (i : I) → X → O i)
    {Y : Type y} {f : X → Y} {x y : X}
    (hq : qI M d x = qI M d y) (hne : f x ≠ f y) : ¬ StableClaim M d f :=
  (not_stable_iff_witness M d f).mpr ⟨x, y, hq, hne⟩

/-- **AFc (post-processing).** Stability is preserved by post-composition:
if the claim is well-defined on observer states, so is anything computed from
it. (The converse fails in general — a constant `g` stabilizes anything —
which is why this is stated one-directionally.) -/
theorem stable_comp (M : MAction C X) (d : (i : I) → X → O i)
    {Y : Type y} {Z : Type z} {f : X → Y} (hf : StableClaim M d f)
    (g : Y → Z) : StableClaim M d (fun x => g (f x)) :=
  fun x y hxy => congrArg g (hf x y hxy)

/-- Every probe of the admitted family is itself a stable claim: the observer
was built to make exactly these well-defined. -/
theorem probe_stable (M : MAction C X) (d : (i : I) → X → O i) (i : I) :
    StableClaim M d (d i) :=
  fun x y h => by
    have := h i M.one
    rw [M.act_one, M.act_one] at this
    exact this

/-- The contextual signature is a stable claim (it is the observer's own
coordinate system). -/
theorem sig_stable (M : MAction C X) (d : (i : I) → X → O i) :
    StableClaim M d (sig M d) :=
  fun x y h => (bI_eq_ker_sig M d x y).mp h

/-! ## W2c — contextual amplification, mechanized instance -/

namespace Amp3

open NoGo

/-- Peeling step on 3 states: `2 ↦ 1 ↦ 0 ↦ 0`, single-letter alphabet. -/
def step : Fin 3 → Unit → Fin 3 :=
  fun i _ => ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- One admitted typed probe: "am I at the absorbing state?" -/
def probe : Unit → Fin 3 → Bool :=
  fun _ i => decide (i.val = 0)

/-- The admitted context monoid: words over a one-letter alphabet acting by
execution (PCC Setting D's free monoid). -/
def M : MAction (List Unit) (Fin 3) := freeMon step

/-- **W2c (agreement now).** The admitted probe does NOT separate states 1
and 2 immediately: at the empty context both report `false`. -/
theorem agree_now : ∀ i : Unit, probe i 1 = probe i 2 := fun _ => rfl

/-- **W2c (separation later).** One context letter later they disagree:
`1` has reached the absorbing state, `2` has not. -/
theorem differ_later :
    probe () (M.act [()] 1) ≠ probe () (M.act [()] 2) := by decide

/-- **W2c (amplification).** Although every admitted probe agrees on states
`1` and `2` at the empty context, the generated observer separates them — the
difference was REVEALED by an admitted CONTEXT, not read off immediately.
("Revealed", not "manufactured": the states already differ; the context only
exposes the difference to the probe.)

This is the formal content of W2b at a concrete instance: a difference
invisible at the empty context is forced by a later one. **No count and no
rate is claimed** — one pair is separated here; see claim ledger FC6.
("now"/"later" = context-word application order, algorithmic only, never
physical time — WD-1 / PCC Track-C fence, inherited.) -/
theorem amplified : qI M probe 1 ≠ qI M probe 2 :=
  contextual_difference_separates M probe differ_later

/-- The two states really are distinct carrier elements, so `amplified` is
not vacuous. -/
theorem states_distinct : (1 : Fin 3) ≠ (2 : Fin 3) := by decide

/-- …and the observer is faithful here: the admitted probe plus the admitted
contexts jointly separate ALL three states, so `Q_I` has three classes. -/
theorem separating : JointlySeparating M probe := by
  intro x y hne
  refine ⟨(), ?_⟩
  match x, y with
  | 0, 0 => exact absurd rfl hne
  | 0, 1 => exact ⟨[], by decide⟩
  | 0, 2 => exact ⟨[], by decide⟩
  | 1, 0 => exact ⟨[], by decide⟩
  | 1, 1 => exact absurd rfl hne
  | 1, 2 => exact ⟨[()], by decide⟩
  | 2, 0 => exact ⟨[], by decide⟩
  | 2, 1 => exact ⟨[()], by decide⟩
  | 2, 2 => exact absurd rfl hne

/-- Faithfulness of the generated observer at this instance (W6b applied). -/
theorem faithful : ∀ x y : Fin 3, qI M probe x = qI M probe y → x = y :=
  (qI_injective_iff M probe).mpr separating

/-- **AFg — the degeneracy fence (BOUNDARY READING of AFa).** This observer is
faithful (`faithful`), so `B_I` is the diagonal and EVERY map out of the
carrier is trivially stable — including false, arbitrary or adversarial
claims. `StableClaim` is therefore informative ONLY where the observer
conflates states.

This is the sharpest reason `StableClaim` cannot be read as authority, as
estate admissibility, or as a promotion gate: on a faithful observer it admits
everything. See `UnstableClaim` below for the opposite extreme, and claim
ledger row WGOC-AFg. -/
theorem every_claim_stable {Y : Type y} (f : Fin 3 → Y) :
    StableClaim M probe f :=
  fun x y h => congrArg f (faithful x y ((qI_eq_iff M probe x y).mpr h))

end Amp3

/-! ## Round 4 — AFg as a theorem (W1a) and structural non-properties (W1c) -/

/-- **AFg (general, mechanical).** Stability is total exactly when the
observer is faithful.

Honest universe form: the left-hand quantifier ranges over codomains in the
**same universe as the carrier** (`Type v`), so the identity map `X → X` is
an admissible test claim for the → direction. The ← direction in fact holds
for every universe (see `stable_of_faithful` below); the iff packages the
sharp equivalence at universe `v`.

This is the AFg fence as a theorem rather than a docstring: a faithful
observer makes every claim "stable", so total stability is not a promotion
gate. -/
theorem stable_total_iff_faithful (M : MAction C X) (d : (i : I) → X → O i) :
    (∀ {Y : Type v} (f : X → Y), StableClaim M d f)
      ↔ (∀ x y : X, qI M d x = qI M d y → x = y) := by
  constructor
  · intro htot x y hq
    exact htot (fun z : X => z) x y ((qI_eq_iff M d x y).mp hq)
  · intro hfaith Y f x y hxy
    exact congrArg f (hfaith x y ((qI_eq_iff M d x y).mpr hxy))

/-- The easy half of AFg at an arbitrary codomain universe: faithfulness of
`q_I` makes every map out of the carrier stable. -/
theorem stable_of_faithful (M : MAction C X) (d : (i : I) → X → O i)
    (hfaith : ∀ x y : X, qI M d x = qI M d y → x = y)
    {Y : Type y} (f : X → Y) : StableClaim M d f :=
  fun x y hxy => congrArg f (hfaith x y ((qI_eq_iff M d x y).mpr hxy))

/-! ### A claim that genuinely fails to factor -/

namespace UnstableClaim

open NoGo

/-- On the NoGo carrier with the trivial action and the single typed probe
`pi1`, the observer identifies states `0` and `2`. -/
theorem observer_identifies : qI trivM typedFamily 0 = qI trivM typedFamily 2 :=
  (qI_eq_iff trivM typedFamily 0 2).mpr (fun _ _ => rfl)

/-- A claim that tries to distinguish them. -/
def f : Fin 3 → Bool := fun x => decide (x.val = 0)

/-- **AFb (instance).** `f` is not stable for this observer, and the witness
is native: the observer identifies `0` and `2`, while `f` separates them. -/
theorem f_not_stable : ¬ StableClaim trivM typedFamily f :=
  witness_of_not_stable trivM typedFamily observer_identifies (by decide)

/-- …so `f` admits no factorization through the observer at all. -/
theorem f_no_factor :
    ¬ ∃ fbar : QI trivM typedFamily → Bool,
        ∀ x, fbar (qI trivM typedFamily x) = f x :=
  fun h => f_not_stable ((stable_iff_factors trivM typedFamily f).mpr h)

/-- The admitted probe itself, by contrast, factors fine. -/
theorem probe_factors :
    ∃ pbar : QI trivM typedFamily → Bool,
      ∀ x, pbar (qI trivM typedFamily x) = typedFamily () x :=
  (stable_iff_factors trivM typedFamily (typedFamily ())).mp
    (probe_stable trivM typedFamily ())

end UnstableClaim

/-! ## Round 4 — W1c structural non-properties of StableClaim -/

/-- **W1c (precomposition fails).** Stability is not closed under precomposition:
there is a stable claim `f` and a reindexing `h` such that `f ∘ h` is unstable.
Instance: the NoGo typed probe is stable, but precomposed with a map that
sends the observer-identified state `2` to the distinguished state `1`. -/
theorem not_stable_under_precomp :
    ∃ (f : Fin 3 → Bool) (h : Fin 3 → Fin 3),
      StableClaim NoGo.trivM NoGo.typedFamily f ∧
        ¬ StableClaim NoGo.trivM NoGo.typedFamily (fun x => f (h x)) := by
  refine ⟨NoGo.typedFamily (), fun x => if x.val = 2 then 1 else x, ?_, ?_⟩
  · exact probe_stable NoGo.trivM NoGo.typedFamily ()
  · refine witness_of_not_stable NoGo.trivM NoGo.typedFamily
      UnstableClaim.observer_identifies ?_
    decide

/-- **W1c (observer transport fails).** Stability under one probe family does
not transfer to another: the same map can be stable for `typedFamily` and
unstable for a different declared family on the same carrier. -/
theorem not_stable_across_observers :
    ∃ (f : Fin 3 → Bool),
      StableClaim NoGo.trivM NoGo.typedFamily f ∧
        ¬ StableClaim NoGo.trivM NoGo.NGg.typedFamily2 f := by
  refine ⟨NoGo.pi1, ?_, ?_⟩
  · simpa [NoGo.typedFamily] using probe_stable NoGo.trivM NoGo.typedFamily ()
  · have hq : qI NoGo.trivM NoGo.NGg.typedFamily2 1 =
        qI NoGo.trivM NoGo.NGg.typedFamily2 2 := by
      apply (qI_eq_iff NoGo.trivM NoGo.NGg.typedFamily2 1 2).mpr
      intro i c
      cases i
      cases c
      decide
    refine witness_of_not_stable NoGo.trivM NoGo.NGg.typedFamily2 hq ?_
    decide

end WGOC
