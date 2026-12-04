/-
  WGOC packet — Setting W1: observer reconstruction, and Setting W2:
  contextual amplification.

  Packet: WGOC-20260730. Frozen statements:
  research/proof_packets/wgoc_witness_observer_convergence/001_frozen_formal_statements.md

  Contents (frozen labels):
    W1a  `qI_eq_iff`                     — kernel of the class map is B_I.
    W1b  `toIm_*`, `sigbar_*`            — Q_I ≅ im Σ_I (commuting, injective,
                                           surjective, unique such map).
    W1c  `preserves_iff_sub`,
         `bI_preserves`,
         `preserves_sub_bI`,
         `greatest_preserving_unique`,
         `bI_invariant_for_free`         — B_I is THE greatest
                                           difference-preserving equivalence.
    W1d  `observer_minimal`              — every difference-preserving
                                           observer surjects onto Q_I.
    W1e  `observer_unique_iso`           — uniqueness up to the unique
                                           commuting bijection (PCC B6
                                           instantiated through W0d).
    W2a  `immediate_difference_separates`
    W2b  `contextual_difference_separates`

  Estate anchors (cite, not rebrand):
  - The single-relation factorization machinery is owned by
    shared_kernel/primitive_difference.lean
    (`OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent`).
  - The contextual-core/greatest-congruence layer is owned by PCC-20260730
    Settings A/B (`core`, `sub_core_of_invariant`, `minimal_iso`), imported
    here, not re-proved.
  - Contextual congruence as an estate object is owned by ENC-0209
    (Primitive Axiomatics v2.6 §1.8).

  AuthorityEffect: None. `Q_I` is canonical only relative to the declared
  action `M` and the declared typed probe family `d`; no absolute canonical
  observer is claimed, and no claim is authorized by existing.
-/
import «004_wgoc_signature»
import «004_pcc_adequacy»

namespace WGOC

open PCC

universe u v w uI y z

variable {C : Type u} {X : Type v} {I : Type uI} {O : I → Type w}

/-! ## W1 — the generated observer -/

/-- The generated observer `Q_I := X / B_I`, obtained by instantiating PCC's
behavioral quotient at the immediate joint probe. By W0d its kernel is `B_I`
(theorem `qI_eq_iff` below), which is what makes this the frozen object. -/
abbrev QI (M : MAction C X) (d : (i : I) → X → O i) : Type v :=
  Qo M (jointProbe d)

/-- Class map `X → Q_I`. -/
abbrev qI (M : MAction C X) (d : (i : I) → X → O i) (x : X) : QI M d :=
  qmk M (jointProbe d) x

theorem qI_surjective (M : MAction C X) (d : (i : I) → X → O i)
    (q : QI M d) : ∃ x : X, qI M d x = q :=
  qmk_surjective M (jointProbe d) q

/-- **W1a.** Two states share an observer state exactly when no admitted
probe in any admitted context separates them. -/
theorem qI_eq_iff (M : MAction C X) (d : (i : I) → X → O i) (x y : X) :
    qI M d x = qI M d y ↔ bI M d x y := by
  constructor
  · intro h
    exact bo_sub_bI M d x y ((qo_eq_iff M (jointProbe d) x y).mp h)
  · intro h
    exact (qo_eq_iff M (jointProbe d) x y).mpr (bI_sub_bo M d x y h)

/-- The observer carries the induced `C`-action (PCC B1 instantiated). -/
def qIAction (M : MAction C X) (d : (i : I) → X → O i) :
    MAction C (QI M d) :=
  qoAction M (jointProbe d)

theorem qIAction_qI (M : MAction C X) (d : (i : I) → X → O i) (c : C)
    (x : X) : (qIAction M d).act c (qI M d x) = qI M d (M.act c x) :=
  rfl

/-! ### W1b — `Q_I ≅ im Σ_I` -/

/-- The signature descends to the observer: `Σ̄_I ∘ q_I = Σ_I`. Well-defined
because `B_I = ker Σ_I` (W0c). -/
def sigbar (M : MAction C X) (d : (i : I) → X → O i) :
    QI M d → ((i : I) → C → O i) :=
  Quotient.lift (sig M d)
    (fun x y h => (bI_eq_ker_sig M d x y).mp (bo_sub_bI M d x y h))

@[simp] theorem sigbar_qI (M : MAction C X) (d : (i : I) → X → O i) (x : X) :
    sigbar M d (qI M d x) = sig M d x :=
  rfl

/-- The descended signature is injective on observer states: distinct
observer states have distinct contextual signatures. -/
theorem sigbar_injective (M : MAction C X) (d : (i : I) → X → O i)
    (q q' : QI M d) (h : sigbar M d q = sigbar M d q') : q = q' := by
  refine Quotient.inductionOn₂ q q' (fun x y hxy => ?_) h
  exact (qI_eq_iff M d x y).mpr ((bI_eq_ker_sig M d x y).mpr hxy)

theorem sigbar_eq_iff (M : MAction C X) (d : (i : I) → X → O i)
    (q q' : QI M d) : sigbar M d q = sigbar M d q' ↔ q = q' :=
  ⟨sigbar_injective M d q q', fun h => by rw [h]⟩

/-- The image carrier of the contextual signature, as a subtype. -/
def Im (M : MAction C X) (d : (i : I) → X → O i) : Type (max uI u w) :=
  { f : (i : I) → C → O i // ∃ x : X, sig M d x = f }

/-- **W1b (map).** The canonical comparison `Q_I → im Σ_I`. -/
def toIm (M : MAction C X) (d : (i : I) → X → O i) : QI M d → Im M d :=
  fun q => ⟨sigbar M d q,
    match qI_surjective M d q with
    | ⟨x, hx⟩ => ⟨x, by rw [← hx]; rfl⟩⟩

/-- **W1b (commutation).** -/
@[simp] theorem toIm_qI (M : MAction C X) (d : (i : I) → X → O i) (x : X) :
    (toIm M d (qI M d x)).val = sig M d x :=
  rfl

/-- **W1b (injective).** -/
theorem toIm_injective (M : MAction C X) (d : (i : I) → X → O i)
    (q q' : QI M d) (h : toIm M d q = toIm M d q') : q = q' :=
  sigbar_injective M d q q' (congrArg Subtype.val h)

/-- **W1b (surjective).** -/
theorem toIm_surjective (M : MAction C X) (d : (i : I) → X → O i)
    (f : Im M d) : ∃ q : QI M d, toIm M d q = f := by
  match f with
  | ⟨g, hg⟩ =>
    match hg with
    | ⟨x, hx⟩ =>
      refine ⟨qI M d x, ?_⟩
      apply Subtype.ext
      exact hx

/-- **W1b (uniqueness).** Any comparison map commuting with the class map and
the signature agrees with `toIm`. So `Q_I ≅ im Σ_I` canonically, relative to
the declared `(M, d)`. -/
theorem toIm_unique (M : MAction C X) (d : (i : I) → X → O i)
    (g : QI M d → Im M d) (hg : ∀ x, (g (qI M d x)).val = sig M d x) :
    ∀ q, g q = toIm M d q := by
  intro q
  refine Quotient.inductionOn q (fun x => ?_)
  apply Subtype.ext
  exact hg x

/-! ### W1c — `B_I` is the greatest difference-preserving equivalence -/

/-- A relation preserves the admitted differences when it never relates two
states that some admitted probe separates in some admitted context. -/
def PreservesDifferences (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) : Prop :=
  ∀ (x y : X) (i : I) (c : C), E x y → d i (M.act c x) = d i (M.act c y)

/-- **W1c (i).** Preserving every admitted difference IS being contained in
`B_I`. Stated as an iff so neither direction can be quietly weakened. -/
theorem preserves_iff_sub (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) :
    PreservesDifferences M d E ↔ Sub E (bI M d) :=
  ⟨fun h x y hxy i c => h x y i c hxy,
   fun h x y i c hxy => h x y hxy i c⟩

/-- **W1c (ii).** `B_I` itself preserves every admitted difference. -/
theorem bI_preserves (M : MAction C X) (d : (i : I) → X → O i) :
    PreservesDifferences M d (bI M d) :=
  fun _ _ i c h => h i c

/-- **W1c (iii), greatest.** ANY difference-preserving relation is contained
in `B_I` — no equivalence hypothesis, no invariance hypothesis. -/
theorem preserves_sub_bI (M : MAction C X) (d : (i : I) → X → O i)
    {E : X → X → Prop} (h : PreservesDifferences M d E) : Sub E (bI M d) :=
  (preserves_iff_sub M d E).mp h

/-- **W1c (iv), uniqueness.** Any two greatest difference-preserving
relations are pointwise equal; with W1c (ii)+(iii), `B_I` is THE greatest
one. -/
theorem greatest_preserving_unique (M : MAction C X) (d : (i : I) → X → O i)
    {G G' : X → X → Prop}
    (hG : PreservesDifferences M d G)
    (hGmax : ∀ E, PreservesDifferences M d E → Sub E G)
    (hG' : PreservesDifferences M d G')
    (hG'max : ∀ E, PreservesDifferences M d E → Sub E G') :
    RelEq G G' :=
  fun x y => ⟨fun h => hG'max G hG x y h, fun h => hGmax G' hG' x y h⟩

/-- **W1c (iv), instance.** `B_I` satisfies the greatest-element spec, so any
relation satisfying it is pointwise equal to `B_I`. -/
theorem bI_is_greatest (M : MAction C X) (d : (i : I) → X → O i) :
    PreservesDifferences M d (bI M d) ∧
      (∀ E, PreservesDifferences M d E → Sub E (bI M d)) :=
  ⟨bI_preserves M d, fun _ h => preserves_sub_bI M d h⟩

/-- **W1c (v), invariance for free.** `PreservesDifferences` demands no
invariance, yet the greatest solution is `C`-invariant anyway — so imposing
invariance as an extra requirement selects the same observer. -/
theorem bI_invariant_for_free (M : MAction C X) (d : (i : I) → X → O i) :
    PreservesDifferences M d (bI M d) ∧ Invariant M (bI M d) :=
  ⟨bI_preserves M d, bI_invariant M d⟩

/-! ### W1d — minimality among admitted-difference-preserving observers -/

/-- **W1d.** Every observer whose own congruence preserves the admitted
differences maps ONTO `Q_I` by a unique map commuting with the class maps.
`Q_I` is therefore a quotient of every such observer: the coarsest one that
still keeps every admitted difference. -/
theorem observer_minimal {Y : Type y} (M : MAction C X)
    (d : (i : I) → X → O i) (p : X → Y) (hp : ∀ b : Y, ∃ x : X, p x = b)
    (hpres : PreservesDifferences M d (kerF p)) :
    ∃ π : Y → QI M d,
      (∀ x, π (p x) = qI M d x) ∧
      (∀ q : QI M d, ∃ b : Y, π b = q) ∧
      (∀ π' : Y → QI M d, (∀ x, π' (p x) = qI M d x) → ∀ b, π' b = π b) := by
  have hker : Sub (kerF p) (bI M d) := preserves_sub_bI M d hpres
  refine ⟨fun b => qI M d (Classical.choose (hp b)), fun x => ?_, fun q => ?_,
    fun π' hπ' b => ?_⟩
  · exact (qI_eq_iff M d _ x).mpr (hker _ _ (Classical.choose_spec (hp (p x))))
  · match qI_surjective M d q with
    | ⟨x, hx⟩ =>
      refine ⟨p x, ?_⟩
      rw [← hx]
      exact (qI_eq_iff M d _ x).mpr (hker _ _ (Classical.choose_spec (hp (p x))))
  · have hb : p (Classical.choose (hp b)) = b := Classical.choose_spec (hp b)
    rw [← hb, hπ' (Classical.choose (hp b))]
    exact (qI_eq_iff M d _ _).mpr
      ((bI_equivalence M d).symm
        (hker _ _ (Classical.choose_spec (hp (p (Classical.choose (hp b)))))))

/-- **W1d (frozen form).** The frozen statement is phrased for the quotient of
`X` by a difference-preserving EQUIVALENCE `E`, rather than for an arbitrary
surjection. This is that instance: take `Y := Quotient ⟨E, hE⟩` and
`p := Quotient.mk`, whose kernel is `E` by `Quotient.exact`/`Quotient.sound`.
Recorded separately so the frozen text has a literal carrier and is not merely
derivable-in-principle from `observer_minimal`. -/
theorem observer_minimal_setoid (M : MAction C X) (d : (i : I) → X → O i)
    {E : X → X → Prop} (hE : Equivalence E)
    (hpres : PreservesDifferences M d E) :
    ∃ π : Quotient (⟨E, hE⟩ : Setoid X) → QI M d,
      (∀ x, π (Quotient.mk ⟨E, hE⟩ x) = qI M d x) ∧
      (∀ q : QI M d, ∃ b, π b = q) ∧
      (∀ π' : Quotient (⟨E, hE⟩ : Setoid X) → QI M d,
        (∀ x, π' (Quotient.mk ⟨E, hE⟩ x) = qI M d x) → ∀ b, π' b = π b) := by
  refine observer_minimal M d (Quotient.mk ⟨E, hE⟩) Quotient.exists_rep ?_
  intro x y i c hxy
  exact hpres x y i c (Quotient.exact hxy)

/-- `Q_I` realizes the minimal spec: it is surjective and its kernel is
exactly `B_I`. -/
theorem qI_minimal (M : MAction C X) (d : (i : I) → X → O i) :
    (∀ q : QI M d, ∃ x : X, qI M d x = q) ∧
      (∀ x y, qI M d x = qI M d y ↔ bI M d x y) :=
  ⟨qI_surjective M d, qI_eq_iff M d⟩

/-! ### W1e — uniqueness up to the unique commuting bijection -/

/-- **W1e.** Two surjective representations whose kernels are exactly `B_I`
are related by a bijection commuting with the projections, unique among maps
with that commutation. Obtained by instantiating PCC B6 (`minimal_iso`) at
the joint probe through the W0d bridge — not re-proved here.

FENCE (inherited verbatim from PCC B6): this is uniqueness RELATIVE to the
declared action `M` and probe family `d`. No absolute canonical observer is
claimed. Different admitted probe families give non-isomorphic observers on
the very same system (PCC CE2). -/
theorem observer_unique_iso {Y : Type y} {Z : Type z} (M : MAction C X)
    (d : (i : I) → X → O i)
    {p₁ : X → Y} {p₂ : X → Z}
    (hp₁ : Surj p₁) (hp₂ : Surj p₂)
    (h₁ : ∀ x x', p₁ x = p₁ x' ↔ bI M d x x')
    (h₂ : ∀ x x', p₂ x = p₂ x' ↔ bI M d x x') :
    ∃ φ : Y → Z,
      (∀ x, φ (p₁ x) = p₂ x) ∧
      (∀ b b', φ b = φ b' → b = b') ∧
      (∀ z : Z, ∃ b : Y, φ b = z) ∧
      (∀ ψ : Y → Z, (∀ x, ψ (p₁ x) = p₂ x) → ∀ b, ψ b = φ b) :=
  minimal_iso M (jointProbe d) hp₁ hp₂
    (fun x x' => (h₁ x x').trans (bI_eq_bo_jointProbe M d x x'))
    (fun x x' => (h₂ x x').trans (bI_eq_bo_jointProbe M d x x'))

/-- `Q_I` is one of the representations W1e pins together: its class map is
surjective with kernel exactly `B_I`. -/
theorem qI_is_minimal_rep (M : MAction C X) (d : (i : I) → X → O i) :
    Surj (qI M d) ∧ (∀ x x', qI M d x = qI M d x' ↔ bI M d x x') :=
  ⟨qI_surjective M d, qI_eq_iff M d⟩

/-! ## W2 — contextual amplification -/

/-- **W2a.** A protected difference visible NOW forces distinct observer
states. -/
theorem immediate_difference_separates (M : MAction C X)
    (d : (i : I) → X → O i) {x y : X} {i : I} (h : d i x ≠ d i y) :
    qI M d x ≠ qI M d y := by
  intro heq
  apply h
  have := (qI_eq_iff M d x y).mp heq i M.one
  rw [M.act_one, M.act_one] at this
  exact this

/-- **W2b (amplification).** A difference that only ever shows up LATER — in
some admitted context `c` — forces distinct observer states just as much.
This is the formal content of "one protected difference can generate many
forced distinctions": the separation is caused by the context-shifted
reading, not by the immediate one. -/
theorem contextual_difference_separates (M : MAction C X)
    (d : (i : I) → X → O i) {x y : X} {i : I} {c : C}
    (h : d i (M.act c x) ≠ d i (M.act c y)) :
    qI M d x ≠ qI M d y :=
  fun heq => h ((qI_eq_iff M d x y).mp heq i c)

/-- Contrapositive packaging of W2b: agreement of observer states transports
to agreement of every probe in every context (used by the ledger's
"amplification is exactly the failure of this" reading). -/
theorem qI_eq_transports (M : MAction C X) (d : (i : I) → X → O i)
    {x y : X} (h : qI M d x = qI M d y) (i : I) (c : C) :
    d i (M.act c x) = d i (M.act c y) :=
  (qI_eq_iff M d x y).mp h i c

end WGOC
