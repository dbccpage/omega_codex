/-
  CarrierTransport — Discovery/Cogops piece 8: carrier/transport + 080 residue.

  Sources: 080_mathematics_without_a_human_container (blob
  23de391cc9c9c1451d16c837fc1e92187784293b) and
  090_carrier_relative_first_contact (blob
  a2f2cec42b21307f9a385896e4d148f0611e949e), fetched piece 8 at
  default-branch head 131ebb8b; identity with base cf80c893 versions
  NOT established (short-SHA ref unresolvable via connector) — blob
  SHAs pin what was read.  Ledger rows COG-069..081.

  Owners recovered statement-level first (OWNER_RECOVERY.md piece 8);
  owned content is cited, not rebuilt:
    * factorization iff kernel inclusion: FiberWidth.factors_iff_refines
      [Nonempty], ObserverBridge KerLE forms, empty-demand boundary.
    * joint refinement least / meet: Aleph.Refinement.joint_least,
      FiberDescent refines_joint_of_refines_both.
    * kernel join / common invariant halves: ObserverBridge
      commonInvariant_const_on_join, joinQuot_common,
      nontrivial_common_of_join_not_total, fin3 fixture.
    * obstruction transport under commuting squares + non-lifting:
      Aleph.RestrictionTransport.obstruction_iff_on_image.
    * one-carrier descent/adequacy: TransformationDescent,
      ObservationalAdequacy, FiberDescent.
    * aligned/misaligned channel fixtures + misaligned undecidability
      (Fin 3/4): ObserverBridge.
    * acceptance as separate field, accept/reject fixture, no universal
      interpretation Unit/Bool fixture: CarrierDependentInterpretation
      (WTFATA), fixture-grade.
    * Pfp Gluing/FutureFaithfulCompression (PR #1276, patch state) and
      003 SixPredicates/CoveringDescent (PR #1278, patch state) diffed:
      local-to-global / section-relative / curvature; not cross-carrier
      transport, not duplicated.  Name collisions (Refines/Descends in
      Pfp) flagged in OWNER_RECOVERY.
  Residue built here: adequacy preservation across a carrier map under
  alignment squares with surjectivity boundary and one-square/injective
  refutations; transport composition; join-quotient universal property
  assembled as an iff; general (non-fixture) lawful transport with
  kernel necessity, acceptance blocking, image-level insufficiency;
  alignment-as-data characterization of permuted channels; general
  no-universal-interpretation from disagreement; rigid-bridge
  uniqueness (080 Candidate 7, proposed in manuscript) in bare-type
  form and, after fourth-review R4-02, in structured-presentation
  form (`Presentation`/`Iso`/`Rigid`: relation + unary operation +
  distinguished predicate preservation, `Aut(A) = {id}` plus a
  structured isomorphism gives a unique one; three-element linear
  order and directed path rigid, directed cycle and cyclic
  successor non-rigid, distinguished-zero successor rigid, with
  finite `Fin 3` successor analogues labelled as such and the
  infinite `(ℤ, S)` / `(ℤ, S, 0)` versions proved on `Int`);
  general
  input-insufficiency of kernel inclusion from one side / misaligned
  reports (080 Candidate 5 generalized off Fin 3).

  Alignment is priced as a Term: the two commuting squares
  (report and demand) plus surjectivity are supplied structure, not
  derived from the carrier map.  Manuscript prose lawful transport has
  5 components (syntactic/operational/dimensional/verification/
  semantic); the mechanized form here and in WTFATA is map +
  preserves_interp/op/accept only — syntactic, dimensional/gauge
  components are unmechanized Terms.  Candidate 11 image-level
  criterion is refuted (manuscript fixture, restated generally);
  corrected global-extension criterion remains open.  Candidate 6
  convergence <= |S|-1 is finite-exhaustive in controls only, kernel
  form open.  AuthorityEffect: None.  Init-only, no Mathlib.
-/

namespace Aleph.Discovery.Cogops.CarrierTransport

/-- Kernel inclusion `ker f ⊆ ker g` (owner vocabulary: ObserverBridge
    `KerLE`, FiberDescent `Refines`; restated fenced, standalone). -/
def KerLE {S A B : Type} (f : S → A) (g : S → B) : Prop :=
  ∀ x y, f x = f y → g x = g y

/-- Adequacy: demand constant on report fibres (owned fibre form). -/
def Adequate {S R Q : Type} (report : S → R) (demand : S → Q) : Prop :=
  KerLE report demand

/-! ## Adequacy across a carrier map: alignment squares are the price -/

/-- **Aligned transport preserves adequacy, given surjectivity.**
    Alignment Term: both squares commute along `e` and `e` is
    surjective.  Obstruction-pair transport under the same squares is
    owned (`RestrictionTransport.obstruction_iff_on_image`, no
    surjectivity needed pair-level); adequacy is a whole-carrier
    property, so points outside the image are exactly the extra price. -/
theorem adequate_transport_surj {S S' R Q : Type} (e : S → S')
    (report : S → R) (demand : S → Q) (report' : S' → R) (demand' : S' → Q)
    (hrep : ∀ x, report' (e x) = report x)
    (hdem : ∀ x, demand' (e x) = demand x)
    (hsurj : ∀ y, ∃ x, e x = y)
    (had : Adequate report demand) : Adequate report' demand' := by
  intro y₁ y₂ hy
  obtain ⟨x₁, rfl⟩ := hsurj y₁
  obtain ⟨x₂, rfl⟩ := hsurj y₂
  rw [hdem, hdem]
  exact had x₁ x₂ (by rw [← hrep, ← hrep]; exact hy)

/-- **Surjectivity is load-bearing.**  Both squares commute, source
    adequate, target not: the obstructed pair lives outside the image.
    Minimal: singleton source into a two-point carrier. -/
theorem adequate_transport_nonsurj_refuted :
    ∃ (e : Fin 1 → Fin 2) (report : Fin 1 → Bool) (demand : Fin 1 → Bool)
      (report' : Fin 2 → Bool) (demand' : Fin 2 → Bool),
      (∀ x, report' (e x) = report x) ∧ (∀ x, demand' (e x) = demand x) ∧
      Adequate report demand ∧ ¬ Adequate report' demand' := by
  refine ⟨fun _ => 0, fun _ => false, fun _ => false,
    fun _ => false, fun y => y = 1, ?_, ?_, ?_, ?_⟩
  · intro x; rfl
  · intro x; rfl
  · intro x y _; rfl
  · intro h
    have := h 0 1 rfl
    simp at this

/-- **Report square alone does not transport adequacy** (demand
    changed under transport): report aligned, demand' collapses a
    distinction the report also collapses only after transport.
    Source adequate, target obstructed. -/
theorem report_square_alone_refuted :
    ∃ (report demand report' demand' : Fin 3 → Bool),
      report' = report ∧ Adequate report demand ∧ ¬ Adequate report' demand' := by
  refine ⟨fun x => decide (x = 2), fun x => decide (x = 2),
    fun x => decide (x = 2), fun x => decide (x = 1), rfl, ?_, ?_⟩
  · intro x y h; exact h
  · intro h
    have := h 0 1 (by decide)
    simp at this

/-- **Demand square alone does not transport adequacy** (report
    coarsened under transport): demand aligned, report' constant. -/
theorem demand_square_alone_refuted :
    ∃ (report demand report' demand' : Fin 2 → Bool),
      demand' = demand ∧ Adequate report demand ∧ ¬ Adequate report' demand' := by
  refine ⟨fun x => x = 1, fun x => x = 1, fun _ => false, fun x => x = 1,
    rfl, ?_, ?_⟩
  · intro x y h; exact h
  · intro h
    have := h 0 1 rfl
    simp at this

/-- **Injectivity of the carrier map alone transports nothing**:
    injective `e`, no alignment squares, adequacy fails at target.
    Injectivity earns "embedding" for the pair (piece 1), not
    preservation of report/demand structure. -/
theorem injective_alone_refuted :
    ∃ (e : Fin 2 → Fin 2) (report demand report' demand' : Fin 2 → Bool),
      Function.Injective e ∧ Adequate report demand ∧
      ¬ Adequate report' demand' := by
  refine ⟨id, fun x => x = 1, fun x => x = 1, fun _ => false,
    fun x => x = 1, Function.injective_id, ?_, ?_⟩
  · intro x y h; exact h
  · intro h
    have := h 0 1 rfl
    simp at this

/-- **Alignment squares compose**: two aligned carrier maps compose to
    an aligned carrier map (squares only; surjectivity composes
    separately and is not needed for the squares). -/
theorem alignment_compose {S S' S'' R Q : Type}
    (e : S → S') (e' : S' → S'')
    (report : S → R) (demand : S → Q)
    (report' : S' → R) (demand' : S' → Q)
    (report'' : S'' → R) (demand'' : S'' → Q)
    (hrep : ∀ x, report' (e x) = report x)
    (hdem : ∀ x, demand' (e x) = demand x)
    (hrep' : ∀ y, report'' (e' y) = report' y)
    (hdem' : ∀ y, demand'' (e' y) = demand' y) :
    (∀ x, report'' (e' (e x)) = report x) ∧
    (∀ x, demand'' (e' (e x)) = demand x) :=
  ⟨fun x => by rw [hrep', hrep], fun x => by rw [hdem', hdem]⟩

/-- Adequacy transports along a composite of surjective aligned maps. -/
theorem adequate_transport_compose {S S' S'' R Q : Type}
    (e : S → S') (e' : S' → S'')
    (report : S → R) (demand : S → Q)
    (report' : S' → R) (demand' : S' → Q)
    (report'' : S'' → R) (demand'' : S'' → Q)
    (hrep : ∀ x, report' (e x) = report x)
    (hdem : ∀ x, demand' (e x) = demand x)
    (hrep' : ∀ y, report'' (e' y) = report' y)
    (hdem' : ∀ y, demand'' (e' y) = demand' y)
    (hsurj : ∀ y, ∃ x, e x = y) (hsurj' : ∀ z, ∃ y, e' y = z)
    (had : Adequate report demand) : Adequate report'' demand'' :=
  adequate_transport_surj (e' ∘ e) report demand report'' demand''
    (alignment_compose e e' report demand report' demand' report'' demand''
      hrep hdem hrep' hdem').1
    (alignment_compose e e' report demand report' demand' report'' demand''
      hrep hdem hrep' hdem').2
    (fun z => by
      obtain ⟨y, hy⟩ := hsurj' z
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨x, by simp [hx, hy]⟩)
    had

/-! ## Kernel join / common invariant: universal property assembled -/

/-- Equivalence join of two kernels (owner: ObserverBridge `Join`;
    restated fenced — no refl/symm constructors, as in the owner;
    refl via `ofA rfl`, symm derivable). -/
inductive Join {S A B : Type} (QA : S → A) (QB : S → B) : S → S → Prop where
  | ofA {s t : S} : QA s = QA t → Join QA QB s t
  | ofB {s t : S} : QB s = QB t → Join QA QB s t
  | trans {s t u : S} : Join QA QB s t → Join QA QB t u → Join QA QB s u

/-- Common invariant: readout computable from either observer
    (owner: ObserverBridge `CommonInvariant`). -/
def CommonInvariant {S A B G : Type} (QA : S → A) (QB : S → B) (g : S → G) : Prop :=
  KerLE QA g ∧ KerLE QB g

theorem join_refl {S A B : Type} (QA : S → A) (QB : S → B) (s : S) :
    Join QA QB s s := Join.ofA rfl

theorem join_symm {S A B : Type} {QA : S → A} {QB : S → B} {s t : S}
    (h : Join QA QB s t) : Join QA QB t s := by
  induction h with
  | ofA h => exact Join.ofA h.symm
  | ofB h => exact Join.ofB h.symm
  | trans _ _ ih₁ ih₂ => exact Join.trans ih₂ ih₁

/-- Common invariants are constant on join classes (owner half:
    `commonInvariant_const_on_join`; proved here only as the step the
    universal property needs, statement cited to owner). -/
theorem commonInvariant_const_on_join {S A B G : Type}
    {QA : S → A} {QB : S → B} {g : S → G}
    (hg : CommonInvariant QA QB g) {s t : S} (h : Join QA QB s t) :
    g s = g t := by
  induction h with
  | ofA h => exact hg.1 _ _ h
  | ofB h => exact hg.2 _ _ h
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Join-quotient universal property (residue assembly)**: `g` is a
    common invariant iff it factors through the join quotient.
    Owners hold the two halves unjoined; the iff is the residue.
    Note the readout type `G` is fixed: no universe-polymorphic
    "exists a readout type" iff is claimed (080 §VIII.6 fence). -/
theorem commonInvariant_iff_factors_joinQuot {S A B G : Type}
    (QA : S → A) (QB : S → B) (g : S → G) :
    CommonInvariant QA QB g ↔
    ∃ h : Quot (Join QA QB) → G, ∀ s, h (Quot.mk _ s) = g s := by
  constructor
  · intro hg
    refine ⟨Quot.lift g (fun s t hst => commonInvariant_const_on_join hg hst),
      fun s => rfl⟩
  · rintro ⟨h, hh⟩
    constructor
    · intro s t hst
      rw [← hh s, ← hh t]
      congr 1
      exact Quot.sound (Join.ofA hst)
    · intro s t hst
      rw [← hh s, ← hh t]
      congr 1
      exact Quot.sound (Join.ofB hst)

/-- **Nonconstant common invariant iff join not total** (assembled;
    halves owned by ObserverBridge).  Nonconstant is stated at a
    Bool readout to keep the readout type fixed. -/
theorem exists_nonconstant_common_iff_join_not_total {S A B : Type}
    (QA : S → A) (QB : S → B) :
    (∃ g : S → Bool, CommonInvariant QA QB g ∧ ∃ s t, g s ≠ g t) ↔
    ∃ s t, ¬ Join QA QB s t := by
  constructor
  · rintro ⟨g, hg, s, t, hst⟩
    refine ⟨s, t, fun hj => hst ?_⟩
    exact commonInvariant_const_on_join hg hj
  · rintro ⟨s, t, hst⟩
    -- Bool readout: indicator of the join class of s, via Classical
    classical
    refine ⟨fun u => decide (Join QA QB s u), ⟨?_, ?_⟩, s, t, ?_⟩
    · intro x y hxy
      by_cases hx : Join QA QB s x
      · have hy : Join QA QB s y := Join.trans hx (Join.ofA hxy)
        simp [hx, hy]
      · have hy : ¬ Join QA QB s y :=
          fun hy => hx (Join.trans hy (Join.ofA hxy.symm))
        simp [hx, hy]
    · intro x y hxy
      by_cases hx : Join QA QB s x
      · have hy : Join QA QB s y := Join.trans hx (Join.ofB hxy)
        simp [hx, hy]
      · have hy : ¬ Join QA QB s y :=
          fun hy => hx (Join.trans hy (Join.ofB hxy.symm))
        simp [hx, hy]
    · simp [join_refl QA QB s, hst]

/-! ## Lawful transport at general carrier level (090 residue) -/

/-- General carrier: semantic domain, interpretation, one operation,
    acceptance predicate.  Generalizes the WTFATA fixture structure
    (Inscription := Unit there); syntactic/dimensional/gauge
    components of prose Def. 6.1 remain unmechanized Terms. -/
structure CarrierG (E : Type) where
  Sem : Type
  interp : E → Sem
  op : Sem → Sem → Sem
  accept : Sem → Prop

/-- Lawful transport: map + preserves interp/op/accept over the
    **whole** semantic domain, not only the image (Candidate 11
    correction). -/
structure LawfulTransportG {E : Type} (KH KA : CarrierG E) where
  map : KH.Sem → KA.Sem
  preserves_interp : ∀ e, map (KH.interp e) = KA.interp e
  preserves_op : ∀ x y, map (KH.op x y) = KA.op (map x) (map y)
  preserves_accept : ∀ x, KH.accept x → KA.accept (map x)

/-- Kernel inclusion is necessary for lawful transport (sender finer):
    `ker interp_H ⊆ ker interp_A`.  Sufficiency for interpretation
    alone is owned (ObserverBridge / 090 §16.3, choice or enumeration
    + DecidableEq + Inhabited); sufficiency for lawfulness is open. -/
theorem lawful_imp_kerLE {E : Type} {KH KA : CarrierG E}
    (T : LawfulTransportG KH KA) : KerLE KH.interp KA.interp := by
  intro e₁ e₂ h
  rw [← T.preserves_interp e₁, ← T.preserves_interp e₂, h]

/-- **Acceptance blocks transport at general level**: if the sender
    accepts something and the receiver accepts nothing, no lawful
    transport exists — regardless of kernel inclusion.  Generalizes
    the WTFATA accept/reject Unit fixture. -/
theorem acceptance_blocks_general {E : Type} {KH KA : CarrierG E}
    (x : KH.Sem) (hx : KH.accept x) (hKA : ∀ y, ¬ KA.accept y) :
    ¬ Nonempty (LawfulTransportG KH KA) := by
  rintro ⟨T⟩
  exact hKA _ (T.preserves_accept x hx)

/-- Same interpretation kernel, different acceptance: interpretation
    transport exists, lawful transport does not.  Acceptance is a
    separate obligation, orthogonal to kernel inclusion (090 Thm 4
    fixture generalized). -/
theorem same_kernel_acceptance_blocks :
    ∃ (KH KA : CarrierG Unit),
      KerLE KH.interp KA.interp ∧ KerLE KA.interp KH.interp ∧
      ¬ Nonempty (LawfulTransportG KH KA) := by
  refine ⟨⟨Unit, fun _ => (), fun _ _ => (), fun _ => True⟩,
    ⟨Unit, fun _ => (), fun _ _ => (), fun _ => False⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  exact acceptance_blocks_general () trivial (fun y h => h)

/-- **Image-level conditions are insufficient** (Candidate 11 refuted
    form, manuscript fixture restated): kernel inclusion, acceptance
    monotonicity on the image of `interp`, and operation
    preservation on the image of `interp` (the would-be transport
    `interp_H e ↦ interp_A e` respects `op` whenever the sender's
    operation on denoted elements lands on a denoted element) all
    hold, yet no lawful transport exists, because preservation
    quantifies over every semantic element — the sender accepts
    `true`, which no inscription denotes.  Corrected
    global-extension criterion open.  (Fourth review R4-03: the
    image-level operation-preservation antecedent is explicit here;
    it was previously absent, so the refuted criterion was weaker
    than the Candidate 11 form it names.) -/
theorem image_conditions_insufficient :
    ∃ (KH KA : CarrierG Unit),
      KerLE KH.interp KA.interp ∧
      (∀ e, KH.accept (KH.interp e) → KA.accept (KA.interp e)) ∧
      (∀ e₁ e₂ e₃, KH.op (KH.interp e₁) (KH.interp e₂) = KH.interp e₃ →
        KA.op (KA.interp e₁) (KA.interp e₂) = KA.interp e₃) ∧
      ¬ Nonempty (LawfulTransportG KH KA) := by
  refine ⟨⟨Bool, fun _ => false, fun _ _ => false, fun x => x = true⟩,
    ⟨Unit, fun _ => (), fun _ _ => (), fun _ => False⟩,
    fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro e h; cases h
  · intro e₁ e₂ e₃ _
    rfl
  · exact acceptance_blocks_general true rfl (fun y h => h)

/-! ## Alignment as data: permuted channels characterized -/

/-- **Permuted-channel characterization**: the channel `(QB, QA ∘ τ)`
    repairs `QA` iff every pair identified by `QB` and by the
    permuted `QA` is identified by `QA` itself.  Aligned case
    `τ = id` always repairs (owned fixture form); misalignment can
    fail (owned Fin 4 fixture) — "can", not "must" (080 Claim E
    wording corrected). -/
theorem permuted_channel_repairs_iff {S A B : Type}
    (QA : S → A) (QB : S → B) (τ : S → S) :
    KerLE (fun s => (QB s, QA (τ s))) QA ↔
    ∀ s t, QB s = QB t → QA (τ s) = QA (τ t) → QA s = QA t := by
  constructor
  · intro h s t hB hτ
    exact h s t (Prod.ext hB hτ)
  · intro h s t hst
    exact h s t (congrArg Prod.fst hst) (congrArg Prod.snd hst)

/-- Aligned channel always repairs (corollary; owner ObserverBridge
    `aligned_channel_repairs`). -/
theorem aligned_channel_repairs_general {S A B : Type}
    (QA : S → A) (QB : S → B) :
    KerLE (fun s => (QB s, QA s)) QA :=
  (permuted_channel_repairs_iff QA QB id).2 (fun _ _ _ hτ => hτ)

/-- Misalignment can fail: swap of `0` and `2` on Fin 3 (the carrier
    as stated; not claimed minimal) destroys repair of the
    identity report by a constant companion. -/
theorem misaligned_channel_can_fail :
    ¬ KerLE (fun s : Fin 3 => (false,
        decide ((if s = 0 then (2 : Fin 3) else if s = 2 then 0 else 1) = 2)))
      (fun s : Fin 3 => decide (s = 2)) := by
  intro h
  have := h 1 2 (by decide)
  simp at this

/-! ## No universal interpretation, general form (090 residue) -/

/-- **Carrier disagreement blocks universal interpretation**, for
    arbitrary inscription/meaning/carrier types: two carriers
    disagreeing at one inscription admit no carrier-independent `f`.
    Owned form is the Unit/Bool fixture (WTFATA); this is the general
    statement.  Does not establish any alien-communication claim. -/
theorem no_universal_interpretation_general {K E M : Type}
    (interp : K → E → M) (k₁ k₂ : K) (e : E)
    (hdis : interp k₁ e ≠ interp k₂ e) :
    ¬ ∃ f : E → M, ∀ k e', f e' = interp k e' := by
  rintro ⟨f, hf⟩
  exact hdis (by rw [← hf k₁ e, ← hf k₂ e])

/-- A supplied selection rule suffices (selection is the Term):
    choosing a carrier per inscription yields an interpretation.
    Owner fixture: WTFATA `carrier_selection_suffices`. -/
theorem selection_suffices_general {K E M : Type}
    (interp : K → E → M) (select : E → K) :
    ∃ f : E → M, ∀ e, f e = interp (select e) e :=
  ⟨fun e => interp (select e) e, fun _ => rfl⟩

/-- Case split on `Fin 3` (helper for the structured examples
    and the misaligned-reports witness below). -/
theorem fin3_cases (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by
  have h : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
  exact h s

/-! ## Candidate 7 rigid bridge (proposed in 080; proved here) -/

/-- Bare-type bijection (no structure preserved).  Retained as the
    elementary core of the rigid-bridge argument; Candidate 7's
    rigidity is about structured presentations, for which see
    `Presentation`/`Iso`/`Rigid` below (fourth review R4-02). -/
structure Bijection (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- **Rigid bridge uniqueness, bare-type form**: if `A` is rigid
    (only identity self-bijection), any two bijections `A ≃ B`
    agree pointwise.  Rigidity of `A` alone suffices; no
    hypothesis on `B`.  Candidate 7 was proposed-only in the
    manuscript.  Fence: bare-type rigidity forces `|A| ≤ 1`, so
    this lemma alone does not express Candidate 7 for structured
    presentations; `structured_iso_unique` below is that form. -/
theorem rigid_bridge_unique {A B : Type}
    (hA : ∀ f : Bijection A A, ∀ a, f.toFun a = a)
    (e₁ e₂ : Bijection A B) : ∀ a, e₁.toFun a = e₂.toFun a := by
  intro a
  have h := hA ⟨fun x => e₂.invFun (e₁.toFun x),
    fun x => e₁.invFun (e₂.toFun x),
    fun x => by rw [e₂.right_inv, e₁.left_inv],
    fun x => by rw [e₁.right_inv, e₂.left_inv]⟩ a
  have := congrArg e₂.toFun h
  rwa [e₂.right_inv] at this

/-! ### Candidate 7, structured form (fourth review R4-02)

    The bare-type lemma above does not by itself express
    Candidate 7: rigidity is a property of a structured
    presentation (a linear order, a directed graph, a successor
    structure), not of a bare carrier type, whose only
    self-bijections being the identity would force the carrier
    to have at most one element.  The structured form follows. -/

/-- A structured presentation: carrier type with a binary relation,
    a unary operation, and a distinguished predicate (unary
    relation).  Signature components not used by an example are set
    to the trivial structure (`False` relation/predicate, identity
    operation), so e.g. a linear order, a directed graph, and a
    successor structure with or without a distinguished zero are
    all presentations in one signature. -/
structure Presentation where
  carrier : Type
  rel : carrier → carrier → Prop
  op : carrier → carrier
  distinguished : carrier → Prop

/-- Isomorphism of structured presentations: a bijection preserving
    the relation and the distinguished predicate in both directions
    and commuting with the operation.  This is the Candidate 7
    notion: unlike the bare-type `Bijection` above, an `Iso` must
    preserve the structure that makes a presentation rigid or not. -/
structure Iso (A B : Presentation) where
  toFun : A.carrier → B.carrier
  invFun : B.carrier → A.carrier
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  preserves_rel : ∀ x y, B.rel (toFun x) (toFun y) ↔ A.rel x y
  preserves_op : ∀ x, B.op (toFun x) = toFun (A.op x)
  preserves_distinguished :
    ∀ x, B.distinguished (toFun x) ↔ A.distinguished x

/-- Rigidity of a structured presentation: every structured
    automorphism is the identity (pointwise).  `Aut(A) = {id}` in
    pointwise form; `structured_iso_unique` upgrades to equality
    of isomorphisms. -/
def Rigid (A : Presentation) : Prop :=
  ∀ f : Iso A A, ∀ a, f.toFun a = a

def Iso.refl (A : Presentation) : Iso A A where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  preserves_rel := fun _ _ => Iff.rfl
  preserves_op := fun _ => rfl
  preserves_distinguished := fun _ => Iff.rfl

def Iso.symm {A B : Presentation} (f : Iso A B) : Iso B A where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  preserves_rel := by
    intro x y
    constructor
    · intro h
      have h' := (f.preserves_rel (f.invFun x) (f.invFun y)).2 h
      rwa [f.right_inv, f.right_inv] at h'
    · intro h
      exact (f.preserves_rel (f.invFun x) (f.invFun y)).1
        (by rwa [f.right_inv, f.right_inv])
  preserves_op := by
    intro x
    have h := f.preserves_op (f.invFun x)
    rw [f.right_inv] at h
    calc A.op (f.invFun x) = f.invFun (f.toFun (A.op (f.invFun x))) :=
          (f.left_inv _).symm
      _ = f.invFun (B.op x) := by rw [← h]
  preserves_distinguished := by
    intro x
    constructor
    · intro h
      have h' := (f.preserves_distinguished (f.invFun x)).2 h
      rwa [f.right_inv] at h'
    · intro h
      exact (f.preserves_distinguished (f.invFun x)).1
        (by rwa [f.right_inv])

def Iso.trans {A B C : Presentation} (f : Iso A B) (g : Iso B C) :
    Iso A C where
  toFun := fun a => g.toFun (f.toFun a)
  invFun := fun c => f.invFun (g.invFun c)
  left_inv := by
    intro a
    show f.invFun (g.invFun (g.toFun (f.toFun a))) = a
    rw [g.left_inv, f.left_inv]
  right_inv := by
    intro c
    show g.toFun (f.toFun (f.invFun (g.invFun c))) = c
    rw [f.right_inv, g.right_inv]
  preserves_rel := fun x y =>
    (g.preserves_rel (f.toFun x) (f.toFun y)).trans
      (f.preserves_rel x y)
  preserves_op := by
    intro x
    show C.op (g.toFun (f.toFun x)) = g.toFun (f.toFun (A.op x))
    rw [g.preserves_op, f.preserves_op]
  preserves_distinguished := fun x =>
    (g.preserves_distinguished (f.toFun x)).trans
      (f.preserves_distinguished x)

/-- **Structured rigid bridge uniqueness** (Candidate 7, structured
    form): if `A` is rigid as a structured presentation, any two
    structured isomorphisms `A ≅ B` are equal.  Rigidity of `A`
    alone suffices; no hypothesis on `B`, and no nonemptiness
    hypothesis is needed for the pairwise statement (it is vacuous
    if no isomorphism exists). -/
theorem structured_iso_unique {A B : Presentation} (hA : Rigid A)
    (f g : Iso A B) : f = g := by
  have hto : ∀ a, f.toFun a = g.toFun a := by
    intro a
    have h := hA (f.trans g.symm) a
    simp only [Iso.trans, Iso.symm] at h
    have h2 := congrArg g.toFun h
    rwa [g.right_inv] at h2
  have hinv : ∀ b, f.invFun b = g.invFun b := by
    intro b
    have h := hto (g.invFun b)
    rw [g.right_inv] at h
    have h2 := congrArg f.invFun h
    rw [f.left_inv] at h2
    exact h2.symm
  obtain ⟨fto, finv, fl, fr, frel, fop, fdist⟩ := f
  obtain ⟨gto, ginv, gl, gr, grel, gop, gdist⟩ := g
  have h1 : fto = gto := funext hto
  have h2 : finv = ginv := funext hinv
  subst h1
  subst h2
  rfl

/-- `|Iso(A, B)| = 1` form: rigidity plus existence of one
    structured isomorphism gives an isomorphism every other
    structured isomorphism equals. -/
theorem structured_iso_unique_exists {A B : Presentation}
    (hA : Rigid A) (hne : Nonempty (Iso A B)) :
    ∃ f : Iso A B, ∀ g : Iso A B, g = f := by
  obtain ⟨f₀⟩ := hne
  exact ⟨f₀, fun g => structured_iso_unique hA g f₀⟩

theorem iso_injective {A B : Presentation} (f : Iso A B) :
    Function.Injective f.toFun := by
  intro x y h
  have h2 := congrArg f.invFun h
  rwa [f.left_inv, f.left_inv] at h2

/-! ### Structured examples: rigidity is a property of the
    presentation, not of the bare carrier.  The same `Fin 3`
    carrier is rigid as a linear order and as a directed path,
    and non-rigid as a directed cycle and as a cyclic successor
    structure; adjoining a distinguished zero to the successor
    structure makes it rigid again.  The finite successor
    examples are finite analogues of `(ℤ, S)` and `(ℤ, S, 0)`,
    labelled as such; the infinite `Int` versions are proved
    separately below and are not inferred from the finite ones. -/

/-- Three-element linear order. -/
abbrev linOrder3 : Presentation where
  carrier := Fin 3
  rel := fun x y => x ≤ y
  op := id
  distinguished := fun _ => False

/-- Directed path `0 → 1 → 2`. -/
abbrev directedPath3 : Presentation where
  carrier := Fin 3
  rel := fun x y => y.val = x.val + 1
  op := id
  distinguished := fun _ => False

/-- Directed cycle `0 → 1 → 2 → 0`. -/
abbrev directedCycle3 : Presentation where
  carrier := Fin 3
  rel := fun x y => y.val = (x.val + 1) % 3
  op := id
  distinguished := fun _ => False

/-- Finite analogue of `(ℤ, S)`: cyclic successor on `Fin 3`,
    no distinguished point.  Not the infinite structure. -/
abbrev succCycle3 : Presentation where
  carrier := Fin 3
  rel := fun _ _ => False
  op := fun x => x + 1
  distinguished := fun _ => False

/-- Finite analogue of `(ℤ, S, 0)`: cyclic successor on `Fin 3`
    with distinguished zero.  Not the infinite structure. -/
abbrev succCycle3Zero : Presentation where
  carrier := Fin 3
  rel := fun _ _ => False
  op := fun x => x + 1
  distinguished := fun x => x = 0

/-- The three-element linear order is rigid: an order automorphism
    preserves `f 0 ≤ f 1 ≤ f 2`, is injective, and three distinct
    values in `Fin 3` in nondecreasing order are `0, 1, 2`. -/
theorem linOrder3_rigid : Rigid linOrder3 := by
  intro f a
  have h01 : (f.toFun 0).val ≤ (f.toFun 1).val :=
    (f.preserves_rel 0 1).2 (by decide)
  have h12 : (f.toFun 1).val ≤ (f.toFun 2).val :=
    (f.preserves_rel 1 2).2 (by decide)
  have hinj := iso_injective f
  have hne01 : (f.toFun 0).val ≠ (f.toFun 1).val := by
    intro h
    have : f.toFun 0 = f.toFun 1 := Fin.ext h
    have := hinj this
    simp at this
  have hne12 : (f.toFun 1).val ≠ (f.toFun 2).val := by
    intro h
    have : f.toFun 1 = f.toFun 2 := Fin.ext h
    have := hinj this
    simp at this
  have hne02 : (f.toFun 0).val ≠ (f.toFun 2).val := by
    intro h
    have : f.toFun 0 = f.toFun 2 := Fin.ext h
    have := hinj this
    simp at this
  have hb0 : (f.toFun 0).val < 3 := (f.toFun 0).isLt
  have hb1 : (f.toFun 1).val < 3 := (f.toFun 1).isLt
  have hb2 : (f.toFun 2).val < 3 := (f.toFun 2).isLt
  have hv0 : (f.toFun 0).val = 0 := by omega
  have hv1 : (f.toFun 1).val = 1 := by omega
  have hv2 : (f.toFun 2).val = 2 := by omega
  cases fin3_cases a with
  | inl h => subst h; exact Fin.ext hv0
  | inr hs => cases hs with
    | inl h => subst h; exact Fin.ext hv1
    | inr h => subst h; exact Fin.ext hv2

/-- The directed path `0 → 1 → 2` is rigid: the two edges force
    `f 1 = f 0 + 1` and `f 2 = f 1 + 1` at the level of values,
    and the `Fin 3` bound leaves only `f 0 = 0`. -/
theorem directedPath3_rigid : Rigid directedPath3 := by
  intro f a
  have h01 : (f.toFun 1).val = (f.toFun 0).val + 1 :=
    (f.preserves_rel 0 1).2 rfl
  have h12 : (f.toFun 2).val = (f.toFun 1).val + 1 :=
    (f.preserves_rel 1 2).2 rfl
  have hb2 : (f.toFun 2).val < 3 := (f.toFun 2).isLt
  have hv0 : (f.toFun 0).val = 0 := by omega
  have hv1 : (f.toFun 1).val = 1 := by omega
  have hv2 : (f.toFun 2).val = 2 := by omega
  cases fin3_cases a with
  | inl h => subst h; exact Fin.ext hv0
  | inr hs => cases hs with
    | inl h => subst h; exact Fin.ext hv1
    | inr h => subst h; exact Fin.ext hv2

/-- Rotation by one step, as a structured automorphism of the
    directed cycle. -/
def directedCycle3_shift : Iso directedCycle3 directedCycle3 where
  toFun := fun x => x + 1
  invFun := fun x => x + 2
  left_inv := by decide
  right_inv := by decide
  preserves_rel := by decide
  preserves_op := fun _ => rfl
  preserves_distinguished := fun _ => Iff.rfl

/-- The directed cycle is not rigid: rotation is a nontrivial
    structured automorphism (so with the identity there are at
    least two; the third rotation is not needed for non-rigidity
    and is not claimed here). -/
theorem directedCycle3_not_rigid : ¬ Rigid directedCycle3 := by
  intro h
  have h0 := h directedCycle3_shift 0
  simp [directedCycle3_shift] at h0

/-- Rotation by one step, as a structured automorphism of the
    finite successor analogue. -/
def succCycle3_shift : Iso succCycle3 succCycle3 where
  toFun := fun x => x + 1
  invFun := fun x => x + 2
  left_inv := by decide
  right_inv := by decide
  preserves_rel := fun _ _ => Iff.rfl
  preserves_op := fun _ => rfl
  preserves_distinguished := fun _ => Iff.rfl

/-- Finite `(ℤ, S)` analogue is not rigid: cyclic shift is a
    nontrivial structured automorphism.  Finite analogue only;
    the infinite statement is `intSucc_not_rigid` below. -/
theorem succCycle3_not_rigid : ¬ Rigid succCycle3 := by
  intro h
  have h0 := h succCycle3_shift 0
  simp [succCycle3_shift] at h0

/-- Finite `(ℤ, S, 0)` analogue is rigid: the distinguished zero
    is fixed, and successor preservation then fixes `1` and `2`.
    Finite analogue only; the infinite statement is
    `intSuccZero_rigid` below. -/
theorem succCycle3Zero_rigid : Rigid succCycle3Zero := by
  intro f a
  have hf0 : f.toFun 0 = 0 :=
    (f.preserves_distinguished 0).2 rfl
  have hf1 : f.toFun 1 = 1 := by
    have h := f.preserves_op 0
    rw [hf0] at h
    exact h.symm
  have hf2 : f.toFun 2 = 2 := by
    have h := f.preserves_op 1
    rw [hf1] at h
    exact h.symm
  cases fin3_cases a with
  | inl h => subst h; exact hf0
  | inr hs => cases hs with
    | inl h => subst h; exact hf1
    | inr h => subst h; exact hf2

/-- `(ℤ, S)`: integers with successor, no distinguished point. -/
abbrev intSucc : Presentation where
  carrier := Int
  rel := fun _ _ => False
  op := fun x => x + 1
  distinguished := fun _ => False

/-- `(ℤ, S, 0)`: integers with successor and distinguished zero. -/
abbrev intSuccZero : Presentation where
  carrier := Int
  rel := fun _ _ => False
  op := fun x => x + 1
  distinguished := fun x => x = 0

/-- Translation by one, a structured automorphism of `(ℤ, S)`. -/
def intSucc_translate : Iso intSucc intSucc where
  toFun := fun x => x + 1
  invFun := fun x => x - 1
  left_inv := fun a => Int.add_sub_cancel a 1
  right_inv := fun a => Int.sub_add_cancel a 1
  preserves_rel := fun _ _ => Iff.rfl
  preserves_op := fun _ => rfl
  preserves_distinguished := fun _ => Iff.rfl

/-- `(ℤ, S)` is not rigid: translation by one is a nontrivial
    structured automorphism. -/
theorem intSucc_not_rigid : ¬ Rigid intSucc := by
  intro h
  have h0 := h intSucc_translate 0
  simp [intSucc_translate] at h0

/-- `(ℤ, S, 0)` is rigid: the distinguished zero is fixed,
    successor preservation propagates the fixed point to every
    nonnegative integer by induction and to every negative
    integer by downward induction.  Core-only (`Int` cases and
    `Nat` induction); no analytic or Mathlib input. -/
theorem intSuccZero_rigid : Rigid intSuccZero := by
  intro f a
  have hf0 : f.toFun 0 = 0 :=
    (f.preserves_distinguished 0).2 rfl
  have hpos : ∀ n : Nat, f.toFun (n : Int) = (n : Int) := by
    intro n
    induction n with
    | zero => exact hf0
    | succ k ih =>
      have h := f.preserves_op (k : Int)
      rw [ih] at h
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hcast]
      exact h.symm
  have hneg : ∀ n : Nat, f.toFun (-(n : Int)) = -(n : Int) := by
    intro n
    induction n with
    | zero => simpa using hf0
    | succ k ih =>
      have h : (f.toFun (-((k + 1 : Nat) : Int)) : Int) + 1
          = (f.toFun (-((k + 1 : Nat) : Int) + 1) : Int) :=
        f.preserves_op _
      have harg : -((k + 1 : Nat) : Int) + 1 = -(k : Int) := by omega
      rw [harg, ih] at h
      -- Rebind the carrier-typed value as an `Int` so the
      -- integer arithmetic lemmas below apply to it directly.
      obtain ⟨z, hz, hz2⟩ :
          ∃ z : Int, z + 1 = -(k : Int)
            ∧ z = f.toFun (-((k + 1 : Nat) : Int)) :=
        ⟨_, h, rfl⟩
      rw [← hz2]
      clear h hz2 ih
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hcast]
      calc z = (z + 1) - 1 := (Int.add_sub_cancel z 1).symm
        _ = -(k : Int) - 1 := by rw [hz]
        _ = -((k : Int) + 1) := by grind
  cases a with
  | ofNat n => exact hpos n
  | negSucc n =>
    have h := hneg (n + 1)
    have harg : Int.negSucc n = -(((n + 1 : Nat)) : Int) := by omega
    rw [harg]
    exact h

/-- Worked uniqueness instance: the three-element linear order
    has exactly one structured self-isomorphism. -/
theorem linOrder3_iso_unique :
    ∃ f : Iso linOrder3 linOrder3,
      ∀ g : Iso linOrder3 linOrder3, g = f :=
  structured_iso_unique_exists linOrder3_rigid ⟨Iso.refl linOrder3⟩



/-! ## Candidate 5 generalized: input insufficiency -/

/-- **Kernel inclusion is not decidable from one side alone**,
    general form: on any carrier with two states distinguished by
    some report, no function of `QA` alone decides `KerLE QA QB`
    for all `QB`.  Owned form is Fin 3/Bool (ObserverBridge);
    input-insufficiency, not computability undecidability. -/
theorem kerLE_not_decidable_from_A_alone_general {S : Type}
    (s t : S) (QB₀ : S → Bool) (hQB : QB₀ s ≠ QB₀ t) :
    ¬ ∃ d : (S → Bool) → Bool,
      ∀ QA QB : S → Bool, (d QA = true ↔ KerLE QA QB) := by
  rintro ⟨d, hd⟩
  -- QA constant: KerLE holds for QB constant, fails for QB₀; d sees same QA
  have h1 : d (fun _ => false) = true :=
    (hd (fun _ => false) (fun _ => false)).2 (fun x y _ => rfl)
  have h2 : ¬ KerLE (fun _ => false) QB₀ :=
    fun h => hQB (h s t rfl)
  have h3 : d (fun _ => false) ≠ true :=
    fun h => h2 ((hd (fun _ => false) QB₀).1 h)
  exact h3 h1

/-- **Misaligned reports do not decide kernel inclusion**, general
    form: with an unknown surjection `τ`, the pair `(QA, QB ∘ τ)`
    does not determine `KerLE QA QB`.  Witness: `τ` swapping the
    two distinguished states makes a non-including `QB` look
    aligned.  Owned form Fin 3 (ObserverBridge); here Fin 3 as
    stated, and Fin 3 is where the witness lives: the third point
    is identified by `QA` with one distinguished point while `QB`
    separates them, which no two-point carrier admits for this
    pair (on Fin 2 an injective `QA` makes kernel inclusion hold
    for every `QB`). -/
theorem kerLE_not_decidable_misaligned_minimal :
    ¬ ∃ d : (Fin 3 → Bool) → (Fin 3 → Bool) → Bool,
      ∀ (QA QB : Fin 3 → Bool) (τ : Fin 3 → Fin 3),
        (∀ s, ∃ t, τ t = s) →
        (d QA (fun s => QB (τ s)) = true ↔ KerLE QA QB) := by
  rintro ⟨d, hd⟩
  -- QA = QB = "state is 2": KerLE holds, τ = id, observed second report = QA
  have h1 : d (fun s => decide (s = 2)) (fun s => decide (s = 2)) = true :=
    (hd _ _ id (fun s => ⟨s, rfl⟩)).2 (fun x y h => h)
  -- QB' = "state is 0", τ swaps 0 and 2: QB' ∘ τ = QA observed, KerLE fails
  have h2 : ¬ KerLE (fun s : Fin 3 => decide (s = 2))
      (fun s : Fin 3 => decide (s = 0)) := by
    intro h
    have := h 0 1 (by decide)
    simp at this
  have h3 : d (fun s => decide (s = 2)) (fun s => decide (s = 2)) ≠ true := by
    intro htrue
    apply h2
    apply (hd (fun s => decide (s = 2)) (fun s => decide (s = 0))
      (fun s => if s = 0 then 2 else if s = 2 then 0 else 1) ?_).1
    · have hfun : (fun s : Fin 3 => decide ((if s = 0 then (2 : Fin 3)
            else if s = 2 then 0 else 1) = 0)) =
          (fun s : Fin 3 => decide (s = 2)) := by
        funext s
        cases fin3_cases s with
        | inl h => subst h; decide
        | inr hs => cases hs with
          | inl h => subst h; decide
          | inr h => subst h; decide
      rw [hfun]; exact htrue
    · intro s
      cases fin3_cases s with
      | inl h => subst h; exact ⟨2, rfl⟩
      | inr hs => cases hs with
        | inl h => subst h; exact ⟨1, rfl⟩
        | inr h => subst h; exact ⟨0, rfl⟩
  exact h3 h1

end Aleph.Discovery.Cogops.CarrierTransport

#print axioms Aleph.Discovery.Cogops.CarrierTransport.adequate_transport_surj
#print axioms Aleph.Discovery.Cogops.CarrierTransport.adequate_transport_nonsurj_refuted
#print axioms Aleph.Discovery.Cogops.CarrierTransport.report_square_alone_refuted
#print axioms Aleph.Discovery.Cogops.CarrierTransport.demand_square_alone_refuted
#print axioms Aleph.Discovery.Cogops.CarrierTransport.injective_alone_refuted
#print axioms Aleph.Discovery.Cogops.CarrierTransport.alignment_compose
#print axioms Aleph.Discovery.Cogops.CarrierTransport.adequate_transport_compose
#print axioms Aleph.Discovery.Cogops.CarrierTransport.join_refl
#print axioms Aleph.Discovery.Cogops.CarrierTransport.join_symm
#print axioms Aleph.Discovery.Cogops.CarrierTransport.commonInvariant_const_on_join
#print axioms Aleph.Discovery.Cogops.CarrierTransport.commonInvariant_iff_factors_joinQuot
#print axioms Aleph.Discovery.Cogops.CarrierTransport.exists_nonconstant_common_iff_join_not_total
#print axioms Aleph.Discovery.Cogops.CarrierTransport.lawful_imp_kerLE
#print axioms Aleph.Discovery.Cogops.CarrierTransport.acceptance_blocks_general
#print axioms Aleph.Discovery.Cogops.CarrierTransport.same_kernel_acceptance_blocks
#print axioms Aleph.Discovery.Cogops.CarrierTransport.image_conditions_insufficient
#print axioms Aleph.Discovery.Cogops.CarrierTransport.permuted_channel_repairs_iff
#print axioms Aleph.Discovery.Cogops.CarrierTransport.aligned_channel_repairs_general
#print axioms Aleph.Discovery.Cogops.CarrierTransport.misaligned_channel_can_fail
#print axioms Aleph.Discovery.Cogops.CarrierTransport.no_universal_interpretation_general
#print axioms Aleph.Discovery.Cogops.CarrierTransport.selection_suffices_general
#print axioms Aleph.Discovery.Cogops.CarrierTransport.fin3_cases
#print axioms Aleph.Discovery.Cogops.CarrierTransport.rigid_bridge_unique
#print axioms Aleph.Discovery.Cogops.CarrierTransport.structured_iso_unique
#print axioms Aleph.Discovery.Cogops.CarrierTransport.structured_iso_unique_exists
#print axioms Aleph.Discovery.Cogops.CarrierTransport.iso_injective
#print axioms Aleph.Discovery.Cogops.CarrierTransport.linOrder3_rigid
#print axioms Aleph.Discovery.Cogops.CarrierTransport.directedPath3_rigid
#print axioms Aleph.Discovery.Cogops.CarrierTransport.directedCycle3_not_rigid
#print axioms Aleph.Discovery.Cogops.CarrierTransport.succCycle3_not_rigid
#print axioms Aleph.Discovery.Cogops.CarrierTransport.succCycle3Zero_rigid
#print axioms Aleph.Discovery.Cogops.CarrierTransport.intSucc_not_rigid
#print axioms Aleph.Discovery.Cogops.CarrierTransport.intSuccZero_rigid
#print axioms Aleph.Discovery.Cogops.CarrierTransport.linOrder3_iso_unique
#print axioms Aleph.Discovery.Cogops.CarrierTransport.kerLE_not_decidable_from_A_alone_general
#print axioms Aleph.Discovery.Cogops.CarrierTransport.kerLE_not_decidable_misaligned_minimal
