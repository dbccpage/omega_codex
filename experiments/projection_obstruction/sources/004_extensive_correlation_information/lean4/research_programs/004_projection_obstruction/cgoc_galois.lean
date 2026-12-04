/-
  CGOC packet — Setting G4: the probe–observer Galois closure, and relative
  terminality.

  Packet: CGOC-20260730. Frozen statements:
  research/proof_packets/cgoc_counterexample_guided_observer_completion/001_frozen_formal_statements.md

  Contents (frozen labels):
    G4a  `galois`                       — BOXED: SubF S (Theory M d E) ↔
                                          Sub E (bS M d S).
    G4b  `bS_antitone`, `Theory_antitone`
    G4c  `bS_equivalence`, `bS_invariant`, `bS_univ_eq_bI`
    G4d  `cl_extensive`                 — BOXED.
    G4e  `cl_mono`                      — BOXED.
    G4f  `cl_idem`                      — BOXED.
    G4g  `bS_cl_eq`                     — BOXED: bS (cl S) = bS S.
    G4h  `adding_probe_is_noop`         — BOXED: no-op ↔ probe ∈ cl S.
    G4i  `saturatedOn_sub_bS`, `bS_saturatedOn`
    G4j  `terminal_iff_target_rel`      — relative terminality.
    G4k  `saturated_iff_saturatedOn_univ`

  HONESTY NOTE (G4a): the Galois connection is proved by BINDER RESHUFFLING —
  both sides elaborate to the same quadruply-quantified statement with the
  quantifiers in different orders. Its value is structural (it is what makes
  `cl` a closure operator by the standard argument), not deep. The claim
  ledger types it accordingly. The closure laws G4d–G4h are not definitional
  (none reduces to `Iff.rfl`), but neither are they deep: each is a
  ONE-STEP INSTANTIATION consequence of the connection, syntactically a
  single binder-permutation/instantiation term. Their BOXED status is
  operator-mandated packaging, not a depth claim.

  LINEAGE NOTE: Galois connections between "theories" and "models" are
  classical (Ore 1944; Birkhoff); counterexample-guided refinement is
  Angluin's L* / CEGAR / coalgebraic-learning territory. The novelty audit
  (003) compares precisely; nothing here claims the mathematics is new — the
  packaging over the WGOC witness-update calculus is what is repository-
  specific.

  TERMINALITY IS RELATIVE (G4j and its fences): `SaturatedOn M d S E` says no
  probe ADMITTED BY `S` refines `E` — an incomplete universe may saturate at
  a nonfaithful observer (mechanized: T10, T12). Saturation never certifies
  faithfulness; only joint separation does (W6a/W6b,
  `separating_saturated_eq_diagonal`).

  AuthorityEffect: None. `Theory`, `cl` and `bS` are diagnostic closure
  bookkeeping over a DECLARED probe universe; membership in a closure mints
  no license and promotes nothing.
-/
import «004_cgoc_terminal»

namespace CGOC

open PCC WGOC

universe u v w uI

variable {C : Type u} {X : Type v} {I : Type uI} {O : I → Type w}

/-! ## Probe subfamilies -/

/-- Pointwise inclusion of probe subfamilies. -/
def SubF (S T : I → Prop) : Prop := ∀ i, S i → T i

/-- Pointwise equality of probe subfamilies. -/
def EqF (S T : I → Prop) : Prop := ∀ i, S i ↔ T i

/-- The congruence induced by a SUBFAMILY of the admitted probes: no probe
in `S`, in any admitted context, separates the pair. At `S := ⊤` this is
`bI` (G4c). -/
def bS (M : MAction C X) (d : (i : I) → X → O i) (S : I → Prop) :
    X → X → Prop :=
  fun x y => ∀ i, S i → ∀ c, d i (M.act c x) = d i (M.act c y)

/-- The theory of an observer: the admitted probes it already respects —
those whose contextual kernel contains `E`. -/
def Theory (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) : I → Prop :=
  fun i => Sub E (core M (kerF (d i)))

/-- The closure of a probe subfamily: the theory of the observer it
induces. -/
def cl (M : MAction C X) (d : (i : I) → X → O i) (S : I → Prop) :
    I → Prop :=
  Theory M d (bS M d S)

/-- Insert one probe into a subfamily. -/
def insertP (i₀ : I) (S : I → Prop) : I → Prop :=
  fun i => i = i₀ ∨ S i

/-! ## G4a/G4b — the Galois connection -/

/-- **G4a (BOXED — the Galois connection).** `S ⊆ Theory E ↔ E ⊆ bS S`: the
subfamily is respected by the observer exactly when the observer refines the
subfamily's induced congruence. Antitone Galois connection between probe
subfamilies and observer congruences.

HONESTY NOTE: proved by binder reshuffling — see the module header. -/
theorem galois (M : MAction C X) (d : (i : I) → X → O i)
    (S : I → Prop) (E : X → X → Prop) :
    SubF S (Theory M d E) ↔ Sub E (bS M d S) :=
  ⟨fun h x y hxy i hi c => h i hi x y hxy c,
   fun h i hi x y hxy c => h x y hxy i hi c⟩

/-- **G4b.** `bS` is antitone: more probes, finer congruence. -/
theorem bS_antitone (M : MAction C X) (d : (i : I) → X → O i)
    {S T : I → Prop} (hST : SubF S T) : Sub (bS M d T) (bS M d S) :=
  fun _ _ h i hi c => h i (hST i hi) c

/-- **G4b.** `Theory` is antitone: finer observer, larger theory. -/
theorem Theory_antitone (M : MAction C X) (d : (i : I) → X → O i)
    {E F : X → X → Prop} (hEF : Sub E F) :
    SubF (Theory M d F) (Theory M d E) :=
  fun _ hi x y hxy => hi x y (hEF x y hxy)

/-! ## G4c — bS is a congruence; the full universe is bI -/

/-- **G4c.** `bS` is an equivalence relation. -/
theorem bS_equivalence (M : MAction C X) (d : (i : I) → X → O i)
    (S : I → Prop) : Equivalence (bS M d S) :=
  ⟨fun _ _ _ _ => rfl,
   fun h i hi c => (h i hi c).symm,
   fun h₁ h₂ i hi c => (h₁ i hi c).trans (h₂ i hi c)⟩

/-- **G4c.** `bS` is `C`-invariant (mirror of `bI_invariant`). -/
theorem bS_invariant (M : MAction C X) (d : (i : I) → X → O i)
    (S : I → Prop) : Invariant M (bS M d S) := by
  intro c x y h i hi e
  rw [← M.act_mul, ← M.act_mul]
  exact h i hi (M.mul e c)

/-- **G4c.** At the full universe, `bS` IS `bI` (binder bookkeeping). -/
theorem bS_univ_eq_bI (M : MAction C X) (d : (i : I) → X → O i) :
    RelEq (bS M d (fun _ => True)) (bI M d) :=
  fun _ _ =>
    ⟨fun h i c => h i True.intro c, fun h i _ c => h i c⟩

/-! ## G4d–G4h — cl is a closure operator, and the no-op law -/

/-- **G4d (BOXED — extensivity).** `S ⊆ cl S`: every admitted probe of the
subfamily is respected by the congruence it helped induce. -/
theorem cl_extensive (M : MAction C X) (d : (i : I) → X → O i)
    (S : I → Prop) : SubF S (cl M d S) :=
  fun i hi _ _ hxy c => hxy i hi c

/-- **G4e (BOXED — monotonicity).** -/
theorem cl_mono (M : MAction C X) (d : (i : I) → X → O i)
    {S T : I → Prop} (hST : SubF S T) : SubF (cl M d S) (cl M d T) :=
  fun _ hi x y hxy => hi x y (bS_antitone M d hST x y hxy)

/-- **G4g (BOXED — closing the probes does not move the observer).**
`bS (cl S) = bS S` pointwise. The `⊇` direction is the substance: a pair
indistinguishable under `S` is automatically indistinguishable under every
probe in `cl S`, BY DEFINITION of the closure. -/
theorem bS_cl_eq (M : MAction C X) (d : (i : I) → X → O i)
    (S : I → Prop) : RelEq (bS M d (cl M d S)) (bS M d S) :=
  fun x y =>
    ⟨fun h i hi c => h i (cl_extensive M d S i hi) c,
     fun h _ hi c => hi x y h c⟩

/-- **G4f (BOXED — idempotence).** `cl (cl S) = cl S` pointwise, via G4g. -/
theorem cl_idem (M : MAction C X) (d : (i : I) → X → O i)
    (S : I → Prop) : EqF (cl M d (cl M d S)) (cl M d S) :=
  fun _ =>
    ⟨fun h x y hxy => h x y ((bS_cl_eq M d S x y).mpr hxy),
     fun h x y hxy => h x y ((bS_cl_eq M d S x y).mp hxy)⟩

/-- **G4h (BOXED — the no-op law).** Adding a probe to the admitted
subfamily changes NOTHING about the induced congruence exactly when the
probe already lies in the closure:

    `bS (insert i₀ S) = bS S  ↔  i₀ ∈ cl S`.

Read operationally, PRECISELY (round-1 correction): querying a probe inside
`cl S` cannot move the ENDPOINT — the relative target `bS M d S` is
unchanged — and at that target no such probe is strict. It does NOT say a
`cl S` probe is non-strict at every observer: mid-run it can make genuine
strict progress *toward* `bS M d S` (the packet's own `T2_strict_at_top`
exhibits a probe of its own `cl S` strict at `topRel`). Passing beyond
`bS M d S` is what requires stepping outside the closure.

The kinship with G2f (repeats contribute zero strict moves) is an ANALOGY,
not a proved implication: G2f is about strictness of sequential
`witnessUpdate` folds, G4h about `bS` of probe subfamilies, and no lemma
here bridges the two formalisms. -/
theorem adding_probe_is_noop (M : MAction C X) (d : (i : I) → X → O i)
    (S : I → Prop) (i₀ : I) :
    RelEq (bS M d (insertP i₀ S)) (bS M d S) ↔ cl M d S i₀ := by
  constructor
  · intro h x y hxy c
    exact ((h x y).mpr hxy) i₀ (Or.inl rfl) c
  · intro hcl x y
    constructor
    · intro h i hi c
      exact h i (Or.inr hi) c
    · intro h i hi c
      cases hi with
      | inl he =>
        rw [he]
        exact hcl x y h c
      | inr hi' => exact h i hi' c

/-! ## G4i–G4k — relative terminality -/

/-- Saturation relative to a probe subfamily: no probe ADMITTED BY `S`
refines the observer. -/
def SaturatedOn (M : MAction C X) (d : (i : I) → X → O i)
    (S : I → Prop) (E : X → X → Prop) : Prop :=
  ∀ i, S i → RelEq (witnessUpdate M (d i) E) E

/-- **G4i.** Relative saturation lands inside the relative target. -/
theorem saturatedOn_sub_bS (M : MAction C X) (d : (i : I) → X → O i)
    {S : I → Prop} {E : X → X → Prop} (hsat : SaturatedOn M d S E) :
    Sub E (bS M d S) :=
  fun x y hE i hi c => (((hsat i hi) x y).mpr hE c).2

/-- **G4i.** The relative target is relatively saturated (the `bS` face of
W4g). -/
theorem bS_saturatedOn (M : MAction C X) (d : (i : I) → X → O i)
    (S : I → Prop) : SaturatedOn M d S (bS M d S) := by
  intro i hi x y
  constructor
  · intro h
    exact witnessUpdate_sub M (d i) _ x y h
  · intro h c
    exact ⟨bS_invariant M d S c x y h, h i hi c⟩

/-- **G4j (relative terminality).** Above the RELATIVE target, saturation
relative to `S` is arrival at `bS M d S` — the exact analogue of G1c, one
probe universe at a time.

FENCE: terminality is relative to the DECLARED universe. `SaturatedOn` at an
incomplete `S` says nothing about probes outside `S`: the endpoint `bS M d S`
may conflate states the full family separates (T12), and is faithful only
under joint separation (W6a). An adaptive loop that stops because ITS
universe is exhausted has learned `bS M d S`, not the world. -/
theorem terminal_iff_target_rel (M : MAction C X) (d : (i : I) → X → O i)
    {S : I → Prop} {E : X → X → Prop} (hBE : Sub (bS M d S) E) :
    SaturatedOn M d S E ↔ RelEq E (bS M d S) := by
  constructor
  · intro hsat x y
    exact ⟨fun hE => saturatedOn_sub_bS M d hsat x y hE,
           fun hB => hBE x y hB⟩
  · intro hEq i hi
    exact RelEq.trans' (witnessUpdate_congr M (d i) hEq)
      (RelEq.trans' (bS_saturatedOn M d S i hi) (RelEq.symm' hEq))

/-- **G4k.** Absolute saturation is relative saturation at the full universe
(binder bookkeeping). -/
theorem saturated_iff_saturatedOn_univ (M : MAction C X)
    (d : (i : I) → X → O i) (E : X → X → Prop) :
    Saturated M d E ↔ SaturatedOn M d (fun _ => True) E :=
  ⟨fun h i _ => h i, fun h i => h i True.intro⟩

end CGOC
