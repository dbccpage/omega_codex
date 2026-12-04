/-
  PCC packet — Setting B (part 2): adequacy, universal property, uniqueness.

  Packet: PCC-20260730. Frozen statements:
  research/proof_packets/pcc_projection_congruence_core/001_frozen_formal_statements.md

  B4  `adequate_iff`            — adequacy ↔ (invariant kernel ∧ kernel ⊆ ker o),
                                  for surjective p.
  B5  `adequate_ker_sub_bo`,
      `universal_factor`        — every surjective adequate p factors uniquely
                                  onto Q_o, and the factor map is surjective.
  B6  `minimal_iso`,
      `iso_equivariant`,
      `iso_obs`                 — uniqueness of the minimal adequate
                                  representation up to the unique bijection
                                  commuting with the projections; it intertwines
                                  any commuting reduced-action families and
                                  preserves the factored observation.
      `qo_minimal_adequate`     — Q_o itself is a minimal adequate
                                  representation (so B6 pins every other one to
                                  it). Canonical ONLY relative to (M, o).

  Vocabulary fence: "adequate representation" here is the frozen B4 notion
  (observation factors + action descends). It is NOT OE-017's detector
  Adequacy(D, C, P) calibration certificate; no detector claim is made.

  Choice usage: the ⟸ directions of B4/B5/B6 select preimages of a surjection
  via Classical.choose. This is recorded in the axiom audit
  (`Classical.choice` appears exactly there).

  AuthorityEffect: None.
-/
import «004_pcc_quotient_action»

namespace PCC

universe u v w y z

variable {C : Type u} {X : Type v} {O : Type w} {Y : Type y}

/-- Surjectivity, hand-rolled to keep the packet core-only. -/
def Surj (p : X → Y) : Prop := ∀ b : Y, ∃ x : X, p x = b

/-- Adequacy clause (i): the protected observation factors through `p`. -/
def FactorsObs (o : X → O) (p : X → Y) : Prop :=
  ∃ ob : Y → O, ∀ x, ob (p x) = o x

/-- Adequacy clause (ii): the `C`-action descends through `p` — some reduced
family `T` makes the projection square commute exactly and memorylessly. -/
def Descends (M : MAction C X) (p : X → Y) : Prop :=
  ∃ T : C → Y → Y, ∀ c x, T c (p x) = p (M.act c x)

/-- **B4 (definition).** Adequate representation = both clauses. -/
def Adequate (M : MAction C X) (o : X → O) (p : X → Y) : Prop :=
  FactorsObs o p ∧ Descends M p

/-- Descent forces kernel invariance (no surjectivity needed). -/
theorem descends_invariant (M : MAction C X) {p : X → Y}
    (h : Descends M p) : Invariant M (kerF p) := by
  intro c x x' hxx'
  match h with
  | ⟨T, hT⟩ =>
    show p (M.act c x) = p (M.act c x')
    rw [← hT c x, ← hT c x']
    show T c (p x) = T c (p x')
    rw [show p x = p x' from hxx']

/-- Observation factoring forces `ker p ⊆ ker o` (no surjectivity needed). -/
theorem factors_sub (o : X → O) {p : X → Y} (h : FactorsObs o p) :
    Sub (kerF p) (kerF o) := by
  intro x x' hxx'
  match h with
  | ⟨ob, hob⟩ =>
    show o x = o x'
    rw [← hob x, ← hob x']
    show ob (p x) = ob (p x')
    rw [show p x = p x' from hxx']

/-- Converse half for descent: an invariant kernel descends the action
through a surjection (preimages chosen by `Classical.choose`). -/
theorem invariant_descends (M : MAction C X) {p : X → Y} (hp : Surj p)
    (h : Invariant M (kerF p)) : Descends M p := by
  refine ⟨fun c b => p (M.act c (Classical.choose (hp b))), fun c x => ?_⟩
  have hx : p (Classical.choose (hp (p x))) = p x :=
    Classical.choose_spec (hp (p x))
  exact h c _ x hx

/-- Converse half for observation: `ker p ⊆ ker o` factors `o` through a
surjection. -/
theorem sub_factors (o : X → O) {p : X → Y} (hp : Surj p)
    (hsub : Sub (kerF p) (kerF o)) : FactorsObs o p := by
  refine ⟨fun b => o (Classical.choose (hp b)), fun x => ?_⟩
  exact hsub _ _ (Classical.choose_spec (hp (p x)))

/-- **B4.** For surjective `p`: adequate ⟺ `ker p` is `C`-invariant and
`ker p ⊆ ker o`. -/
theorem adequate_iff (M : MAction C X) (o : X → O) {p : X → Y}
    (hp : Surj p) :
    Adequate M o p ↔ (Invariant M (kerF p) ∧ Sub (kerF p) (kerF o)) :=
  ⟨fun ⟨hf, hd⟩ => ⟨descends_invariant M hd, factors_sub o hf⟩,
   fun ⟨hi, hs⟩ => ⟨sub_factors o hp hs, invariant_descends M hp hi⟩⟩

/-- **B5 (kernel bound).** For adequate `p`, `ker p ⊆ B_o` — this is exactly
A4 (greatest core) applied to the B4 characterization. Surjectivity is not
needed for this half. -/
theorem adequate_ker_sub_bo (M : MAction C X) (o : X → O) {p : X → Y}
    (had : Adequate M o p) : Sub (kerF p) (bo M o) :=
  sub_core_of_invariant M (descends_invariant M had.2) (factors_sub o had.1)

/-- **B5 (universal property).** Every surjective adequate `p : X → Y`
factors onto `Q_o` through a map `q` with `q ∘ p = qmk`; `q` is surjective
and is the unique such map. Hence `Q_o` is a quotient of every adequate
representation ("no more states", made cardinal in the finite module). -/
theorem universal_factor (M : MAction C X) (o : X → O) {p : X → Y}
    (hp : Surj p) (had : Adequate M o p) :
    ∃ q : Y → Qo M o,
      (∀ x, q (p x) = qmk M o x) ∧
      (∀ z : Qo M o, ∃ b : Y, q b = z) ∧
      (∀ q' : Y → Qo M o, (∀ x, q' (p x) = qmk M o x) → ∀ b, q' b = q b) := by
  have hker : Sub (kerF p) (bo M o) := adequate_ker_sub_bo M o had
  refine ⟨fun b => qmk M o (Classical.choose (hp b)), fun x => ?_, fun z => ?_,
    fun q' hq' b => ?_⟩
  · exact Quotient.sound (hker _ _ (Classical.choose_spec (hp (p x))))
  · match qmk_surjective M o z with
    | ⟨x, hx⟩ =>
      refine ⟨p x, ?_⟩
      rw [← hx]
      exact Quotient.sound (hker _ _ (Classical.choose_spec (hp (p x))))
  · have hb : p (Classical.choose (hp b)) = b := Classical.choose_spec (hp b)
    rw [← hb, hq' (Classical.choose (hp b))]
    show qmk M o (Classical.choose (hp b)) =
      qmk M o (Classical.choose (hp (p (Classical.choose (hp b)))))
    exact Quotient.sound ((bo_equivalence M o).symm
      (hker _ _ (Classical.choose_spec (hp (p (Classical.choose (hp b)))))))

/-- **B6 (uniqueness).** Two surjective representations whose kernels are both
exactly `B_o` are related by a bijection `φ` with `φ ∘ p₁ = p₂`, and `φ` is
the unique map with that property. (Minimal adequate representations have
kernel exactly `B_o`: containment is B5, and `Q_o` realizes equality, so any
two of them land here.) -/
theorem minimal_iso {Z : Type z} (M : MAction C X) (o : X → O)
    {p₁ : X → Y} {p₂ : X → Z} (hp₁ : Surj p₁) (hp₂ : Surj p₂)
    (h₁ : ∀ x x', p₁ x = p₁ x' ↔ bo M o x x')
    (h₂ : ∀ x x', p₂ x = p₂ x' ↔ bo M o x x') :
    ∃ φ : Y → Z,
      (∀ x, φ (p₁ x) = p₂ x) ∧
      (∀ b b', φ b = φ b' → b = b') ∧
      (∀ z : Z, ∃ b : Y, φ b = z) ∧
      (∀ ψ : Y → Z, (∀ x, ψ (p₁ x) = p₂ x) → ∀ b, ψ b = φ b) := by
  refine ⟨fun b => p₂ (Classical.choose (hp₁ b)), fun x => ?_, ?_, ?_, ?_⟩
  · exact (h₂ _ _).mpr ((h₁ _ _).mp (Classical.choose_spec (hp₁ (p₁ x))))
  · intro b b' hbb'
    have hb : p₁ (Classical.choose (hp₁ b)) = b := Classical.choose_spec (hp₁ b)
    have hb' : p₁ (Classical.choose (hp₁ b')) = b' :=
      Classical.choose_spec (hp₁ b')
    have hbo : bo M o (Classical.choose (hp₁ b)) (Classical.choose (hp₁ b')) :=
      (h₂ _ _).mp hbb'
    rw [← hb, ← hb']
    exact (h₁ _ _).mpr hbo
  · intro z
    match hp₂ z with
    | ⟨x, hx⟩ =>
      refine ⟨p₁ x, ?_⟩
      rw [← hx]
      exact (h₂ _ _).mpr ((h₁ _ _).mp (Classical.choose_spec (hp₁ (p₁ x))))
  · intro ψ hψ b
    have hb : p₁ (Classical.choose (hp₁ b)) = b := Classical.choose_spec (hp₁ b)
    calc ψ b = ψ (p₁ (Classical.choose (hp₁ b))) := by rw [hb]
      _ = p₂ (Classical.choose (hp₁ b)) := hψ _

/-- **B6 (transport of structure).** ANY map commuting with the projections
(in particular the B6 bijection) intertwines every pair of commuting
reduced-action families. -/
theorem iso_equivariant {Z : Type z} (M : MAction C X)
    {p₁ : X → Y} {p₂ : X → Z} (hp₁ : Surj p₁) {φ : Y → Z}
    (hφ : ∀ x, φ (p₁ x) = p₂ x)
    (T₁ : C → Y → Y) (T₂ : C → Z → Z)
    (hT₁ : ∀ c x, T₁ c (p₁ x) = p₁ (M.act c x))
    (hT₂ : ∀ c x, T₂ c (p₂ x) = p₂ (M.act c x)) :
    ∀ c b, φ (T₁ c b) = T₂ c (φ b) := by
  intro c b
  match hp₁ b with
  | ⟨x, hx⟩ =>
    rw [← hx, hT₁ c x, hφ (M.act c x), hφ x, hT₂ c x]

/-- **B6 (transport of observation).** Any map commuting with the projections
carries the factored observation of `p₂` back to that of `p₁`. -/
theorem iso_obs {Z : Type z} (o : X → O)
    {p₁ : X → Y} {p₂ : X → Z} (hp₁ : Surj p₁) {φ : Y → Z}
    (hφ : ∀ x, φ (p₁ x) = p₂ x)
    (ob₁ : Y → O) (ob₂ : Z → O)
    (hob₁ : ∀ x, ob₁ (p₁ x) = o x) (hob₂ : ∀ x, ob₂ (p₂ x) = o x) :
    ∀ b, ob₂ (φ b) = ob₁ b := by
  intro b
  match hp₁ b with
  | ⟨x, hx⟩ =>
    rw [← hx, hφ x, hob₂ x, hob₁ x]

/-- **B5/B6 (anchor).** `Q_o` itself is a surjective adequate representation
whose kernel is exactly `B_o` — the minimal adequate representation. With B6
this pins every other minimal adequate representation to `Q_o` by a unique
commuting bijection. Canonical only relative to the declared `(M, o)`. -/
theorem qo_minimal_adequate (M : MAction C X) (o : X → O) :
    Surj (qmk M o) ∧ Adequate M o (qmk M o) ∧
      (∀ x x', qmk M o x = qmk M o x' ↔ bo M o x x') :=
  ⟨qmk_surjective M o,
   ⟨⟨obar M o, fun _ => rfl⟩, ⟨(qoAction M o).act, fun _ _ => rfl⟩⟩,
   fun x x' => cmk_eq_iff M (kerO o) (kerF_equivalence o) x x'⟩

end PCC
