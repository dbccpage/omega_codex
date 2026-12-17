import GrammarRewriting

/-!
# ANA-051 core spine, slice 2, module 3: ProjectionFidelity Lean core only; NO imports (standalone). Namespace `Ana051`. This is the shared
theorem replacing per-paper repeats of the projection/factorization argument.
Mined source declarations: `SymbolGame.Obstructs/FiberConstant/Realized/
realized/Decodes/decoder_unique/unique_realized_decoder_iff/obstruction_survives_postprocessing/obstruction_excludes_decoder`, `SymbolGame.joint/joint_kernel`,
`SymbolGame.ProjectionFixture` (Point/report/query/extended),
`PFP.Rewriting.replayNecessary`. Renames: report `R : X → Y`, query `A : X → Z`
(task notation); source `Realized` → `Image`, `Obstructs` → `ObstructionAt`. AuthorityEffect: None. -/
namespace Ana051
variable {X Y Z W : Type}
/-- The realized image of a report: only values actually hit. Decoders live
here, not on all of `Y`; no arbitrary total decoder is ever manufactured. -/
def Image (R : X → Y) : Type := { y : Y // ∃ x, R x = y }
def Image.of (R : X → Y) (x : X) : Image R := ⟨R x, x, rfl⟩
/-- `A` is constant on each fiber of `R` (source `FiberConstant`). -/
def FiberConstant (R : X → Y) (A : X → Z) : Prop := ∀ a b, R a = R b → A a = A b
/-- `A` factors through `R`, with decoder defined only on the realized image. -/
def Factors (R : X → Y) (A : X → Z) : Prop := ∃ d : Image R → Z, ∀ x, d (Image.of R x) = A x
/-- A decoder for `A` through `R` (source `Decodes`). -/
def Decodes (R : X → Y) (A : X → Z) (d : Image R → Z) : Prop := ∀ x, d (Image.of R x) = A x
/-- Decoder uniqueness on the image, however the decoders were obtained (source `decoder_unique`). -/
theorem decoder_unique (R : X → Y) (A : X → Z) (d e : Image R → Z) (hd : Decodes R A d) (he : Decodes R A e) : d = e := by
  funext r
  obtain ⟨x, hx⟩ := r.property
  have hr : r = Image.of R x := Subtype.ext hx.symm
  rw [hr, hd x, he x]
/-- The shared factorization theorem: fiber-constancy is exactly factorization
through the realized image, with a unique decoder. Forward direction chooses,
for each realized report value, a preimage (classical choice; see Check.lean). Source: `unique_realized_decoder_iff`.
    CLASSICAL factorization: forward direction uses `Classical.choose`
    to pick a preimage of each realized report value; `#print axioms`
    shows `Classical.choice`.  For the constructive form with an
    explicitly supplied section see `factors_of_section` below. -/
theorem fiberConstant_iff_factors (R : X → Y) (A : X → Z) :
    FiberConstant R A ↔ ∃ d, Decodes R A d ∧ ∀ e, Decodes R A e → e = d := by
  constructor
  · intro hconst
    let d : Image R → Z := fun r => A (Classical.choose r.property)
    have hd : Decodes R A d := by
      intro x
      exact hconst _ x (Classical.choose_spec (Image.of R x).property)
    exact ⟨d, hd, fun e he => decoder_unique R A e d he hd⟩
  · rintro ⟨d, hd, -⟩ a b hab
    have hr : Image.of R a = Image.of R b := Subtype.ext hab
    exact (hd a).symm.trans ((congrArg d hr).trans (hd b))
theorem fiberConstant_iff_factors' (R : X → Y) (A : X → Z) :
    FiberConstant R A ↔ Factors R A := by
  constructor
  · intro h
    obtain ⟨d, hd, -⟩ := (fiberConstant_iff_factors R A).mp h
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    exact (fiberConstant_iff_factors R A).mpr
      ⟨d, hd, fun e he => decoder_unique R A e d he hd⟩
/-- An obstruction witness at a pair (source `Obstructs`, with the points
named distinct as the task requires; `A a ≠ A b` already forces `a ≠ b`). -/
def ObstructionAt (R : X → Y) (A : X → Z) (a b : X) : Prop := a ≠ b ∧ R a = R b ∧ A a ≠ A b
def HasObstruction (R : X → Y) (A : X → Z) : Prop := ∃ a b, ObstructionAt R A a b
theorem obstructionAt_not_fiberConstant {R : X → Y} {A : X → Z} {a b : X}
    (h : ObstructionAt R A a b) : ¬ FiberConstant R A := fun hconst => h.2.2 (hconst a b h.2.1)
/-- Obstruction witness exists iff fiber-constancy fails. Reverse direction is
classical (negation of a universal over an arbitrary type); see Check.lean. -/
theorem hasObstruction_iff_not_fiberConstant (R : X → Y) (A : X → Z) :
    HasObstruction R A ↔ ¬ FiberConstant R A := by
  constructor
  · rintro ⟨a, b, h⟩
    exact obstructionAt_not_fiberConstant h
  · intro h
    refine Classical.byContradiction ?_
    intro hno
    apply h
    intro a b hab
    refine Classical.byContradiction ?_
    intro hne
    refine hno ⟨a, b, ?_, hab, hne⟩
    intro he
    apply hne
    rw [he]
theorem obstruction_excludes_decoder {R : X → Y} {A : X → Z} {a b : X} (h : ObstructionAt R A a b) : ¬ ∃ d, Decodes R A d := by
  rintro ⟨d, hd⟩
  have hr : Image.of R a = Image.of R b := Subtype.ext h.2.1
  exact h.2.2 ((hd a).symm.trans ((congrArg d hr).trans (hd b)))
/-- Obstruction persistence under postprocessing: coarsening the report
cannot remove a collision (source `obstruction_survives_postprocessing`). -/
theorem obstruction_postprocess {R : X → Y} {A : X → Z} {a b : X} (g : Y → W) (h : ObstructionAt R A a b) :
    ObstructionAt (g ∘ R) A a b := ⟨h.1, congrArg g h.2.1, h.2.2⟩
theorem hasObstruction_postprocess {R : X → Y} {A : X → Z} (g : Y → W) (h : HasObstruction R A) : HasObstruction (g ∘ R) A := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a, b, obstruction_postprocess g hab⟩
/-! ## Joint reports
Source: `SymbolGame.joint/joint_kernel`. The joint kernel is
the intersection of the two kernels; joint reports refine each component. -/
def joint (R : X → Y) (S : X → W) : X → Y × W := fun x => (R x, S x)
theorem joint_kernel (R : X → Y) (S : X → W) (a b : X) :
    joint R S a = joint R S b ↔ R a = R b ∧ S a = S b := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext h₁ h₂
theorem fiberConstant_joint_of_left {R : X → Y} {S : X → W} {A : X → Z}
    (h : FiberConstant R A) : FiberConstant (joint R S) A := fun a b hab => h a b ((joint_kernel R S a b).mp hab).1
theorem fiberConstant_joint_of_right {R : X → Y} {S : X → W} {A : X → Z}
    (h : FiberConstant S A) : FiberConstant (joint R S) A := fun a b hab => h a b ((joint_kernel R S a b).mp hab).2
/-- An obstruction for the joint report persists to each component, since
each component is a postprocessing (`Prod.fst`/`Prod.snd`) of the joint. -/
theorem obstruction_joint_left {R : X → Y} {S : X → W} {A : X → Z} {a b : X}
    (h : ObstructionAt (joint R S) A a b) : ObstructionAt R A a b := ⟨h.1, ((joint_kernel R S a b).mp h.2.1).1, h.2.2⟩
theorem obstruction_joint_right {R : X → Y} {S : X → W} {A : X → Z} {a b : X}
    (h : ObstructionAt (joint R S) A a b) : ObstructionAt S A a b := ⟨h.1, ((joint_kernel R S a b).mp h.2.1).2, h.2.2⟩
theorem factors_joint_of_factors_left {R : X → Y} {S : X → W} {A : X → Z}
    (h : Factors R A) : Factors (joint R S) A := (fiberConstant_iff_factors' (joint R S) A).mp
    (fiberConstant_joint_of_left ((fiberConstant_iff_factors' R A).mpr h))
/-! ## Constructive factorization from a supplied section of the realized report
Evidence classes, kept separate:
* **Classical** (`fiberConstant_iff_factors` above): decoder existence
  from fiber-constancy alone, via `Classical.choose` on each fiber.
* **Constructive** (this section): a section of the realized report is
  *supplied as data*; the decoder is then defined by computation, with
  no choice.  Fiber-constancy is still a hypothesis (a proof term).
* **Admitted** (`AdmittedFactorization`): a decoder plus its correctness
  proof supplied as a bundle and taken as hypothesis; nothing recomputed.
* **Checked** (`checkFiberConstant`): fiber-constancy over an explicit
  finite enumeration is recomputed by a `Bool` check; soundness is proved.
  Coverage of the enumeration is a separate, named hypothesis. -/
/-- An explicitly supplied section of the realized report: chooses, for
    each realized value, a preimage, with the realizing equation as data. -/
structure RealizedSection (R : X → Y) where
  choose : Image R → X
  realizes : ∀ r, R (choose r) = r.1
/-- The decoder computed from a supplied section.  Definitionally
    `A ∘ choose`; no choice principle is invoked. -/
def decoderOfSection (R : X → Y) (A : X → Z) (s : RealizedSection R) :
    Image R → Z := fun r => A (s.choose r)
/-- Constructive factorization: supplied section + fiber-constancy proof
    gives a decoder that decodes.  The section alone does *not* decode:
    without fiber-constancy `A (choose r)` depends on the chosen preimage. -/
theorem decodes_of_section {R : X → Y} {A : X → Z} (s : RealizedSection R)
    (hconst : FiberConstant R A) : Decodes R A (decoderOfSection R A s) := by
  intro x
  apply hconst
  rw [s.realizes]
  rfl
theorem factors_of_section {R : X → Y} {A : X → Z} (s : RealizedSection R)
    (hconst : FiberConstant R A) : Factors R A :=
  ⟨decoderOfSection R A s, decodes_of_section s hconst⟩
/-- With a supplied section, fiber-constancy is *constructively*
    equivalent to decoder existence (both directions are computations /
    proof transformations; contrast the classical theorem above). -/
theorem fiberConstant_iff_factors_of_section {R : X → Y} {A : X → Z}
    (s : RealizedSection R) :
    FiberConstant R A ↔ ∃ d, Decodes R A d ∧ ∀ e, Decodes R A e → e = d := by
  constructor
  · intro h
    exact ⟨decoderOfSection R A s, decodes_of_section s h,
      fun e he => decoder_unique R A e _ he (decodes_of_section s h)⟩
  · rintro ⟨d, hd, -⟩ a b hab
    exact (hd a).symm.trans ((congrArg d (Subtype.ext hab)).trans (hd b))
/-- Two supplied sections give the same decoder under fiber-constancy:
    the decoder does not depend on the chosen preimages. -/
theorem decoderOfSection_independent {R : X → Y} {A : X → Z}
    (s t : RealizedSection R) (hconst : FiberConstant R A) :
    decoderOfSection R A s = decoderOfSection R A t :=
  decoder_unique R A _ _ (decodes_of_section s hconst)
    (decodes_of_section t hconst)
/-- ADMITTED factorization: decoder and correctness taken as supplied
    hypothesis data.  This is not a check; whoever supplies the bundle
    is trusted for `decodes`.  Its only theorem content is uniqueness. -/
structure AdmittedFactorization (R : X → Y) (A : X → Z) where
  decoder : Image R → Z
  decodes : Decodes R A decoder
theorem AdmittedFactorization.unique {R : X → Y} {A : X → Z}
    (f : AdmittedFactorization R A) {e : Image R → Z}
    (he : Decodes R A e) : e = f.decoder :=
  decoder_unique R A e f.decoder he f.decodes
/-- CHECKED fiber-constancy over an explicit finite enumeration:
    recomputed by `Bool` evaluation, not admitted. -/
def checkFiberConstant [DecidableEq Y] [DecidableEq Z]
    (R : X → Y) (A : X → Z) (xs : List X) : Bool :=
  xs.all fun a => xs.all fun b => decide (R a = R b → A a = A b)
theorem checkFiberConstant_sound [DecidableEq Y] [DecidableEq Z]
    {R : X → Y} {A : X → Z} {xs : List X}
    (h : checkFiberConstant R A xs = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, R a = R b → A a = A b := by
  intro a ha b hb hab
  have h1 := (List.all_eq_true.mp h) a ha
  have h2 := (List.all_eq_true.mp h1) b hb
  exact of_decide_eq_true h2 hab
theorem checkFiberConstant_complete [DecidableEq Y] [DecidableEq Z]
    {R : X → Y} {A : X → Z} {xs : List X}
    (h : ∀ a ∈ xs, ∀ b ∈ xs, R a = R b → A a = A b) :
    checkFiberConstant R A xs = true := by
  unfold checkFiberConstant
  rw [List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb
  exact decide_eq_true (h a ha b hb)
/-- Checked + supplied section + explicit coverage ⇒ decoding decoder.
    Each ingredient is named; none is silently manufactured. -/
theorem decodes_of_checked [DecidableEq Y] [DecidableEq Z]
    {R : X → Y} {A : X → Z} (s : RealizedSection R) {xs : List X}
    (hcheck : checkFiberConstant R A xs = true)
    (hcover : ∀ x, x ∈ xs) : Decodes R A (decoderOfSection R A s) :=
  decodes_of_section s (fun a b hab =>
    checkFiberConstant_sound hcheck a (hcover a) b (hcover b) hab)
/-- Concrete supplied section: first projection, choosing `(n, 0)`. -/
def fstSection : RealizedSection (Prod.fst : Nat × Nat → Nat) where
  choose r := (r.1, 0)
  realizes _r := rfl
example : decoderOfSection _ (fun p : Nat × Nat => p.1 + 1) fstSection
    (Image.of _ (3, 9)) = 4 := rfl

/-! ## Fixture
Source: `SymbolGame.ProjectionFixture`: a constant report obstructs the query;
extending the report with the query itself removes that obstruction but still hides point identity. -/
inductive Point where | first | second | third
  deriving DecidableEq, Repr
def fixtureReport (_ : Point) : Unit := ()
def fixtureQuery : Point → Bool
  | .first | .second => false
  | .third => true
theorem fixture_obstructed :
    ObstructionAt fixtureReport fixtureQuery .first .third := by
  refine ⟨by decide, rfl, by decide⟩
theorem fixture_not_factors : ¬ Factors fixtureReport fixtureQuery := fun h => obstruction_excludes_decoder fixture_obstructed h
def fixtureExtended (p : Point) : Unit × Bool := (fixtureReport p, fixtureQuery p)
theorem fixture_extended_decodes : FiberConstant fixtureExtended fixtureQuery := fun _ _ h => congrArg Prod.snd h
theorem fixture_extended_hides_identity :
    ObstructionAt fixtureExtended id .first .second := ⟨by decide, rfl, by decide⟩
end Ana051
