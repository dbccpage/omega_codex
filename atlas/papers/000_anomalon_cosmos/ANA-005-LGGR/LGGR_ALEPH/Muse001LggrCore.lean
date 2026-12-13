/-!
# LggrCore — reconstruction experiment, NOT a canonical owner (MUSE-002)

MUSE-001 absorption slice. Init only; no Mathlib, no axioms beyond core.
MUSE-002 reconciliation: every declaration here duplicates a
statement-verified Aleph owner except possibly `mass`/`mass_eq_zero_iff`
in this exact List Int form (see LGGR_RECONCILIATION_MUSE002.md).
Do not aggregate-import; canonical owners are Aleph.Obstruction,
Aleph.Refinement, Aleph.JointReports, LggrVIII, LggrISignedBalance,
LggrIZeroGate.

Terms: holds_on an explicitly supplied carrier `X`, a report `π : X → R`
and a demand `N : X → A` with independent codomains. No ambient container,
no global observer: `X` is supplied per construction and never elevated.

What this module derives from the elementary obstruction pattern
`O π N a b ↔ π a = π b ∧ N a ≠ N b`:

* obstruction blocks factorization (no decoder from report alone);
* deterministic postprocessing preserves obstruction (blind spots persist);
* refinement can remove a named collision; joint report admits a decoder;
* restriction preserves a witnessed collision inside the smaller carrier;
* Boolean evaluator defect trichotomy (Δ = E_g − E₁E₂ ∈ {−1,0,1},
  zero includes joint rejection — a distinction kept, not collapsed);
* signed aggregate cancellation (ΣΔ = 0 does not imply pointwise zero);
* absolute mass M = Σ|Δ| vanishes iff every defect vanishes
  (the Vol III criterion, here over `List Int`).

What it deliberately does not claim: absence of a collision does not
construct a decoder; the levels (no-collision / fiber constancy /
descent onto realized reports / extension to all report values) are
distinct, and the empty source refutes the choice framing
(`Aleph.Obstruction.empty_source_no_factors`); metric,
linear, completion, and probabilistic LGGR layers (Vol IV–VIII) need
structure beyond this file and are registered as obstructions, not
imported. AuthorityEffect: None.
-/

namespace LggrCore

variable {X R A : Type}

/-- The elementary obstruction: same report, different demanded answer. -/
def O (π : X → R) (N : X → A) (a b : X) : Prop :=
  π a = π b ∧ N a ≠ N b

/-- The demand factors through the report: a decoder exists. -/
def Factors (π : X → R) (N : X → A) : Prop :=
  ∃ f : R → A, ∀ x, N x = f (π x)

/-- A witnessed obstruction blocks every decoder. -/
theorem obstruction_blocks_factors {π : X → R} {N : X → A} {a b : X}
    (h : O π N a b) : ¬ Factors π N := by
  rintro ⟨f, hf⟩
  exact h.2 (by rw [hf a, hf b, h.1])

/-- Factorization excludes every collision (converse direction, free). -/
theorem factors_no_obstruction {π : X → R} {N : X → A}
    (h : Factors π N) (a b : X) : ¬ O π N a b :=
  fun ho => obstruction_blocks_factors ho h

/-- Deterministic postprocessing of the report preserves the obstruction:
    blind spots survive any function of the report alone (Vol VI headline,
    set-level form). -/
theorem postprocess_preserves {π : X → R} {N : X → A} {a b : X}
    (g : R → R) (h : O π N a b) : O (g ∘ π) N a b :=
  ⟨by simp [h.1], h.2⟩

/-- Postprocessing the demand can destroy the obstruction (cancellation
    at the level of answers): stated as a counterexample shape, not a law.
    With constant postprocessing every collision vanishes while the
    original demand still differs. -/
theorem demand_postprocess_can_hide {π : X → R} {N : X → A} {a b : X}
    (_h : O π N a b) (c : A) : ¬ O π (fun _ => c) a b :=
  fun ho => ho.2 rfl

/-- Refinement: pairing the report with an extra coordinate. -/
def Refine (π : X → R) (q : X → A) : X → R × A :=
  fun x => (π x, q x)

/-- The joint report (report paired with the demand itself) admits the
    decoder `Prod.snd`. Correction (MUSE-002): this is the LEAST
    distinguishing refinement (`Aleph.Refinement.joint_least`), not
    maximal; least separation is distinct from minimum encoding or
    acquisition cost. -/
theorem joint_factors (π : X → R) (N : X → A) :
    Factors (Refine π N) N :=
  ⟨Prod.snd, fun _ => rfl⟩

/-- A refinement resolves a named collision iff it separates the pair:
    if the extra coordinate differs on `a, b`, the refined report has no
    obstruction at that pair. -/
theorem refine_separates {π : X → R} {N : X → A} {q : X → A} {a b : X}
    (hq : q a ≠ q b) : ¬ O (Refine π q) N a b := by
  rintro ⟨hrep, -⟩
  exact hq (congrArg Prod.snd hrep)

/-- An inadequate refinement (constant extra coordinate) resolves nothing. -/
theorem refine_constant_fails {π : X → R} {N : X → A} {a b : X}
    (h : O π N a b) (c : A) : O (Refine π (fun _ => c)) N a b :=
  ⟨by simp [Refine, h.1], h.2⟩

/-- Restriction: a collision inside a subtype is a collision on the
    carrier, and a collision of carrier points lying in the subtype
    restricts. Witnesses survive restriction; absence does not extend. -/
theorem obstruction_restrict {π : X → R} {N : X → A} {p : X → Prop}
    {a b : Subtype p} (h : O (fun x : Subtype p => π x.1)
      (fun x : Subtype p => N x.1) a b) : O π N a.1 b.1 := h

/-- Combining observers: the joint report of two reports has an
    obstruction only if each report separately collides. Contrapositive:
    one separating observer resolves the pair. -/
theorem joint_obstruction_iff {π₁ π₂ : X → R} {N : X → A} {a b : X} :
    O (fun x => (π₁ x, π₂ x)) N a b ↔ O π₁ N a b ∧ O π₂ N a b := by
  constructor
  · rintro ⟨hrep, hN⟩
    exact ⟨⟨congrArg Prod.fst hrep, hN⟩, ⟨congrArg Prod.snd hrep, hN⟩⟩
  · rintro ⟨⟨h1, hN⟩, ⟨h2, -⟩⟩
    exact ⟨by simp [h1, h2], hN⟩

/-! ## Boolean evaluator defect (Vol I–III, set-level core) -/

/-- Evaluator defect Δ = E_g − E₁·E₂ over integers, verdicts in {0,1}. -/
def defect (e₁ e₂ eg : Int) : Int := eg - e₁ * e₂

/-- Trichotomy on the eight verdict triples: Δ ∈ {−1, 0, 1}, with
    Δ = −1 exactly at local-green/global-red (1,1,0), and Δ = 0 including
    joint rejection (0,0,0) and (0,1,0)/(1,0,0). Zero defect is agreement
    with the product, not acceptance — the distinction is load-bearing. -/
theorem defect_trichotomy {e₁ e₂ eg : Int}
    (h₁ : e₁ = 0 ∨ e₁ = 1) (h₂ : e₂ = 0 ∨ e₂ = 1) (hg : eg = 0 ∨ eg = 1) :
    defect e₁ e₂ eg = -1 ∨ defect e₁ e₂ eg = 0 ∨ defect e₁ e₂ eg = 1 := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases hg with rfl | rfl <;> decide

/-- Local green, global red: the minimal LGGR witness. -/
theorem local_green_global_red : defect 1 1 0 = -1 := rfl

/-- Joint rejection has zero defect: green-by-agreement is not acceptance. -/
theorem joint_rejection_zero : defect 0 0 0 = 0 := rfl

/-- Signed aggregate cancellation: defects +1 and −1 sum to zero while
    neither vanishes. Zero aggregate signed defect does not imply
    pointwise agreement. -/
theorem signed_cancellation :
    defect 0 0 1 + defect 1 1 0 = 0 ∧ defect 0 0 1 ≠ 0 ∧ defect 1 1 0 ≠ 0 := by
  decide

/-! ## Absolute mass (Vol III M criterion, finite form) -/

/-- M = Σ|Δ| over a finite list of integer defects, as a natural. -/
def mass : List Int → Nat
  | [] => 0
  | d :: ds => d.natAbs + mass ds

/-- M = 0 iff every defect is zero: the pointwise criterion that the
    signed aggregate cannot supply. -/
theorem mass_eq_zero_iff : ∀ ds : List Int,
    mass ds = 0 ↔ ∀ d ∈ ds, d = 0
  | [] => ⟨fun _ d hd => (List.not_mem_nil hd).elim, fun _ => rfl⟩
  | d :: ds => by
      have ih := mass_eq_zero_iff ds
      constructor
      · intro h x hx
        have hsum : d.natAbs + mass ds = 0 := h
        have hd0 : d.natAbs = 0 := (Nat.add_eq_zero_iff.mp hsum).1
        have hds : mass ds = 0 := (Nat.add_eq_zero_iff.mp hsum).2
        cases hx with
        | head => exact Int.natAbs_eq_zero.mp hd0
        | tail _ hx => exact (ih.mp hds) x hx
      · intro h
        have hd : d = 0 := h d (List.Mem.head ds)
        have hds : mass ds = 0 :=
          ih.mpr (fun x hx => h x (List.Mem.tail d hx))
        show d.natAbs + mass ds = 0
        have : (0:Int).natAbs = 0 := rfl
        calc d.natAbs + mass ds = 0 + 0 := by rw [hd, hds, this]
          _ = 0 := rfl

/-- The signed sum can vanish with positive mass: the two aggregates are
    different quantities, with a finite witness. -/
theorem signed_zero_mass_positive :
    (defect 0 0 1 + defect 1 1 0 = 0) ∧ mass [defect 0 0 1, defect 1 1 0] = 2 := by
  decide

end LggrCore

#print axioms LggrCore.obstruction_blocks_factors
#print axioms LggrCore.postprocess_preserves
#print axioms LggrCore.joint_factors
#print axioms LggrCore.joint_obstruction_iff
#print axioms LggrCore.defect_trichotomy
#print axioms LggrCore.mass_eq_zero_iff
