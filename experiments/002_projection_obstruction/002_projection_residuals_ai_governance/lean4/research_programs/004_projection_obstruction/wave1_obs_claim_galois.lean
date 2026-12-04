/-
  WAVE1-B — Probe ↔ claim Galois (OBS-PROG D2), aligned with CGOC Setting G4.

  Naming layer over the CGOC `Theory` / `bS` connection:
    Obs M d S  := bS M d S          -- congruence from a probe subfamily
    Cl  M d E  := Theory M d E      -- probes (claims of probe shape) respected by E

  Plus: claim-maps `f : X → Y` via StableClaim / kerF; faithful degeneracy fence.

  AuthorityEffect: None. Mathlib-free. Does not enlarge CGOC roots.
-/
import «004_cgoc_galois»
import «004_wgoc_factorization»

namespace Wave1

open PCC WGOC CGOC

universe u v w uI y

variable {C : Type u} {X : Type v} {I : Type uI} {O : I → Type w}

/-! ## Obs / Cl (subfamily form — CGOC carriers) -/

/-- Observer congruence induced by a probe subfamily (CGOC `bS`). -/
abbrev Obs (M : MAction C X) (d : (i : I) → X → O i) (S : I → Prop) :
    X → X → Prop :=
  bS M d S

/-- Theory of an observer: which admitted probes it already respects (CGOC `Theory`). -/
abbrev Cl (M : MAction C X) (d : (i : I) → X → O i) (E : X → X → Prop) :
    I → Prop :=
  Theory M d E

/-- **D2 (Galois).** Probe-subfamily inclusion vs observer refinement.
Identical content to CGOC `galois` (binder reshuffling; honesty note there). -/
theorem obs_cl_galois (M : MAction C X) (d : (i : I) → X → O i)
    (S : I → Prop) (E : X → X → Prop) :
    SubF S (Cl M d E) ↔ Sub E (Obs M d S) :=
  galois M d S E

/-- Closure on the probe side: `cl S = Cl (Obs S)`. -/
theorem cl_eq_Cl_Obs (M : MAction C X) (d : (i : I) → X → O i) (S : I → Prop) :
    EqF (cl M d S) (Cl M d (Obs M d S)) :=
  fun _ => Iff.rfl

/-- Extensivity / mono / idem of `cl` re-cited as D2 packaging. -/
theorem cl_extensive' (M : MAction C X) (d : (i : I) → X → O i) (S : I → Prop) :
    SubF S (cl M d S) :=
  cl_extensive M d S

theorem cl_mono' (M : MAction C X) (d : (i : I) → X → O i)
    {S T : I → Prop} (h : SubF S T) : SubF (cl M d S) (cl M d T) :=
  cl_mono M d h

theorem cl_idem' (M : MAction C X) (d : (i : I) → X → O i) (S : I → Prop) :
    EqF (cl M d (cl M d S)) (cl M d S) :=
  cl_idem M d S

/-- Fixed-point form: `S` is closed (`SubF (cl S) S` + extensive) iff
`EqF S (cl S)` when we also have the other inclusion from extensivity. -/
theorem cl_fixed_iff (M : MAction C X) (d : (i : I) → X → O i) (S : I → Prop) :
    EqF S (cl M d S) ↔ SubF (cl M d S) S := by
  constructor
  · intro h i hi
    exact (h i).mpr hi
  · intro h i
    constructor
    · intro hi
      exact cl_extensive M d S i hi
    · exact h i

/-! ## Claim maps (StableClaim form) -/

/-- A claim-map is stable for the full observer exactly when it factors
through `QI` (WGOC AFa), equivalently `Sub (bI) (kerF f)`. -/
theorem claim_stable_iff_sub_bI (M : MAction C X) (d : (i : I) → X → O i)
    {Y : Type y} (f : X → Y) :
    StableClaim M d f ↔ Sub (bI M d) (kerF f) :=
  Iff.rfl

/-- Full-universe Obs is bI (CGOC). -/
theorem Obs_univ_eq_bI (M : MAction C X) (d : (i : I) → X → O i) :
    RelEq (Obs M d (fun _ => True)) (bI M d) :=
  bS_univ_eq_bI M d

/-! ## Faithful-observer degeneracy fence (OBS D2 no-go check) -/

open Amp3

/-- **D2 boundary.** On a faithful observer, every claim-map is stable
(`Amp3.every_claim_stable`). So the claim-side "closed set" at the full
observer is **all maps** — the Galois connection is not a promotion gate. -/
theorem faithful_claim_side_degenerate :
    ∀ {Y : Type} (f : Fin 3 → Y), StableClaim M probe f :=
  fun f => every_claim_stable f

/-- Same degeneracy as total stability ↔ faithfulness (WGOC AFg). -/
theorem total_stable_iff_faithful_wave1 (M' : MAction C X)
    (d' : (i : I) → X → O i) :
    (∀ {Y : Type v} (f : X → Y), StableClaim M' d' f) ↔
      (∀ x y : X, qI M' d' x = qI M' d' y → x = y) :=
  stable_total_iff_faithful M' d'

end Wave1
