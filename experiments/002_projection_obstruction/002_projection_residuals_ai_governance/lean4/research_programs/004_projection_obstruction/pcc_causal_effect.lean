/-
  PCC packet — Setting E: representation-stable OPERATIONAL (contextual)
  efficacy. (The frozen brief titles this setting "causal effect"; that name
  is read as operational vocabulary only — see the TYPE FENCE below. Nothing
  in this module is typed as a causal intervention.)

  Packet: PCC-20260730. Frozen statements:
  research/proof_packets/pcc_projection_congruence_core/001_frozen_formal_statements.md

  E1  `effective_iff_not_bo`, `effective_iff_qmk_ne`
  E2  `effective_distinguishes`
  E3  `subsingleton_no_effective`

  FIREWALL (exact scope): E2 proves representation-stable OPERATIONAL efficacy
  relative to the declared context monoid `C` and protected profile `o`. It
  proves neither metaphysical substance nor the empirical truth of any
  particular causal claim; whether a given `(x, u, v, c)` quadruple obtains in
  the world is an empirical question outside this packet, and `Effective` is
  diagnostic vocabulary only (AuthorityEffect: None).

  TYPE FENCE (review round 2): `Effective` quantifies over an ARBITRARY
  context monoid, so what it captures is CONTEXTUAL/OPERATIONAL efficacy —
  future observational distinguishability. The contexts are NOT typed as
  interventions here; any properly CAUSAL reading requires a separately
  declared causal-action adapter (with its loss ledger), which this packet
  deliberately does not supply. The identifier `Effective` is the packet's
  short name for this operational notion, nothing stronger.

  AuthorityEffect: None.
-/
import «004_pcc_adequacy»

namespace PCC

universe u v w y

variable {C : Type u} {X : Type v} {O : Type w} {Y : Type y}

/-- Contexts `u, v` applied at state `x` are operationally distinguishable
when some continuation context separates their protected observations
(contextual efficacy; NOT typed as causal intervention — see TYPE FENCE). -/
def Effective (M : MAction C X) (o : X → O) (x : X) (u v : C) : Prop :=
  ∃ c : C, o (M.act c (M.act u x)) ≠ o (M.act c (M.act v x))

/-- **E1.** Effectiveness ⟺ the two context outcomes lie in distinct
`B_o` classes. (`u, v` are contexts, not typed interventions — see TYPE
FENCE.) -/
theorem effective_iff_not_bo (M : MAction C X) (o : X → O) (x : X) (u v : C) :
    Effective M o x u v ↔ ¬ bo M o (M.act u x) (M.act v x) := by
  constructor
  · intro h hb
    match h with
    | ⟨c, hc⟩ => exact hc (hb c)
  · intro h
    apply Classical.byContradiction
    intro hne
    apply h
    intro c
    apply Classical.byContradiction
    intro hoc
    exact hne ⟨c, hoc⟩

/-- **E1 (quotient form).** Effectiveness ⟺ distinct classes in `Q_o`. -/
theorem effective_iff_qmk_ne (M : MAction C X) (o : X → O) (x : X) (u v : C) :
    Effective M o x u v ↔ qmk M o (M.act u x) ≠ qmk M o (M.act v x) := by
  rw [effective_iff_not_bo]
  constructor
  · intro h hq
    exact h ((qo_eq_iff M o _ _).mp hq)
  · intro h hb
    exact h ((qo_eq_iff M o _ _).mpr hb)

/-- **E2.** Every adequate representation distinguishes operationally
effective context pairs: if `Effective o x u v`, then `p (u • x) ≠ p (v • x)`.
Firewall: this is representation-stable operational (contextual) efficacy
relative to `(C, o)` — future observational distinguishability, NOT
causality (contexts are not typed interventions; see TYPE FENCE). -/
theorem effective_distinguishes (M : MAction C X) (o : X → O) {p : X → Y}
    (had : Adequate M o p) {x : X} {u v : C}
    (he : Effective M o x u v) :
    p (M.act u x) ≠ p (M.act v x) := by
  intro hpe
  exact (effective_iff_not_bo M o x u v).mp he
    (adequate_ker_sub_bo M o had _ _ hpe)

/-- **E3.** If `Q_o` is a subsingleton, every pair of states is behaviorally
equivalent and no context pair is effective anywhere — relative to the
declared interface `(C, o)`. -/
theorem subsingleton_no_effective (M : MAction C X) (o : X → O)
    (hsub : ∀ q q' : Qo M o, q = q') :
    (∀ x y : X, bo M o x y) ∧ (∀ (x : X) (u v : C), ¬ Effective M o x u v) := by
  have hall : ∀ x y : X, bo M o x y := by
    intro x y
    exact (qo_eq_iff M o x y).mp (hsub (qmk M o x) (qmk M o y))
  refine ⟨hall, fun x u v he => ?_⟩
  exact (effective_iff_not_bo M o x u v).mp he (hall _ _)

end PCC
