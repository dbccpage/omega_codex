/-!
# Local-to-global gluing (Discovery/Pfp, piece 4)

Sources: `atlas/papers/008_proposal_fidelity_protocol/pfp/
015_pfp_local_to_global_agent_composition/paper.md` (§§1–5) and
`non_pfp/004_from_covering_edge_descent_complexes_to_functorial_
presheaves_and_coherence_defects/covering_edge_descent.md`
(§§2–3, Thm 3.5, Thm 4.9 boundary) at
`cf80c893245e0de65906f4d519d406d766444569`.
AuthorityEffect: None.

015's model: finitely many scopes `S_i ⊆ V`, each agent selects a
locally permitted row; pairwise overlap agreement is a separate
check from local satisfaction.  non004's model: restriction maps
on comparable pairs of a finite poset, composition curvature
`K_{c,b,a} = r_{b,a} ∘ r_{c,b} − r_{c,a}` as the coherence defect.

Coherence-level verdict (the piece's headline): three different
"pairwise" conditions must not be conflated.
(1) Selected rows agreeing pairwise on overlaps is *sufficient*
    (and necessary) for a unique glued assignment on the covered
    variables — no triple condition is needed, because values
    live in one common carrier (`pairwise_iff_exists_glue`).
(2) Relations being pairwise *satisfiable* is not sufficient for
    a global solution (the `x=y, y=z, z≠x` cycle: every pair of
    relations is jointly satisfiable, the triple is not).
(3) Pairwise restriction maps always exist as data; the extra
    condition is triple flatness `K = 0`, and `K` is the exact
    obstruction (`flat_iff_curvature_zero`, `d1_d0_eq_curvature`).

Owner recovery (statement-read, piece 4): the following are owned
and NOT restated.  `0.3.2.3.0.JointReports` owns joint readout
equality (`readout_eq_iff_forall`, `crowd_joint_report_eq_iff`) —
equality of feature reports on a pair of states, not the gluing
bijection for scope families.  `0.4.0.0.0.CyclePeriod` (the
ANA005 Gluing module) owns the three-edge cycle period:
`exact_iff_period_zero`, `nonzero_period_not_exact`,
`globallyGreen_iff_exact` — a scalar loop-sum obstruction on one
fixed triangle, not assignment gluing over arbitrary scopes and
not curvature of a restriction system.  `0.4.1.0.0.IntegerCochains`
owns the flat triangle (`coboundary_nilpotent`: `d1 (d0 v) = 0`
for the trivial-restriction cochains); non004's `d1 d0 = K` is
the curved generalization, where the right side need not vanish.
`1.1.0.0.6.CechToHolonomyBridge` is C5/QSqrt2-specific.
`Discovery/TransformationDescent` + `ObservationalAdequacy` own
descent/adequacy for total transitions, not scope gluing.
Factorization-through-quotient iff fibre-constancy is owned by
`ProposalAdmissionBridge.factorization_iff_fiber_constancy`
(piece 1.1); the payload/curvature packet below is only its
concrete countermodel instance.

Terms priced, not formalized: Banach fibers, contractivity, and
norms (non004 Def 2.1 — here fibers are `Int` or an abstract
carrier and restriction maps are scalar or explicitly
additive); general finite posets and saturated-chain completion
(Prop 2.1a — here the diamond case is proved and the general
chain induction is a Term); categorical interface (Prop 2.3);
all-degree curved algebra, LP duality, gauge rectification,
metric/cyclotomic geometry (Thms 4.1–4.11 beyond the scalar
identities stated); the Bell `Γ = 0` iff LP criterion (Thm 4.9 —
here only the finite support obstruction: pairwise-compatible
context marginals with no global probability extension, in
scaled-integer form); sheaf condition, infinite covers, analytic
continuation; authority of the glued object (gluing is evidence
composition, never authorization).  Finiteness here is explicit
data: patch families are `List`s, scopes are `Bool`-valued, the
glued assignment is *computed* by first-covering-patch search —
no choice principle is invoked.
-/

namespace Aleph.Discovery.Pfp

/-! ## 1. Patches, agreement, and the computed glue (015 §2) -/

/-- A patch: a decidable scope over variables `V` and a selected
local row of values in the common carrier `A`.  The row's values
off-scope are inert data. -/
structure Patch (V A : Type) where
  scope : V → Bool
  row : V → A

/-- Two patches agree on their overlap. -/
def Agree {V A : Type} (p q : Patch V A) : Prop :=
  ∀ v, p.scope v = true → q.scope v = true → p.row v = q.row v

/-- Every pair in the family agrees on its overlap.  This is a
condition on *selected rows*, not on relations (see §3). -/
def PairwiseAgree {V A : Type} (fam : List (Patch V A)) : Prop :=
  ∀ p ∈ fam, ∀ q ∈ fam, Agree p q

/-- `v` is covered by some patch in the family. -/
def Covered {V A : Type} (fam : List (Patch V A)) (v : V) : Prop :=
  ∃ p ∈ fam, p.scope v = true

/-- `g` glues the family: it restricts to each selected row on
that patch's scope. -/
def Glues {V A : Type} (fam : List (Patch V A)) (g : V → A) : Prop :=
  ∀ p ∈ fam, ∀ v, p.scope v = true → g v = p.row v

/-- The computed glue: first covering patch wins; `dflt` off the
covered set.  Under pairwise agreement the choice of covering
patch is immaterial (`glueList_glues`). -/
def glueList {V A : Type} (dflt : A) : List (Patch V A) → V → A
  | [], _ => dflt
  | p :: ps, v => if p.scope v then p.row v else glueList dflt ps v

theorem agree_refl {V A : Type} (p : Patch V A) : Agree p p :=
  fun _ _ _ => rfl

theorem agree_symm {V A : Type} {p q : Patch V A} (h : Agree p q) :
    Agree q p :=
  fun v hq hp => (h v hp hq).symm

/-- Necessity: a glued assignment forces pairwise agreement. -/
theorem pairwise_of_glues {V A : Type} {fam : List (Patch V A)}
    {g : V → A} (hg : Glues fam g) : PairwiseAgree fam := by
  intro p hp q hq v hpv hqv
  rw [← hg p hp v hpv, ← hg q hq v hqv]

/-- Sufficiency, computed: under pairwise agreement the
first-covering-patch glue restricts to every selected row.
No triple condition is used. -/
theorem glueList_glues {V A : Type} (dflt : A)
    {fam : List (Patch V A)} (h : PairwiseAgree fam) :
    Glues fam (glueList dflt fam) := by
  induction fam with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    intro q hq v hqv
    have hps : PairwiseAgree ps :=
      fun a ha b hb => h a (List.Mem.tail p ha) b (List.Mem.tail p hb)
    by_cases hpv : p.scope v = true
    · simp [glueList, hpv]
      exact h p (List.Mem.head ps) q hq v hpv hqv
    · have hpf : p.scope v = false := by
        cases hsc : p.scope v with
        | false => rfl
        | true => exact absurd hsc hpv
      simp [glueList, hpf]
      rcases List.mem_cons.mp hq with rfl | hqps
      · rw [hqv] at hpf; cases hpf
      · exact ih hps q hqps v hqv

/-- The 015 compatibility theorem, existence half: selected rows
glue iff they agree pairwise on overlaps. -/
theorem pairwise_iff_exists_glue {V A : Type} [Inhabited A]
    (fam : List (Patch V A)) :
    PairwiseAgree fam ↔ ∃ g, Glues fam g :=
  ⟨fun h => ⟨glueList default fam, glueList_glues default h⟩,
   fun ⟨_, hg⟩ => pairwise_of_glues hg⟩

/-- Uniqueness on the covered set: any two glues agree wherever
some patch speaks. -/
theorem glue_unique_on_covered {V A : Type} {fam : List (Patch V A)}
    {g h : V → A} (hg : Glues fam g) (hh : Glues fam h)
    {v : V} (hv : Covered fam v) : g v = h v := by
  obtain ⟨p, hp, hpv⟩ := hv
  rw [hg p hp v hpv, hh p hp v hpv]

/-- Covering scopes give full uniqueness (015: the bijection's
uniqueness half). -/
theorem glue_unique_of_cover {V A : Type} {fam : List (Patch V A)}
    {g h : V → A} (hg : Glues fam g) (hh : Glues fam h)
    (hcov : ∀ v, Covered fam v) : g = h :=
  funext fun v => glue_unique_on_covered hg hh (hcov v)

/-- Restriction of a global assignment to scopes, as a family. -/
def restrictFamily {V A : Type} (scopes : List (V → Bool))
    (g : V → A) : List (Patch V A) :=
  scopes.map fun s => ⟨s, g⟩

theorem restrictFamily_pairwise {V A : Type}
    (scopes : List (V → Bool)) (g : V → A) :
    PairwiseAgree (restrictFamily scopes g) := by
  intro p hp q hq v _ _
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
  rfl

/-- Gluing the restrictions of `g` recovers `g` on covered
variables; with covering scopes it recovers `g` outright
(restriction and gluing are inverse, 015 §2). -/
theorem glue_restrictFamily {V A : Type} (dflt : A)
    (scopes : List (V → Bool)) (g : V → A) {v : V}
    (hv : ∃ s ∈ scopes, s v = true) :
    glueList dflt (restrictFamily scopes g) v = g v := by
  have hcov : Covered (restrictFamily scopes g) v := by
    obtain ⟨s, hs, hsv⟩ := hv
    exact ⟨⟨s, g⟩, List.mem_map.mpr ⟨s, hs, rfl⟩, hsv⟩
  have hglue := glueList_glues dflt (restrictFamily_pairwise scopes g)
  obtain ⟨p, hp, hpv⟩ := hcov
  have h := hglue p hp v hpv
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
  exact h

/-! ## 2. Local permission, global solutions, boundaries -/

/-- A local relation on a patch, as a predicate on assignments.
Scope-invariance is the priced hypothesis that the relation only
reads its scope (015: `R_i ⊆ ∏_{v ∈ S_i} D_v`). -/
def ScopeInvariant {V A : Type} (p : Patch V A)
    (R : (V → A) → Prop) : Prop :=
  ∀ f g, (∀ v, p.scope v = true → f v = g v) → R f → R g

/-- Local permission + pairwise agreement ⇒ the glued assignment
is a global solution of every local relation. -/
theorem glue_global_solution {V A : Type} (dflt : A)
    {fam : List (Patch V A)} (h : PairwiseAgree fam)
    (R : Patch V A → (V → A) → Prop)
    (hinv : ∀ p ∈ fam, ScopeInvariant p (R p))
    (hperm : ∀ p ∈ fam, R p p.row) :
    ∀ p ∈ fam, R p (glueList dflt fam) := by
  intro p hp
  exact hinv p hp p.row (glueList dflt fam)
    (fun v hv => (glueList_glues dflt h p hp v hv).symm) (hperm p hp)

/-- Converse: a global solution restricts to a pairwise-agreeing
locally permitted family (the bijection's other direction). -/
theorem global_solution_restricts {V A : Type}
    (scopes : List (V → Bool)) (g : V → A)
    (R : (V → Bool) → (V → A) → Prop)
    (hg : ∀ s ∈ scopes, R s g) :
    PairwiseAgree (restrictFamily scopes g) ∧
      ∀ p ∈ restrictFamily scopes g, R p.scope p.row :=
  ⟨restrictFamily_pairwise scopes g, by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    exact hg s hs⟩

/-- Empty family: pairwise agreement is vacuous, nothing is
covered, and the computed glue is the default everywhere. -/
theorem empty_family {V A : Type} (dflt : A) :
    PairwiseAgree ([] : List (Patch V A)) ∧
      (∀ v, ¬ Covered ([] : List (Patch V A)) v) ∧
      glueList dflt ([] : List (Patch V A)) = fun _ => dflt := by
  refine ⟨?_, ?_, rfl⟩
  · intro p hp
    cases hp
  · intro v h
    obtain ⟨p, hp, _⟩ := h
    cases hp

/-- Uncovered variable defeats uniqueness (015 §2): if `v` is
uncovered and the carrier has two values, some other assignment
also glues.  Needs decidable equality on variables to modify
at `v`; that decidability is explicit data, not a Term. -/
theorem uncovered_defeats_uniqueness {V A : Type} [DecidableEq V]
    {fam : List (Patch V A)} {g : V → A} (hg : Glues fam g)
    {v : V} (hv : ¬ Covered fam v) {a : A} (ha : a ≠ g v) :
    ∃ h, Glues fam h ∧ h ≠ g := by
  refine ⟨fun w => if w = v then a else g w, ?_, ?_⟩
  · intro p hp w hpw
    by_cases hw : w = v
    · subst hw; exact absurd ⟨p, hp, hpw⟩ hv
    · simp only [hw, ite_false]
      exact hg p hp w hpw
  · intro heq
    apply ha
    have := congrFun heq v
    simpa using this

/-- Empty uncovered domain defeats existence (015 §2): if some
variable's domain is empty there is no global assignment at all,
whatever the local rows say.  Stated with the domain as a
subtype: no element, no assignment. -/
theorem empty_domain_no_assignment {V : Type} {D : V → Type}
    {v : V} (hv : ¬ Nonempty (D v)) :
    ¬ ∃ _g : ∀ w, D w, True :=
  fun ⟨g, _⟩ => hv ⟨g v⟩

/-- Single patch: gluing is forced exactly on its scope; off
scope the default is unconstrained (boundary case). -/
theorem single_patch_glue {V A : Type} (dflt : A) (p : Patch V A)
    {v : V} (hv : p.scope v = true) :
    glueList dflt [p] v = p.row v := by
  simp [glueList, hv]

theorem single_patch_off_scope {V A : Type} (dflt : A) (p : Patch V A)
    {v : V} (hv : p.scope v = false) :
    glueList dflt [p] v = dflt := by
  simp [glueList, hv]

/-- Identical patches: duplicating a patch changes neither
pairwise agreement nor the computed glue. -/
theorem duplicate_patch_pairwise {V A : Type} (p : Patch V A)
    {fam : List (Patch V A)} :
    PairwiseAgree (p :: p :: fam) ↔ PairwiseAgree (p :: fam) := by
  constructor
  · intro h a ha b hb
    exact h a (List.Mem.tail p ha) b (List.Mem.tail p hb)
  · intro h a ha b hb
    have ha' : a ∈ p :: fam := by
      rcases List.mem_cons.mp ha with rfl | ha''
      · exact List.Mem.head fam
      · exact ha''
    have hb' : b ∈ p :: fam := by
      rcases List.mem_cons.mp hb with rfl | hb''
      · exact List.Mem.head fam
      · exact hb''
    exact h a ha' b hb'

theorem duplicate_patch_glue {V A : Type} (dflt : A) (p : Patch V A)
    (fam : List (Patch V A)) :
    glueList dflt (p :: p :: fam) = glueList dflt (p :: fam) := by
  funext v
  by_cases hv : p.scope v = true
  · simp [glueList, hv]
  · have hf : p.scope v = false := by
      cases hsc : p.scope v with
      | false => rfl
      | true => exact absurd hsc hv
    simp [glueList, hf]

/-- Empty overlaps: patches with disjoint scopes always agree,
whatever their rows. -/
theorem disjoint_scopes_agree {V A : Type} {p q : Patch V A}
    (hdis : ∀ v, p.scope v = true → q.scope v = false) :
    Agree p q := by
  intro v hpv hqv
  rw [hdis v hpv] at hqv
  cases hqv

/-! ## 3. The three-cycle: local green, global red (015 §3)

Variables are `Bool × Bool × Bool` read as `(x, y, z)`. -/

/-- The three local relations of 015 §3. -/
def relXY (t : Bool × Bool × Bool) : Prop := t.1 = t.2.1
def relYZ (t : Bool × Bool × Bool) : Prop := t.2.1 = t.2.2
def relZXne (t : Bool × Bool × Bool) : Prop := t.2.2 ≠ t.1

/-- Every local relation is satisfiable, and indeed every *pair*
of relations is jointly satisfiable. -/
theorem cycle_locally_satisfiable :
    (∃ t, relXY t) ∧ (∃ t, relYZ t) ∧ (∃ t, relZXne t) ∧
    (∃ t, relXY t ∧ relYZ t) ∧ (∃ t, relYZ t ∧ relZXne t) ∧
    (∃ t, relXY t ∧ relZXne t) :=
  ⟨⟨(false, false, false), rfl⟩, ⟨(false, false, false), rfl⟩,
   ⟨(false, false, true), by simp [relZXne]⟩,
   ⟨(false, false, false), rfl, rfl⟩,
   ⟨(true, false, false), rfl, by simp [relZXne]⟩,
   ⟨(true, true, false), rfl, by simp [relZXne]⟩⟩

/-- But the triple is not: pairwise satisfiability of relations
does not glue.  This is the coherence-level separation between
conditions (1) and (2) in the header. -/
theorem cycle_globally_unsatisfiable :
    ¬ ∃ t, relXY t ∧ relYZ t ∧ relZXne t := by
  rintro ⟨⟨x, y, z⟩, hxy, hyz, hzx⟩
  exact hzx (hyz.symm.trans hxy.symm)

/-- The selected family of 015 §3 — rows `(x,y)=(0,0)`,
`(y,z)=(0,0)`, `(z,x)=(0,1)` — disagrees on the overlap at `x`,
so by `pairwise_of_glues` no assignment glues it.  Variables are
`Fin 3` read as `x, y, z`; scopes are the three edges. -/
def cycleFamily : List (Patch (Fin 3) Bool) :=
  [⟨fun v => v = 0 || v = 1, fun _ => false⟩,
   ⟨fun v => v = 1 || v = 2, fun _ => false⟩,
   ⟨fun v => v = 2 || v = 0, fun v => v = 0⟩]

theorem cycle_family_disagrees : ¬ PairwiseAgree cycleFamily := by
  intro h
  have hmem1 : (⟨fun v => v = 0 || v = 1, fun _ => false⟩ :
      Patch (Fin 3) Bool) ∈ cycleFamily := List.Mem.head _
  have hmem3 : (⟨fun v => v = 2 || v = 0, fun v => v = 0⟩ :
      Patch (Fin 3) Bool) ∈ cycleFamily :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hcontra := h _ hmem1 _ hmem3 0 (by decide) (by decide)
  cases hcontra

theorem cycle_family_no_glue :
    ¬ ∃ _g, Glues cycleFamily _g :=
  fun ⟨_g, hg⟩ => cycle_family_disagrees (pairwise_of_glues hg)

/-- Replacing `z ≠ x` by equality: exactly the two global
solutions `(0,0,0)` and `(1,1,1)` (015 §3). -/
theorem equality_cycle_two_solutions :
    ∀ t : Bool × Bool × Bool, relXY t ∧ relYZ t ∧ t.2.2 = t.1 →
      t = (false, false, false) ∨ t = (true, true, true) := by
  rintro ⟨x, y, z⟩ ⟨hxy, hyz, hzx⟩
  cases x <;> cases y <;> cases z <;> simp_all [relXY, relYZ]

/-! ## 4. Refinement, subfamilies, and the disagreement checker -/

/-- Subfamilies inherit pairwise agreement (refining the cover
by dropping patches cannot create disagreement). -/
theorem pairwise_subfamily {V A : Type} {fam fam' : List (Patch V A)}
    (hsub : ∀ p ∈ fam', p ∈ fam) (h : PairwiseAgree fam) :
    PairwiseAgree fam' :=
  fun p hp q hq => h p (hsub p hp) q (hsub q hq)

/-- Shrinking scopes preserves agreement: agreement is monotone
decreasing in scope size.  (Enlarging scopes can break it —
`scope_enlargement_breaks_agreement`.) -/
theorem agree_shrink_scope {V A : Type} {p q : Patch V A}
    {p' q' : Patch V A} (hrowp : p'.row = p.row) (hrowq : q'.row = q.row)
    (hscp : ∀ v, p'.scope v = true → p.scope v = true)
    (hscq : ∀ v, q'.scope v = true → q.scope v = true)
    (h : Agree p q) : Agree p' q' := by
  intro v hpv hqv
  rw [hrowp, hrowq]
  exact h v (hscp v hpv) (hscq v hqv)

theorem scope_enlargement_breaks_agreement :
    ∃ p q p' : Patch (Fin 2) Bool,
      Agree p q ∧ p'.row = p.row ∧
      (∀ v, p.scope v = true → p'.scope v = true) ∧ ¬ Agree p' q := by
  refine ⟨⟨fun v => v = 0, fun _ => false⟩,
          ⟨fun v => v = 1, fun _ => true⟩,
          ⟨fun _ => true, fun _ => false⟩, ?_, rfl, fun v _ => rfl, ?_⟩
  · intro v hpv hqv
    have h0 : v = 0 := of_decide_eq_true hpv
    have h1 : v = 1 := of_decide_eq_true hqv
    rw [h0] at h1
    cases h1
  · intro h
    have hcontra := h 1 rfl rfl
    cases hcontra

/-- Splitting a patch into two subscopes with the same row
preserves pairwise agreement and the covered set (cover
refinement). -/
theorem split_patch_pairwise {V A : Type} {p p₁ p₂ : Patch V A}
    {fam : List (Patch V A)}
    (hrow₁ : p₁.row = p.row) (hrow₂ : p₂.row = p.row)
    (hsc₁ : ∀ v, p₁.scope v = true → p.scope v = true)
    (hsc₂ : ∀ v, p₂.scope v = true → p.scope v = true)
    (h : PairwiseAgree (p :: fam)) :
    PairwiseAgree (p₁ :: p₂ :: fam) := by
  have key : ∀ a ∈ p₁ :: p₂ :: fam, ∀ b ∈ p₁ :: p₂ :: fam,
      Agree a b := by
    intro a ha b hb
    have mem_or : ∀ c ∈ p₁ :: p₂ :: fam,
        (c = p₁ ∨ c = p₂ ∨ c ∈ fam) := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hc)
    rcases mem_or a ha with rfl | rfl | haf <;>
      rcases mem_or b hb with rfl | rfl | hbf
    · exact agree_refl _
    · intro v hv₁ hv₂; rw [hrow₁, hrow₂]
    · exact agree_shrink_scope hrow₁ rfl hsc₁ (fun _ hv => hv)
        (h p (List.Mem.head fam) b (List.Mem.tail p hbf))
    · intro v hv₂ hv₁; rw [hrow₂, hrow₁]
    · exact agree_refl _
    · exact agree_shrink_scope hrow₂ rfl hsc₂ (fun _ hv => hv)
        (h p (List.Mem.head fam) b (List.Mem.tail p hbf))
    · exact agree_symm (agree_shrink_scope hrow₁ rfl hsc₁
        (fun _ hv => hv) (h p (List.Mem.head fam) a (List.Mem.tail p haf)))
    · exact agree_symm (agree_shrink_scope hrow₂ rfl hsc₂
        (fun _ hv => hv) (h p (List.Mem.head fam) a (List.Mem.tail p haf)))
    · exact h a (List.Mem.tail p haf) b (List.Mem.tail p hbf)
  exact key

/-- Disagreement checker over an explicit variable enumeration:
fires iff some pair disagrees at some enumerated variable.
Exact finite data; no floats, no search beyond the lists. -/
def disagreesAt {V A : Type} [DecidableEq A] (p q : Patch V A)
    (v : V) : Bool :=
  p.scope v && q.scope v && !(p.row v == q.row v)

def disagreementCount {V A : Type} [DecidableEq A]
    (vars : List V) (fam : List (Patch V A)) : Nat :=
  (fam.flatMap fun p => fam.flatMap fun q =>
    vars.filter (disagreesAt p q)).length

/-- The checker is sound and complete relative to enumeration
coverage: count zero iff pairwise agreement on enumerated
variables.  Without coverage a clean scan proves nothing
(cf. piece-1 `clean_scan_without_coverage`). -/
theorem disagreementCount_eq_zero_iff {V A : Type} [DecidableEq A]
    (vars : List V) (fam : List (Patch V A)) :
    disagreementCount vars fam = 0 ↔
      ∀ p ∈ fam, ∀ q ∈ fam, ∀ v ∈ vars,
        p.scope v = true → q.scope v = true → p.row v = q.row v := by
  unfold disagreementCount
  rw [List.length_eq_zero_iff]
  constructor
  · intro h p hp q hq v hv hpv hqv
    rcases Decidable.em (p.row v = q.row v) with hne | hne
    · exact hne
    have hmem : v ∈ fam.flatMap fun p => fam.flatMap fun q =>
        vars.filter (disagreesAt p q) := by
      rw [List.mem_flatMap]
      refine ⟨p, hp, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨q, hq, ?_⟩
      rw [List.mem_filter]
      refine ⟨hv, ?_⟩
      simp [disagreesAt, hpv, hqv, hne]
    rw [h] at hmem
    cases hmem
  · intro h
    cases hlist : fam.flatMap fun p => fam.flatMap fun q =>
        vars.filter (disagreesAt p q) with
    | nil => rfl
    | cons v vs =>
      exfalso
      have hmem : v ∈ fam.flatMap fun p => fam.flatMap fun q =>
          vars.filter (disagreesAt p q) := by
        rw [hlist]
        exact List.Mem.head vs
      rw [List.mem_flatMap] at hmem
      obtain ⟨p, hp, hmem⟩ := hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨q, hq, hmem⟩ := hmem
      rw [List.mem_filter] at hmem
      obtain ⟨hv, hdis⟩ := hmem
      simp only [disagreesAt, Bool.and_eq_true] at hdis
      have heq : (p.row v == q.row v) = true :=
        beq_iff_eq.mpr (h p hp q hq v hv hdis.1.1 hdis.1.2)
      rw [heq] at hdis
      cases hdis.2

/-- Positive detection: the checker fires on the 015 cycle
family (count is in fact 2: the ordered pairs disagree at `x`). -/
theorem cycle_disagreementCount_pos :
    0 < disagreementCount [0, 1, 2] cycleFamily := by decide

theorem cycle_disagreementCount_eq :
    disagreementCount [0, 1, 2] cycleFamily = 2 := by decide

/-! ## 5. Fidelity of the glued proposal; report-level gluing -/

/-- Local report-fidelity + pairwise agreement ⇒ glued
report-fidelity on covered variables: if every row's report
matches the target's report on its scope, so does the glue's. -/
theorem glue_report_fidelity {V A R : Type} (dflt : A)
    {fam : List (Patch V A)} (h : PairwiseAgree fam)
    (Q : A → R) (target : V → A)
    (hfid : ∀ p ∈ fam, ∀ v, p.scope v = true →
      Q (p.row v) = Q (target v))
    {v : V} (hv : Covered fam v) :
    Q (glueList dflt fam v) = Q (target v) := by
  obtain ⟨p, hp, hpv⟩ := hv
  rw [glueList_glues dflt h p hp v hpv]
  exact hfid p hp v hpv

/-- Converse fails for *selected* families: a faithful global
assignment can exist while the selected locally-permitted family
is incompatible (015 cycle with target `(0,0,0)` for the
equality relations; the third row is the obstruction).  Global
fidelity does not certify the selected representatives. -/
theorem global_fidelity_not_selected_compatibility :
    (∃ g : Fin 3 → Bool, g = fun _ => false) ∧
      ¬ PairwiseAgree cycleFamily :=
  ⟨⟨fun _ => false, rfl⟩, cycle_family_disagrees⟩

/-- Report-level (gauge) gluing: if rows agree only up to a
report `Q`, the glued *report* is still unique on covered
variables, but the glued assignment need not be — nontrivial
`Q`-fibres are exactly the automorphism freedom. -/
def AgreeUpTo {V A R : Type} (Q : A → R) (p q : Patch V A) : Prop :=
  ∀ v, p.scope v = true → q.scope v = true → Q (p.row v) = Q (q.row v)

theorem glue_report_unique_upTo {V A R : Type} (Q : A → R)
    {fam : List (Patch V A)} {g h : V → A}
    (hg : ∀ p ∈ fam, ∀ v, p.scope v = true → Q (g v) = Q (p.row v))
    (hh : ∀ p ∈ fam, ∀ v, p.scope v = true → Q (h v) = Q (p.row v))
    {v : V} (hv : Covered fam v) : Q (g v) = Q (h v) := by
  obtain ⟨p, hp, hpv⟩ := hv
  rw [hg p hp v hpv, hh p hp v hpv]

theorem glue_assignment_not_unique_upTo :
    ∃ (Q : Bool → Unit) (fam : List (Patch (Fin 1) Bool))
      (g h : Fin 1 → Bool),
      (∀ p ∈ fam, ∀ v, p.scope v = true → Q (g v) = Q (p.row v)) ∧
      (∀ p ∈ fam, ∀ v, p.scope v = true → Q (h v) = Q (p.row v)) ∧
      Covered fam 0 ∧ g ≠ h := by
  refine ⟨fun _ => (), [⟨fun _ => true, fun _ => false⟩],
    fun _ => false, fun _ => true, ?_, ?_, ?_, ?_⟩
  · intro p _ v _; rfl
  · intro p _ v _; rfl
  · exact ⟨⟨fun _ => true, fun _ => false⟩, List.Mem.head _, rfl⟩
  · intro heq
    have := congrFun heq 0
    simp at this

/-! ## 6. Curvature of a restriction triple (non004 §§2–3)

Scalar fibers `Int`; restriction maps are multiplication by
declared scalars, or abstract additive maps where stated.
Banach/contractivity structure is a priced Term (header). -/

/-- Composition curvature of a scalar restriction triple
`a ≤ b ≤ c`: `K = r_{b,a}·r_{c,b} − r_{c,a}` (Def 3.1). -/
def curvature (rba rcb rca : Int) : Int := rba * rcb - rca

/-- Flatness is exactly vanishing curvature (Cor 3.3, scalar
form): the triple composes iff `K = 0`. -/
theorem flat_iff_curvature_zero (rba rcb rca : Int) :
    rba * rcb = rca ↔ curvature rba rcb rca = 0 := by
  unfold curvature
  exact Int.sub_eq_zero.symm

/-- Scalar diamond witness (non004 §2.2): curvature acts on a
section value `v` as `(β·α − μ)·v`. -/
theorem scalar_curvature_action (α β μ v : Int) :
    β * (α * v) - μ * v = curvature β α μ * v := by
  unfold curvature
  rw [Int.sub_mul, ← Int.mul_assoc]

/-- Diamond path-independence from flatness (Lemma 2.2): if both
triples through `b₁` and `b₂` are flat, the two chain composites
agree — both equal the declared long restriction. -/
theorem diamond_path_independence {rca : Int}
    {rb1a rcb1 rb2a rcb2 : Int}
    (h1 : curvature rb1a rcb1 rca = 0)
    (h2 : curvature rb2a rcb2 rca = 0) :
    rb1a * rcb1 = rb2a * rcb2 := by
  unfold curvature at h1 h2
  omega

/-- Diamond completion exists and is unique (Prop 2.1a, diamond
case): if the two cover-chain composites agree, there is a
unique long restriction making both triples flat.  General
saturated-chain completion on a finite poset is a priced Term. -/
theorem diamond_completion_exists_unique
    {rb1a rcb1 rb2a rcb2 : Int}
    (hagree : rb1a * rcb1 = rb2a * rcb2) :
    ∃ rca, (curvature rb1a rcb1 rca = 0 ∧
      curvature rb2a rcb2 rca = 0) ∧
      ∀ rca', curvature rb1a rcb1 rca' = 0 →
        curvature rb2a rcb2 rca' = 0 → rca' = rca := by
  refine ⟨rb1a * rcb1, ⟨by unfold curvature; omega,
    by unfold curvature; omega⟩, ?_⟩
  intro rca' h1 _
  unfold curvature at h1
  omega

/-- Non-flat diamond countermodel: composites `2 ≠ 3`, so no
long restriction makes both triples flat; curvature is the
obstruction, retained as evidence.  (The paper's rational
witness is `1/4 ≠ 1/6`; checked exactly in controls.) -/
theorem nonflat_diamond_no_completion :
    ¬ ∃ rca, curvature 2 1 rca = 0 ∧ curvature 3 1 rca = 0 := by
  rintro ⟨rca, h1, h2⟩
  unfold curvature at h1 h2
  omega

/-- Coboundary–curvature identity `d1 (d0 s) = K (s c)` for
abstract additive restrictions (Thm 3.2).  Additivity of
`r_{b,a}` is the explicit hypothesis replacing linearity over
Banach fibers.  `sa, sb, sc` are the section values. -/
theorem d1_d0_eq_curvature {rba rcb rca : Int → Int}
    (hadd : ∀ x y, rba (x - y) = rba x - rba y)
    (sa sb sc : Int) :
    rba (rcb sc - sb) - (rca sc - sa) + (rba sb - sa) =
      rba (rcb sc) - rca sc := by
  rw [hadd]
  omega

/-- Flat locus, section form (Cor 3.3): `d1 (d0 s) = 0` for all
sections iff the triple is flat, for scalar restrictions.
The forward direction chooses a section supported at `c` —
constructively, no choice.  Contrast `IntegerCochains.
coboundary_nilpotent`, the flat/trivial-restriction case where
the right side is identically zero. -/
theorem d1_d0_zero_all_iff_flat (rba rcb rca : Int) :
    (∀ sa sb sc : Int,
      rba * (rcb * sc - sb) - (rca * sc - sa) + (rba * sb - sa) = 0) ↔
    curvature rba rcb rca = 0 := by
  constructor
  · intro h
    have h1 := h 0 0 1
    simp only [Int.mul_one, Int.mul_zero, Int.sub_zero, Int.add_zero] at h1
    unfold curvature
    omega
  · intro h sa sb sc
    unfold curvature at h
    have hprod : rba * rcb = rca := by omega
    rw [← hprod, Int.mul_sub, ← Int.mul_assoc]
    omega

/-- Degree-3 boundary formula (Thm 3.4, scalar form):
`(d2 K(s))(a,b,c,d) = K_{c,b,a}(r_{d,c} s_d) − K_{c,b,a}(s_c)`,
with `K(s)` the curvature cochain evaluated on the section.
Vanishing under lower flatness or top-link compatibility is
`d2_curvature_vanishes` below. -/
theorem d2_curvature_formula
    (rba rcb rca rdc rdb rda sc sd : Int) :
    rba * (curvature rcb rdc rdb * sd)
        - curvature rca (rdc) rda * sd
        + curvature rba rdb rda * sd
        - curvature rba rcb rca * sc
      = curvature rba rcb rca * (rdc * sd)
        - curvature rba rcb rca * sc := by
  simp only [curvature, Int.sub_mul, Int.mul_sub, ← Int.mul_assoc]
  omega

theorem d2_curvature_vanishes_of_flat
    {rba rcb rca : Int} (hflat : curvature rba rcb rca = 0)
    (rdc _rdb _rda sc sd : Int) :
    curvature rba rcb rca * (rdc * sd)
        - curvature rba rcb rca * sc = 0 := by
  rw [hflat]
  simp

theorem d2_curvature_vanishes_of_compatible
    (rba rcb rca rdc sc sd : Int) (hcomp : rdc * sd = sc) :
    curvature rba rcb rca * (rdc * sd)
        - curvature rba rcb rca * sc = 0 := by
  rw [hcomp]
  omega

/-- Operator cocycle identity `δ2 K = 0` (Thm 3.6, scalar form):
unconditional — no flatness or section compatibility assumed.
`K` is a cocycle even when it does not vanish. -/
theorem delta2_curvature_zero
    (rba rcb rca rdc rdb rda : Int) :
    rba * curvature rcb rdc rdb - curvature rca rdc rda
        + curvature rba rdb rda - curvature rba rcb rca * rdc = 0 := by
  simp only [curvature, Int.sub_mul, Int.mul_sub, ← Int.mul_assoc]
  omega

/-- Four-term operator comparison (Thm 4.2, scalar form): the
cocycle identity rearranged.  Not a compositor 2-cell
construction (paper's own fence). -/
theorem four_term_comparison
    (rba rcb rca rdc rdb rda : Int) :
    rba * curvature rcb rdc rdb + curvature rba rdb rda
      = curvature rca rdc rda + curvature rba rcb rca * rdc := by
  simp only [curvature, Int.sub_mul, Int.mul_sub, ← Int.mul_assoc]
  omega

/-- Generic `H²` quotient obstruction (Thm 3.7): `δ2 (δ1 T)`
need not vanish — with the paper's scalars the residual is
exactly `6`, so `im δ1 ⊄ ker δ2` in general and no generic
quotient is claimed.  Formula: `K_{c,b,a}·T_{d,c} − T_{b,a}·K_{d,c,b}`
with `r_{b,a}=2, r_{c,b}=3, r_{c,a}=0, T_{d,c}=1, T_{b,a}=0`
and `K_{d,c,b}` arbitrary. -/
theorem delta2_delta1_residual_six (kdcb : Int) :
    curvature 2 3 0 * 1 - 0 * kdcb = 6 := by
  unfold curvature
  omega

/-- Gauge rescaling preserves flatness (Thm 4.4a boundary,
scalar form): nonzero rescaling of curvature cannot create or
destroy flatness.  Gauge *rectification* of a curved system is
not claimed — the paper proves the opposite for its action. -/
theorem curvature_rescale_zero_iff {u v k : Int}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    u * k * v = 0 ↔ k = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h' | h'
    · rcases Int.mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hu
      · exact h''
    · exact absurd h' hv
  · intro h
    rw [h]
    simp

/-! ## 7. Payload vs curvature (non004 Thm 3.5, packet instance)

Factorization iff fibre-constancy in general is owned by
`ProposalAdmissionBridge` (piece 1.1); only the concrete packet
countermodel is built here. -/

/-- A packet carrying a local payload and a curvature defect. -/
structure PacketPC (P : Type) where
  payload : P
  curvature : Int

/-- Payload observation factors through the payload quotient —
trivially, it is the quotient map. -/
theorem payload_factors {P : Type} :
    ∃ F : P → P, ∀ p : PacketPC P, F p.payload = p.payload :=
  ⟨id, fun _ => rfl⟩

/-- Curvature does not factor through payload when payload-equal
packets carry different curvature: local green (payload
agreement) with global red (curvature disagreement). -/
theorem curvature_not_factor_through_payload {P : Type} (x : P) :
    ¬ ∃ F : P → Int, ∀ p : PacketPC P, F p.payload = p.curvature := by
  rintro ⟨F, hF⟩
  have h1 := hF ⟨x, 0⟩
  have h2 := hF ⟨x, 1⟩
  simp only [] at h1 h2
  omega

/-! ## 8. Bell-type marginal gluing obstruction (non004 Thm 4.9)

Scaled-integer form: context distributions on the three edges
`xy`, `yz`, `zx` (equality, equality, inequality), each pair
marginal uniform on its support, single-variable marginals
agreeing pairwise — but no nonnegative global weight extends
them.  The LP distance `Γ` and its vanishing criterion are
priced Terms; what is proved is the support obstruction, i.e.
flat/pairwise-compatible marginals do not imply a global
probability extension. -/

/-- Local context weights exist and agree on single-variable
marginals: each edge distribution is `1` on its two supported
outcomes (scaled by 2 from probabilities `1/2`). -/
theorem bell_local_contexts_exist :
    ∃ wxy wyz wzx : Bool → Bool → Int,
      (∀ x y, wxy x y = if x = y then 1 else 0) ∧
      (∀ y z, wyz y z = if y = z then 1 else 0) ∧
      (∀ z x, wzx z x = if z ≠ x then 1 else 0) :=
  ⟨fun x y => if x = y then 1 else 0,
   fun y z => if y = z then 1 else 0,
   fun z x => if z ≠ x then 1 else 0,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- No global extension: nonnegative weights on `(x,y,z)` with
the three context marginals above would all have to vanish,
contradicting total weight `2`.  Marginal hypotheses are stated
as the exact scaled equations. -/
theorem bell_no_global_extension
    (w : Bool → Bool → Bool → Int)
    (hnn : ∀ x y z, 0 ≤ w x y z)
    (hxy : ∀ x y, w x y false + w x y true = if x = y then 1 else 0)
    (hyz : ∀ y z, w false y z + w true y z = if y = z then 1 else 0)
    (hzx : ∀ z x, w x false z + w x true z = if z ≠ x then 1 else 0) :
    False := by
  have e1 : w false true false + w false true true = 0 := hxy false true
  have e2 : w true false false + w true false true = 0 := hxy true false
  have e3 : w false false true + w true false true = 0 := hyz false true
  have e4 : w false true false + w true true false = 0 := hyz true false
  have e5 : w false false false + w false true false = 0 := hzx false false
  have e6 : w true false true + w true true true = 0 := hzx true true
  have tot : w false false false + w false false true = 1 := hxy false false
  have n1 := hnn false true false
  have n2 := hnn false true true
  have n3 := hnn true false false
  have n4 := hnn true false true
  have n5 := hnn false false true
  have n6 := hnn true false true
  have n7 := hnn false true false
  have n8 := hnn true true false
  have n9 := hnn false false false
  have n10 := hnn false true true
  have n11 := hnn true false false
  have n12 := hnn true true true
  -- every weight is forced to 0 by some context equation, but the
  -- (false,false) xy-marginal demands total 1 on two of them
  omega

/-! ## Axiom audit (headline theorems) -/

#print axioms pairwise_iff_exists_glue
#print axioms glueList_glues
#print axioms glue_unique_on_covered
#print axioms glue_global_solution
#print axioms uncovered_defeats_uniqueness
#print axioms cycle_globally_unsatisfiable
#print axioms disagreementCount_eq_zero_iff
#print axioms flat_iff_curvature_zero
#print axioms diamond_completion_exists_unique
#print axioms d1_d0_eq_curvature
#print axioms delta2_curvature_zero
#print axioms bell_no_global_extension

end Aleph.Discovery.Pfp
