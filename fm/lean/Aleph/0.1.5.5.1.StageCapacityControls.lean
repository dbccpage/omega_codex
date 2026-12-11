import Aleph.«0.1.5.5.0.LiftSchedules»

/-! Zero-cost changes of report, unary words and finite schedule controls on the Aleph stage contracts. -/
set_option autoImplicit false

namespace Anomalon.Stages
abbrev Stage (X : Type) := Aleph.ReportCapacity.Stage.{0, 0} X
abbrev LawfulLift {X : Type} (S T : Stage X) := Aleph.ReportCapacity.LawfulLift S T

theorem LawfulLift.sectionLaw {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') (e : S.Expr) : l.retract (l.embed e) = some e :=
  Aleph.LiftSchedules.lawfulLift_sectionLaw l e

theorem LawfulLift.embed_inj {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') {a b : S.Expr} (h : l.embed a = l.embed b) : a = b :=
  Aleph.LiftSchedules.lawfulLift_embed_inj l h

theorem LawfulLift.retract_off_image_none {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') (e' : S'.Expr) (hOut : ∀ e, l.embed e ≠ e') :
    l.retract e' = none :=
  Aleph.LiftSchedules.lawfulLift_retract_off_image_none l e' hOut

theorem LawfulLift.preservesPrior {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') (x y : X) (hSep : S.rep x ≠ S.rep y) :
    S'.rep x ≠ S'.rep y :=
  Aleph.LiftSchedules.lawfulLift_preservesPrior l x y hSep

theorem LawfulLift.zeroCost_subsingleton {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') (hz : l.addedGlyphs = 0)
    (h : ∀ a b : S.Expr, a = b) (a b : S'.Expr) : a = b := by
  obtain ⟨x, rfl⟩ := l.zeroCost_surj hz a
  obtain ⟨y, rfl⟩ := l.zeroCost_surj hz b
  exact congrArg l.embed (h x y)

theorem no_zeroCost_lift_unit_to_bool {X : Type} (S S' : Stage X)
    (hS : S.Expr = Unit) (hS' : S'.Expr = Bool) :
    ¬ ∃ l : LawfulLift S S', l.addedGlyphs = 0 :=
  Aleph.LiftSchedules.no_zeroCost_lift_unit_to_bool S S' hS hS'

theorem sum_inl_not_surjective {E Y : Type} (e : E) (y : Y) :
    ¬ ∀ z : E ⊕ (E × Y), ∃ a : E, Sum.inl a = z :=
  Aleph.LiftSchedules.oracle_sum_cheat_blocked_by_zeroCost_surj e y

abbrev Resolves {X Y : Type} (need : X → Y) (S : Stage X) := Aleph.ReportCapacity.Resolves need S

-- Zero added glyphs need not mean zero new report information.
theorem zeroCost_can_gain_report_information :
    let S : Stage Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage Bool := { glyphCount := 2, Expr := Bool, rep := id }
    ∃ l : LawfulLift S S', l.addedGlyphs = 0 ∧ Resolves id S' ∧ ¬ Resolves id S := by
  obtain ⟨l, hz, hr⟩ := Aleph.LiftSchedules.rule1_elimination_nonvacuous
  exact ⟨l, hz, hr, fun h => Bool.noConfusion (h false true rfl)⟩

theorem repCompat_blocks_obstruction_resolution {X Y : Type}
    {S S' : Stage X} {need : X → Y} (l : LawfulLift S S')
    (hCompat : ∀ x, S'.rep x = l.embed (S.rep x))
    (obs : Aleph.ReportCapacity.Obstruction (⟨S.rep, need⟩ : Aleph.ReportCapacity.ReportTask X S.Expr Y)) :
    ¬ Resolves need S' :=
  Aleph.LiftSchedules.repCompat_blocks_obstruction_resolution l hCompat obs

abbrev ExtensionClass (X Y : Type) (S : Stage X) (need : X → Y) :=
  Aleph.ReportCapacity.ExtensionClass X Y S need

def ExtensionClass.CostLowerBound {X Y : Type} {S : Stage X} {need : X → Y}
    (C : ExtensionClass X Y S need) (k : Nat) : Prop :=
  ∀ (T : Stage X) (l : LawfulLift S T),
    C.Admissible T l → Resolves need T → k ≤ l.addedGlyphs

abbrev EvolutionStep {X Y : Type} (S : Stage X) (need : X → Y) (C : ExtensionClass X Y S need) :=
  Aleph.ReportCapacity.EvolutionStep S need C

theorem positive_lower_bound_excludes_zero {X Y : Type}
    {S : Stage X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k : Nat} (hk : 0 < k) (hmin : ExtensionClass.CostLowerBound C k)
    (T : Stage X) (l : LawfulLift S T) (ha : C.Admissible T l)
    (hr : Resolves need T) : l.addedGlyphs ≠ 0 :=
  Aleph.LiftSchedules.minimalLift_rules_out_zero_cost hk hmin T l ha hr

theorem minimum_cost_unique {X Y : Type}
    {S : Stage X} {need : X → Y} {C : ExtensionClass X Y S need} {k₁ k₂ : Nat}
    {T₁ T₂ : Stage X} {l₁ : LawfulLift S T₁} {l₂ : LawfulLift S T₂}
    (hc₁ : l₁.addedGlyphs = k₁) (ha₁ : C.Admissible T₁ l₁) (hr₁ : Resolves need T₁)
    (hm₁ : ExtensionClass.CostLowerBound C k₁)
    (hc₂ : l₂.addedGlyphs = k₂) (ha₂ : C.Admissible T₂ l₂) (hr₂ : Resolves need T₂)
    (hm₂ : ExtensionClass.CostLowerBound C k₂) : k₁ = k₂ :=
  Aleph.LiftSchedules.minimalLift_cost_unique hc₁ ha₁ hr₁ hm₁ hc₂ ha₂ hr₂ hm₂

abbrev HasCapacity {X : Type} (cap : Nat → Nat) (S : Stage X) := Aleph.ReportCapacity.HasCapacity cap S

theorem capacity_one_forces_subsingleton {X : Type} (S : Stage X)
    (hCount : S.glyphCount = 1) (hCap : HasCapacity id S)
    (a b : S.Expr) : a = b := by
  obtain ⟨code, hInj⟩ := hCap
  apply hInj
  apply Fin.ext
  have ha : (code a).val < S.glyphCount := (code a).isLt
  have hb : (code b).val < S.glyphCount := (code b).isLt
  have ha₁ : (code a).val < 1 := hCount ▸ ha
  have hb₁ : (code b).val < 1 := hCount ▸ hb
  have ha₀ := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha₁)
  have hb₀ := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb₁)
  exact ha₀.trans hb₀.symm

theorem two_expressions_exceed_capacity_one :
    ¬ HasCapacity id ({ glyphCount := 1, Expr := Fin 2, rep := id } : Stage (Fin 2)) := by
  intro h
  have he := capacity_one_forces_subsingleton _ rfl h ⟨0, by decide⟩ ⟨1, by decide⟩
  exact Nat.zero_ne_one (congrArg Fin.val he)

def listRep (m : Nat) : Fin m → List (Fin 1) :=
  fun i => List.replicate i.val ⟨0, by decide⟩

theorem listRep_injective (m : Nat) (x y : Fin m) (h : listRep m x = listRep m y) :
    x = y := by
  apply Fin.ext
  have hl := congrArg List.length h
  unfold listRep at hl
  rw [List.length_replicate, List.length_replicate] at hl
  exact hl

theorem one_glyph_words_exceed_identity_capacity (m : Nat) :
    let S : Stage (Fin m) := { glyphCount := 1, Expr := List (Fin 1), rep := listRep m }
    (∀ x y, S.rep x = S.rep y → x = y) ∧ ¬ HasCapacity id S := by
  refine ⟨listRep_injective m, ?_⟩
  intro h
  have he := capacity_one_forces_subsingleton
    { glyphCount := 1, Expr := List (Fin 1), rep := listRep m } rfl h [] [⟨0, by decide⟩]
  cases he

end Anomalon.Stages

namespace Anomalon.SubsetSchedule

abbrev pow2 := Aleph.LiftSchedules.pow2
export Aleph.LiftSchedules (pow2_ge_succ S_one_forced S_two_forced S_three_range S_ge_id)
abbrev stockBacklog := Aleph.LiftSchedules.UofS
abbrev UniverseModel := Aleph.LiftSchedules.SubsetSchedule
abbrev frugal := Aleph.LiftSchedules.frugal
abbrev greedyS := Aleph.LiftSchedules.greedyS
abbrev greedy := Aleph.LiftSchedules.greedy
abbrev backlog := Aleph.LiftSchedules.U

theorem stockBacklog_positive (s : Nat) : 1 ≤ stockBacklog s := Aleph.LiftSchedules.eliminate_floor s

theorem stockBacklog_mono (a b : Nat) (h : a ≤ b) :
    stockBacklog a ≤ stockBacklog b := by
  change pow2 a - a ≤ pow2 b - b
  induction b with
  | zero =>
      have he : a = 0 := by omega
      subst a
      exact Nat.le_refl _
  | succ k ih =>
      by_cases hk : a ≤ k
      · have h1 := ih hk
        have h2 := pow2_ge_succ k
        have h3 : pow2 (k + 1) = 2 * pow2 k := rfl
        omega
      · have he : a = k + 1 := by omega
        subst a
        exact Nat.le_refl _

theorem backlog_min_frugal (u : UniverseModel) (n : Nat) :
    backlog frugal n ≤ backlog u n := Aleph.LiftSchedules.U_min_frugal u n

theorem backlog_positive (u : UniverseModel) (n : Nat) : 1 ≤ backlog u n :=
  stockBacklog_positive (u.S n)

theorem model_does_not_determine_third_stock : frugal.S 3 ≠ greedy.S 3 := by decide

private def extend {α : Type} {m : Nat} (f : Fin m → List α) : Nat → List α :=
  fun i => if h : i < m then f ⟨i, h⟩ else []

theorem finite_words_not_exhaustive {α : Type} (letter : α) (m : Nat)
    (f : Fin m → List α) : ∃ w : List α, ∀ i : Fin m, f i ≠ w := by
  refine ⟨List.replicate (Aleph.LiftSchedules.maxLen (extend f) m + 1) letter, ?_⟩
  intro i heq
  have h0 : extend f i.val = f i := by unfold extend; rw [dif_pos i.isLt]
  have h1 : (extend f i.val).length = Aleph.LiftSchedules.maxLen (extend f) m + 1 := by
    rw [h0, heq, List.length_replicate]
  have h2 := Aleph.LiftSchedules.maxLen_ge (extend f) m i.val i.isLt
  omega

-- This weaker section law has no off-image condition.
structure WeakLift (a b : Nat) where
  embed : Fin a → Fin b
  embedInj : ∀ x y, embed x = embed y → x = y
  retract : Fin b → Option (Fin a)
  retract_embed : ∀ e, retract (embed e) = some e

theorem weak_section_allows_off_image_value :
    ∃ l : WeakLift 1 2, (∀ e : Fin 1, l.embed e ≠ ⟨1, by decide⟩) ∧
      l.retract ⟨1, by decide⟩ = some ⟨0, by decide⟩ := by
  refine ⟨{
    embed := fun _ => ⟨0, by decide⟩
    embedInj := fun x y _ => Subsingleton.elim x y
    retract := fun _ => some ⟨0, by decide⟩
    retract_embed := fun e => congrArg some (Subsingleton.elim _ e)
  }, ?_, rfl⟩
  intro e h
  exact Nat.zero_ne_one (congrArg Fin.val h)

end Anomalon.SubsetSchedule
