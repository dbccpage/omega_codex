import AnomalonV000.TreewidthGluing

/-! F503. Bottom-up separator support before top-down gluing.
Tables can include dead rows. Failure concerns the supplied tables, so using it
to refute a CSP requires completeness of those tables for the CSP. -/
namespace AnomalonV000.TreewidthGluing

variable {n : Nat} {V : Type} [DecidableEq V]

def supported (b : List (Fin n)) (cs : List (TDNode n V)) (s : Fin n → V) : Bool :=
  cs.all fun c => c.sols.any (agreeOnB (sepBag b c.bag) s)

theorem supported_iff (b : List (Fin n)) (cs : List (TDNode n V)) (s : Fin n → V) :
    supported b cs s = true ↔
      ∀ c ∈ cs, ∃ r ∈ c.sols, agreeOn (sepBag b c.bag) s r := by
  simp [supported, List.all_eq_true, List.any_eq_true, agreeOnB_iff]

def prune : TDNode n V → TDNode n V
  | .node b ss cs =>
    let ds := cs.map prune
    .node b (ss.filter (supported b ds)) ds

@[simp] theorem prune_bag (t : TDNode n V) : (prune t).bag = t.bag := by
  cases t
  simp [prune, TDNode.bag]

theorem vars_prune (t : TDNode n V) (v : Fin n) :
    SubtreeVars (prune t) v → SubtreeVars t v := by
  induction t using prune.induct with
  | case1 b ss cs ih =>
    rw [prune]
    intro h
    cases h with
    | here h => exact .here h
    | child hc hv =>
      obtain ⟨c, hc0, rfl⟩ := List.mem_map.mp hc
      exact .child hc0 (ih c hc0 hv)

theorem rip_prune (t : TDNode n V) (h : HasRIP t) : HasRIP (prune t) := by
  induction t using prune.induct with
  | case1 b ss cs ih =>
    rw [prune, HasRIP]
    rw [HasRIP] at h
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi hj hij v h₁ h₂
      rw [List.getElem_map] at h₁ h₂
      exact h.1 i j (by simpa using hi) (by simpa using hj) hij v
        (vars_prune _ _ h₁) (vars_prune _ _ h₂)
    · intro d hd v hv hvd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      rw [prune_bag]
      exact h.2.1 c hc v hv (vars_prune c v hvd)
    · intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact ih c hc (h.2.2 c hc)

theorem prune_arc (t : TDNode n V) (h : (prune t).sols ≠ []) :
    IsTDArcConsistent (prune t) := by
  induction t using prune.induct with
  | case1 b ss cs ih =>
    rw [prune, IsTDArcConsistent]
    refine ⟨by simpa only [prune, TDNode.sols] using h, ?_⟩
    intro s hs d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    have hex := (supported_iff ..).mp (List.mem_filter.mp hs).2 (prune c)
      (List.mem_map_of_mem hc)
    obtain ⟨r, hr, _⟩ := id hex
    exact ⟨ih c hc (List.ne_nil_of_mem hr), hex⟩

omit [DecidableEq V] in
theorem valid_root {t : TDNode n V} {g : Fin n → V} (h : AllBagsValid t g) :
    ∃ s ∈ t.sols, agreeOn t.bag g s := by
  cases t
  rw [AllBagsValid] at h
  exact h.1

theorem valid_prune (t : TDNode n V) (g : Fin n → V) :
    AllBagsValid (prune t) g ↔ AllBagsValid t g := by
  induction t using prune.induct with
  | case1 b ss cs ih =>
    rw [prune, AllBagsValid, AllBagsValid]
    constructor
    · rintro ⟨⟨s, hs, ha⟩, hall⟩
      exact ⟨⟨s, (List.mem_filter.mp hs).1, ha⟩,
        fun c hc => (ih c hc).mp (hall _ (List.mem_map_of_mem hc))⟩
    · rintro ⟨⟨s, hs, ha⟩, hall⟩
      have hg : ∀ d ∈ cs.map prune, AllBagsValid d g := by
        intro d hd
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
        exact (ih c hc).mpr (hall c hc)
      refine ⟨⟨s, List.mem_filter.mpr ⟨hs, (supported_iff ..).mpr ?_⟩, ha⟩, hg⟩
      intro d hd
      obtain ⟨r, hr, har⟩ := valid_root (hg d hd)
      refine ⟨r, hr, ?_⟩
      intro v hv
      have hm := (mem_sepBag_iff ..).mp hv
      exact (ha v hm.1).symm.trans (har v hm.2)

def solveTD (t : TDNode n V) := glueTD (prune t)

theorem solveTD_spec (t : TDNode n V) (h : HasRIP t) :
    match solveTD t with
    | none => ¬ ∃ g, AllBagsValid t g
    | some g => AllBagsValid t g := by
  unfold solveTD
  by_cases he : (prune t).sols = []
  · have hn : glueTD (prune t) = none := by
      revert he
      cases prune t with
      | node b ss cs =>
        change ss = [] → _
        rintro rfl
        rfl
    rw [hn]
    rintro ⟨g, hg⟩
    obtain ⟨s, hs, _⟩ := valid_root ((valid_prune t g).mpr hg)
    exact List.ne_nil_of_mem hs he
  · obtain ⟨g, hsol, hg⟩ := arcConsistent_glueTD_valid _ (rip_prune t h) (prune_arc t he)
    rw [hsol]
    exact (valid_prune t g).mp hg

/-- Coverage may be witnessed below the root. -/
def Covered (u w : Fin n) (R : V → V → Prop) : TDNode n V → Prop
  | .node b ss cs =>
    (u ∈ b ∧ w ∈ b ∧ ∀ s ∈ ss, R (s u) (s w)) ∨ ∃ c, ∃ _ : c ∈ cs, Covered u w R c

omit [DecidableEq V] in
theorem covered_valid {t : TDNode n V} {g : Fin n → V} {u w : Fin n} {R : V → V → Prop}
    (hc : Covered u w R t) (hg : AllBagsValid t g) : R (g u) (g w) := by
  induction t using Covered.induct with
  | case1 b ss cs ih =>
    rw [Covered] at hc
    rcases hc with here | ⟨c, hc, he⟩
    · exact edge_constraints_satisfied_of_allBagsValid _ g u w R hg here
    · rw [AllBagsValid] at hg
      exact ih c hc he (hg.2 c hc)

/-- An outer none rejects an oversized decomposition. Only inner none
certifies incompatible tables, on the running intersection terms. -/
def solveBounded (k : Nat) (t : TDNode n V) : Option (Option (Fin n → V)) :=
  if maxBagSize t ≤ k + 1 then some (solveTD t) else none

theorem bounded_spec (k : Nat) (t : TDNode n V) (hr : HasRIP t) :
    match solveBounded k t with
    | none => ¬ HasWidthBound k t
    | some none => ¬ ∃ g, AllBagsValid t g
    | some (some g) => HasWidthBound k t ∧ AllBagsValid t g ∧
        ∀ u w R, Covered u w R t → R (g u) (g w) := by
  have hs := solveTD_spec t hr
  unfold solveBounded
  by_cases hk : maxBagSize t ≤ k + 1
  · rw [ite_eq_left hk]
    cases he : solveTD t <;> rw [he] at hs
    case none => exact hs
    case some g => exact ⟨hk, hs, fun _ _ _ hc => covered_valid hc hs⟩
  · rw [ite_eq_right hk]
    exact hk
/-- A greedy first row fails, even though a later row has a valid extension. -/
theorem dead_first_row :
    let t : TDNode 1 Bool := .node [0] [fun _ => false, fun _ => true]
      [.node [0] [fun _ => true] []]
    glueTD t = none ∧ (solveTD t).map (fun g => g 0) = some true := by
  simp only [solveTD, prune, List.map_cons, List.map_nil]
  exact ⟨rfl, rfl⟩

/-- Generate the separator table from the two path constraints, then
impose the closing edge. The inconsistent table is computed. -/
def triangleRows (close : Bool) : List (Fin 3 → Bool) :=
  [false, true].map (fun a i => if i.val = 1 then !a else a) |>.filter
    (fun s => !close || s 2 != s 0)

theorem triangle_rows_complete (close : Bool) (s : Fin 3 → Bool) :
    s ∈ triangleRows close ↔ s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ (close = true → s 2 ≠ s 0) := by
  unfold triangleRows
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨a, _, rfl⟩, h⟩
    cases close <;> cases a <;> simp_all
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨s 0, by cases s 0 <;> simp, ?_⟩, by cases close <;> simp_all⟩
    have eq : s 0 = s 2 := by cases e₀ : s 0 <;> cases e₁ : s 1 <;> cases e₂ : s 2 <;> simp_all
    have ne : (!s 0) = s 1 := by cases e₀ : s 0 <;> cases e₁ : s 1 <;> cases e₂ : s 2 <;> simp_all
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact ne
    | ⟨2, _⟩ => exact eq

theorem triangle_closed_rejected :
    solveBounded 2 (.node [0, 1, 2] (triangleRows true) []) = some none := by
  simp only [solveBounded, solveTD, prune, List.map_nil]
  rfl

end AnomalonV000.TreewidthGluing
