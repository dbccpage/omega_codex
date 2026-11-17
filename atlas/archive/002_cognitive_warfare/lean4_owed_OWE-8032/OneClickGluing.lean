import Init.Data.List.Perm
import Init.Data.Rat.Lemmas
namespace OneClickGluing

def clickTotal (clicks : List (Bool × Bool)) : Nat :=
  clicks.countP Prod.fst + clicks.countP Prod.snd

def mutualClicks (clicks : List (Bool × Bool)) : Nat :=
  clicks.countP (fun pair => pair.1 && pair.2)

def mismatchCount (clicks : List (Bool × Bool)) : Nat :=
  clicks.countP (fun pair => Bool.xor pair.1 pair.2)

theorem one_click_balance (clicks : List (Bool × Bool)) :
    clickTotal clicks = 2 * mutualClicks clicks + mismatchCount clicks := by
  induction clicks with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨left, right⟩ := p
    cases left <;> cases right <;>
      simp [clickTotal, mutualClicks, mismatchCount] at ih ⊢ <;> omega

theorem odd_clicks_force_mismatch (clicks : List (Bool × Bool))
    (odd : clickTotal clicks % 2 = 1) : mismatchCount clicks % 2 = 1 := by
  have balance := one_click_balance clicks
  omega

def contextIncidences (contexts : List (Nat × List Nat)) : List (Nat × Nat) :=
  contexts.flatMap (fun block => block.2.map (fun ray => (block.1, ray)))

def rayIncidences (rays : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  rays.flatMap (fun ray => [(ray.2.1, ray.1), (ray.2.2, ray.1)])

def rayClicks (rays : List (Nat × Nat × Nat)) (click : Nat → Nat → Bool) :
    List (Bool × Bool) :=
  rays.map (fun ray => (click ray.2.1 ray.1, click ray.2.2 ray.1))

def OnePerContext (contexts : List (Nat × List Nat)) (click : Nat → Nat → Bool) : Prop :=
  ∀ block ∈ contexts, block.2.countP (click block.1) = 1

private theorem context_click_total (contexts : List (Nat × List Nat)) (click : Nat → Nat → Bool)
    (one : OnePerContext contexts click) :
    (contextIncidences contexts).countP (fun pair => click pair.1 pair.2) = contexts.length := by
  induction contexts with
  | nil => rfl
  | cons block rest ih =>
    have first := one block List.mem_cons_self
    have tail := ih (fun b member => one b (List.mem_cons_of_mem block member))
    rw [contextIncidences, List.flatMap_cons, List.countP_append]
    rw [List.countP_map, show rest.flatMap _ = contextIncidences rest from rfl, tail]
    change block.2.countP (click block.1) + rest.length = rest.length + 1
    omega

private theorem ray_click_total (rays : List (Nat × Nat × Nat)) (click : Nat → Nat → Bool) :
    (rayIncidences rays).countP (fun pair => click pair.1 pair.2) = clickTotal (rayClicks rays click) := by
  induction rays with
  | nil => rfl
  | cons ray rest ih =>
    rw [rayIncidences, List.flatMap_cons, List.countP_append]
    rw [show rest.flatMap _ = rayIncidences rest from rfl, ih]
    simp [clickTotal, rayClicks, List.countP_cons]
    omega

theorem one_per_context_balance (contexts : List (Nat × List Nat))
    (rays : List (Nat × Nat × Nat)) (click : Nat → Nat → Bool)
    (incidence : (contextIncidences contexts).Perm (rayIncidences rays))
    (one : OnePerContext contexts click) :
    contexts.length = 2 * mutualClicks (rayClicks rays click) + mismatchCount (rayClicks rays click) := by
  have same := incidence.countP_eq (fun pair => click pair.1 pair.2)
  rw [context_click_total contexts click one, ray_click_total rays click, one_click_balance] at same
  exact same

def archivedBases : List (Nat × List Nat) :=
  [(0, [0, 1, 2, 3]),
   (1, [4, 1, 5, 6]),
   (2, [4, 0, 7, 8]),
   (3, [2, 9, 10, 11]),
   (4, [3, 9, 12, 13]),
   (5, [5, 14, 11, 15]),
   (6, [6, 14, 12, 16]),
   (7, [7, 17, 10, 15]),
   (8, [8, 17, 13, 16])]

def archivedRays : List (Nat × Nat × Nat) :=
  [(0, 0, 2),
   (1, 0, 1),
   (2, 0, 3),
   (3, 0, 4),
   (4, 1, 2),
   (5, 1, 5),
   (6, 1, 6),
   (7, 2, 7),
   (8, 2, 8),
   (9, 3, 4),
   (10, 3, 7),
   (11, 3, 5),
   (12, 4, 6),
   (13, 4, 8),
   (14, 5, 6),
   (15, 5, 7),
   (16, 6, 8),
   (17, 7, 8)]

def archivedVectors : List (List Int) :=
  [[0, 0, 1, 0],
   [0, 0, 0, 1],
   [1, 1, 0, 0],
   [1, -1, 0, 0],
   [0, 1, 0, 0],
   [1, 0, 1, 0],
   [1, 0, -1, 0],
   [1, 0, 0, 1],
   [1, 0, 0, -1],
   [0, 0, 1, 1],
   [1, -1, 1, -1],
   [1, -1, -1, 1],
   [1, 1, 1, -1],
   [1, 1, -1, 1],
   [0, 1, 0, 1],
   [1, 1, -1, -1],
   [1, -1, 1, 1],
   [0, 1, 1, 0]]

theorem archived_incidence_permutation :
    (contextIncidences archivedBases).Perm (rayIncidences archivedRays) := by
  let fromContexts := contextIncidences archivedBases
  let fromRays := rayIncidences archivedRays
  have right : fromContexts.all (fun pair => decide (pair ∈ fromRays)) = true := by
    dsimp [fromContexts, fromRays]
    decide
  have left : fromRays.all (fun pair => decide (pair ∈ fromContexts)) = true := by
    dsimp [fromContexts, fromRays]
    decide
  apply (List.perm_ext_iff_of_nodup (by decide) (by decide)).mpr
  intro pair
  exact ⟨fun member => of_decide_eq_true (List.all_eq_true.mp right pair member),
    fun member => of_decide_eq_true (List.all_eq_true.mp left pair member)⟩

private def dot (a b : List Int) : Int :=
  (List.zipWith (· * ·) a b).sum

private def geometryOK (basis : List Nat) : Bool :=
  let vectors := basis.map (fun ray => archivedVectors[ray]?.getD [])
  vectors.length == 4 &&
    vectors.all (fun v => v.length == 4 && v.any (· != 0)) &&
    vectors.zipIdx.all (fun (a, i) => (vectors.drop (i+1)).all (fun b => dot a b == 0))

theorem archived_geometry_checked :
    archivedVectors.length = 18 ∧ archivedVectors.Nodup ∧
      archivedVectors.all (fun v => v.find? (· != 0) == some 1 &&
        v.all (fun x => x == -1 || x == 0 || x == 1)) = true ∧
      archivedBases.all (fun block => geometryOK block.2) = true := by
  decide

theorem archived_context_graph_shape :
    archivedBases.length = 9 ∧ archivedRays.length = 18 ∧
      (archivedRays.map Prod.fst).Nodup ∧ (archivedRays.map Prod.snd).Nodup ∧
      archivedBases.all (fun b => b.2.length == 4) = true ∧
      archivedRays.all (fun r => r.2.1 < r.2.2) = true := by
  decide

theorem archived_mismatch_odd (click : Nat → Nat → Bool)
    (one : OnePerContext archivedBases click) : mismatchCount (rayClicks archivedRays click) % 2 = 1 := by
  have balance := one_per_context_balance archivedBases archivedRays click archived_incidence_permutation one
  have contexts : archivedBases.length = 9 := by decide
  omega

private def selectionClick (selected : List Nat) (context ray : Nat) : Bool :=
  selected[context]? == some ray

private theorem selection_one_per_context (selected : List Nat)
    (checked : archivedBases.all (fun b => b.2.countP (selectionClick selected b.1) == 1) = true) :
    OnePerContext archivedBases (selectionClick selected) := by
  intro block member
  simpa using List.all_eq_true.mp checked block member

theorem archived_minimum_one :
    (∀ click, OnePerContext archivedBases click → 1 ≤ mismatchCount (rayClicks archivedRays click)) ∧
      (∃ click, OnePerContext archivedBases click ∧ mismatchCount (rayClicks archivedRays click) = 1) := by
  constructor
  · intro click one
    have odd := archived_mismatch_odd click one
    omega
  · let selected := [1, 1, 7, 9, 9, 14, 14, 7, 17]
    exact ⟨selectionClick selected, selection_one_per_context selected (by decide), by decide⟩

theorem earlier_archived_witness_checked :
    let click := selectionClick [1, 1, 7, 11, 12, 11, 12, 7, 16]
    OnePerContext archivedBases click ∧ mismatchCount (rayClicks archivedRays click) = 1 := by
  exact ⟨selection_one_per_context _ (by decide), by decide⟩

theorem archived_no_global_click (report : Nat → Bool)
    (one : OnePerContext archivedBases (fun _ ray => report ray)) : False := by
  have odd := archived_mismatch_odd (fun _ ray => report ray) one
  have zero (rays : List (Nat × Nat × Nat)) :
      mismatchCount (rayClicks rays (fun _ ray => report ray)) = 0 := by
    induction rays with
    | nil => rfl
    | cons ray rest ih =>
      simp [rayClicks, mismatchCount] at ih ⊢
  rw [zero] at odd
  contradiction

#print axioms one_click_balance
#print axioms odd_clicks_force_mismatch
#print axioms one_per_context_balance
#print axioms archived_incidence_permutation
#print axioms archived_geometry_checked
#print axioms archived_context_graph_shape
#print axioms archived_mismatch_odd
#print axioms archived_minimum_one
#print axioms earlier_archived_witness_checked
#print axioms archived_no_global_click

end OneClickGluing

namespace OneClickGluing

abbrev Ray := Nat × Nat × Nat
abbrev Support := Nat → Nat → Bool

structure IncidenceModel where
  contexts : List (Nat × List Nat)
  rays : List Ray
  incidence : (contextIncidences contexts).Perm (rayIncidences rays)
  contextIdsUnique : (contexts.map Prod.fst).Nodup
  rowIdsUnique : ∀ row ∈ contexts, row.2.Nodup
  rayIdsUnique : (rays.map Prod.fst).Nodup

def Incident (ray : Ray) (context : Nat) : Prop :=
  context = ray.2.1 ∨ context = ray.2.2

def Legal (model : IncidenceModel) (allow : Support) (choice : Nat → Nat) : Prop :=
  ∀ row ∈ model.contexts, choice row.1 ∈ row.2 ∧ allow row.1 (choice row.1) = true

def Disjoint (first second : Ray) : Prop :=
  ∀ v, Incident first v → ¬ Incident second v

def Matching (model : IncidenceModel) (allow : Support) (rays : List Ray) : Prop :=
  rays.Sublist model.rays ∧ rays.Pairwise Disjoint ∧
    ∀ ray ∈ rays, allow ray.2.1 ray.1 = true ∧ allow ray.2.2 ray.1 = true

def MaximumMatching (model : IncidenceModel) (allow : Support) (rays : List Ray) : Prop :=
  Matching model allow rays ∧ ∀ other, Matching model allow other → other.length ≤ rays.length

def clickFor (choice : Nat → Nat) (context ray : Nat) : Bool :=
  choice context == ray

def mutualFor (choice : Nat → Nat) (ray : Ray) : Bool :=
  clickFor choice ray.2.1 ray.1 && clickFor choice ray.2.2 ray.1

def mutualRays (model : IncidenceModel) (choice : Nat → Nat) : List Ray :=
  model.rays.filter (mutualFor choice)

def defectOf (model : IncidenceModel) (choice : Nat → Nat) : Nat :=
  mismatchCount (rayClicks model.rays (clickFor choice))

private theorem equal_key {A : Type} (key : A → Nat) {rows : List A}
    (unique : (rows.map key).Nodup) {a b : A}
    (aMem : a ∈ rows) (bMem : b ∈ rows) (same : key a = key b) : a = b := by
  induction rows with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨outside, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp aMem with rfl | ha <;> rcases List.mem_cons.mp bMem with rfl | hb
    · rfl
    · have member := List.mem_map_of_mem (f := key) hb
      rw [← same] at member
      exact (outside member).elim
    · have member := List.mem_map_of_mem (f := key) ha
      rw [same] at member
      exact (outside member).elim
    · exact ih tail ha hb

private theorem member_at_endpoint (model : IncidenceModel) {ray : Ray}
    (rayMem : ray ∈ model.rays) {v : Nat} (incident : Incident ray v) :
    ∃ row ∈ model.contexts, row.1 = v ∧ ray.1 ∈ row.2 := by
  have onRay : (v, ray.1) ∈ rayIncidences model.rays := by
    apply List.mem_flatMap.mpr
    refine ⟨ray, rayMem, ?_⟩
    rcases incident with same | same <;> simp [same]
  have onContext := model.incidence.mem_iff.mpr onRay
  rcases List.mem_flatMap.mp onContext with ⟨row, rowMem, member⟩
  rcases List.mem_map.mp member with ⟨id, idMem, same⟩
  have equalId : id = ray.1 := congrArg Prod.snd same
  exact ⟨row, rowMem, congrArg Prod.fst same, by rwa [← equalId]⟩

theorem legal_iff_available (model : IncidenceModel) (allow : Support) :
    (∃ choice, Legal model allow choice) ↔
      ∀ row ∈ model.contexts, ∃ ray ∈ row.2, allow row.1 ray = true := by
  constructor
  · rintro ⟨choice, admitted⟩ row rowMem
    exact ⟨choice row.1, (admitted row rowMem).1, (admitted row rowMem).2⟩
  · intro availability
    classical
    let fits (v id : Nat) : Prop :=
      allow v id = true ∧ ∀ row ∈ model.contexts, row.1 = v → id ∈ row.2
    let choice (v : Nat) := if h : ∃ id, fits v id then Classical.choose h else 0
    refine ⟨choice, fun row rowMem => ?_⟩
    obtain ⟨ray, rayMem, allowed⟩ := availability row rowMem
    have available : ∃ id, fits row.1 id := by
      refine ⟨ray, allowed, fun other otherMem same => ?_⟩
      rw [equal_key Prod.fst model.contextIdsUnique otherMem rowMem same]
      exact rayMem
    have chosen : fits row.1 (choice row.1) := by
      simpa only [choice, dite_eq_left available] using Classical.choose_spec available
    exact ⟨chosen.2 row rowMem rfl, chosen.1⟩

private theorem count_once (ids : List Nat) (n : Nat)
    (unique : ids.Nodup) (member : n ∈ ids) : ids.countP (fun i => n == i) = 1 := by
  induction ids with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨outside, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl | inTail
    · have zero : xs.countP (fun i => n == i) = 0 := by
        apply List.countP_eq_zero.mpr
        intro i hi
        have ne : n ≠ i := by
          intro same
          exact outside (by rwa [same])
        simp [ne]
      rw [List.countP_cons, zero]
      simp
    · have notHead : n ≠ x := fun same => outside (same ▸ inTail)
      rw [List.countP_cons, ih tail inTail]
      simp [notHead]

theorem selection_balance (model : IncidenceModel) (allow : Support)
    (choice : Nat → Nat) (admitted : Legal model allow choice) :
    model.contexts.length = 2 * (mutualRays model choice).length + defectOf model choice := by
  have one : OnePerContext model.contexts (clickFor choice) :=
    fun row mem => count_once row.2 (choice row.1) (model.rowIdsUnique row mem) (admitted row mem).1
  have total := one_per_context_balance model.contexts model.rays (clickFor choice) model.incidence one
  simp only [mutualClicks, rayClicks, List.countP_map] at total
  change model.contexts.length = 2 * model.rays.countP (mutualFor choice) + defectOf model choice at total
  rw [List.countP_eq_length_filter] at total
  exact total

private theorem mutual_at {ray : Ray} {choice : Nat → Nat} (picked : mutualFor choice ray = true)
    {v : Nat} (incident : Incident ray v) : choice v = ray.1 := by
  have both := Bool.and_eq_true_iff.mp picked
  rcases incident with eq | eq
  · exact eq ▸ (beq_iff_eq.mp both.1)
  · exact eq ▸ (beq_iff_eq.mp both.2)

theorem mutual_rays_form_matching (model : IncidenceModel) (allow : Support)
    (choice : Nat → Nat) (admitted : Legal model allow choice) :
    Matching model allow (mutualRays model choice) := by
  refine ⟨List.filter_sublist, ?_, ?_⟩
  · rw [mutualRays, List.pairwise_filter]
    apply (List.pairwise_map.mp model.rayIdsUnique).imp
    intro a b different aPicked bPicked v av bv
    exact different ((mutual_at aPicked av).symm.trans (mutual_at bPicked bv))
  · intro ray member
    obtain ⟨rayMem, bothPicked⟩ := List.mem_filter.mp member
    have permitted (v : Nat) (atEnd : Incident ray v) : allow v ray.1 = true := by
      obtain ⟨row, rowMem, same, _⟩ := member_at_endpoint model rayMem atEnd
      have legal := (admitted row rowMem).2
      rw [same, mutual_at bothPicked atEnd] at legal
      exact legal
    exact ⟨permitted _ (Or.inl rfl), permitted _ (Or.inr rfl)⟩

theorem matching_extends_legal_selection (model : IncidenceModel) (allow : Support)
    (matching : List Ray) (valid : Matching model allow matching)
    (fallback : Nat → Nat) (legalFallback : Legal model allow fallback) :
    ∃ choice, Legal model allow choice ∧ ∀ ray ∈ matching, mutualFor choice ray = true := by
  induction matching with
  | nil => exact ⟨fallback, legalFallback, by simp⟩
  | cons ray rest ih =>
    have rayMem := valid.1.subset List.mem_cons_self
    obtain ⟨separate, tailDisjoint⟩ := List.pairwise_cons.mp valid.2.1
    have allowed := valid.2.2 ray List.mem_cons_self
    have tail : Matching model allow rest :=
      ⟨(List.sublist_cons_self ray rest).trans valid.1, tailDisjoint,
        fun r rm => valid.2.2 r (List.mem_cons_of_mem ray rm)⟩
    obtain ⟨previous, legalPrevious, claimed⟩ := ih tail
    let choice (v : Nat) := if v = ray.2.1 ∨ v = ray.2.2 then ray.1 else previous v
    refine ⟨choice, ?_, ?_⟩
    · intro row rowMem
      change (if row.1 = ray.2.1 ∨ row.1 = ray.2.2 then ray.1 else previous row.1) ∈ row.2 ∧ _
      by_cases incident : Incident ray row.1
      · obtain ⟨other, otherMem, same, inOther⟩ := member_at_endpoint model rayMem incident
        have inRow : ray.1 ∈ row.2 := by
          rwa [equal_key Prod.fst model.contextIdsUnique otherMem rowMem same] at inOther
        have permitted : allow row.1 ray.1 = true := by
          rcases incident with sameEnd | sameEnd
          · simpa only [sameEnd] using allowed.1
          · simpa only [sameEnd] using allowed.2
        simpa only [choice, show row.1 = ray.2.1 ∨ row.1 = ray.2.2 from incident, ite_true]
          using And.intro inRow permitted
      · simpa only [choice, show ¬ (row.1 = ray.2.1 ∨ row.1 = ray.2.2) from incident, ite_false]
          using legalPrevious row rowMem
    · intro r member
      rcases List.mem_cons.mp member with rfl | tailMember
      · simp [mutualFor, clickFor, choice]
      · have off (v : Nat) (atEnd : Incident r v) : ¬ (v = ray.2.1 ∨ v = ray.2.2) :=
          fun overlap => separate r tailMember v overlap atEnd
        simpa only [mutualFor, clickFor, choice, off _ (Or.inl rfl), off _ (Or.inr rfl), ite_false]
          using claimed r tailMember

theorem finite_matching_maximum (model : IncidenceModel) (allow : Support) :
    ∃ matching, MaximumMatching model allow matching := by
  classical
  have empty : Matching model allow [] := by simp [Matching]
  have bounded (bound : Nat) :
      ∃ chosen, Matching model allow chosen ∧ chosen.length ≤ bound ∧
        ∀ other, Matching model allow other → other.length ≤ bound → other.length ≤ chosen.length := by
    induction bound with
    | zero => exact ⟨[], empty, Nat.le_refl _, fun _ _ size => size⟩
    | succ n ih =>
      by_cases top : ∃ rays, Matching model allow rays ∧ rays.length = n + 1
      · obtain ⟨rays, valid, size⟩ := top
        exact ⟨rays, valid, by omega, fun other _ capped => by omega⟩
      · obtain ⟨rays, valid, size, best⟩ := ih
        refine ⟨rays, valid, by omega, fun other good capped => best other good ?_⟩
        have notTop : other.length ≠ n + 1 := fun equals => top ⟨other, good, equals⟩
        omega
  obtain ⟨rays, valid, _, best⟩ := bounded model.rays.length
  exact ⟨rays, valid, fun other good => best other good good.1.length_le⟩

theorem maximum_matching_exact_defect (model : IncidenceModel) (allow : Support)
    (matching : List Ray) (maximum : MaximumMatching model allow matching)
    (feasible : ∃ choice, Legal model allow choice) :
    (∀ choice, Legal model allow choice →
      model.contexts.length - 2 * matching.length ≤ defectOf model choice) ∧
    ∃ choice, Legal model allow choice ∧
      defectOf model choice = model.contexts.length - 2 * matching.length := by
  constructor
  · intro choice admitted
    have count := maximum.2 _ (mutual_rays_form_matching model allow choice admitted)
    have balance := selection_balance model allow choice admitted
    omega
  · obtain ⟨fallback, legalFallback⟩ := feasible
    obtain ⟨choice, admitted, preserve⟩ :=
      matching_extends_legal_selection model allow matching maximum.1 fallback legalFallback
    have upper := maximum.2 _ (mutual_rays_form_matching model allow choice admitted)
    have sublist := maximum.1.1.filter (mutualFor choice)
    rw [List.filter_eq_self.mpr preserve] at sublist
    have lower := sublist.length_le
    have balance := selection_balance model allow choice admitted
    refine ⟨choice, admitted, ?_⟩
    change matching.length ≤ (mutualRays model choice).length at lower
    omega

theorem zero_defect_iff_perfect_matching (model : IncidenceModel) (allow : Support)
    (feasible : ∃ choice, Legal model allow choice) :
    (∃ choice, Legal model allow choice ∧ defectOf model choice = 0) ↔
      ∃ matching, Matching model allow matching ∧ 2 * matching.length = model.contexts.length := by
  constructor
  · rintro ⟨choice, valid, zero⟩
    have balance := selection_balance model allow choice valid
    exact ⟨_, mutual_rays_form_matching model allow choice valid, by omega⟩
  · rintro ⟨matching, valid, perfect⟩
    obtain ⟨fallback, available⟩ := feasible
    obtain ⟨choice, admitted, preserves⟩ :=
      matching_extends_legal_selection model allow matching valid fallback available
    have retained := valid.1.filter (mutualFor choice)
    rw [List.filter_eq_self.mpr preserves] at retained
    have count : matching.length ≤ (mutualRays model choice).length := retained.length_le
    have balance := selection_balance model allow choice admitted
    exact ⟨choice, admitted, by omega⟩

theorem matching_deficiency_monotone (model : IncidenceModel) (larger smaller : Support)
    (included : ∀ v r, smaller v r = true → larger v r = true)
    (large small : List Ray) (bestLarge : MaximumMatching model larger large)
    (bestSmall : MaximumMatching model smaller small) :
    model.contexts.length - 2 * large.length ≤ model.contexts.length - 2 * small.length := by
  obtain ⟨sublist, disjoint, allowed⟩ := bestSmall.1
  have legalLarger : Matching model larger small :=
    ⟨sublist, disjoint, fun r rm => ⟨included _ _ (allowed r rm).1, included _ _ (allowed r rm).2⟩⟩
  have sizes := bestLarge.2 small legalLarger
  omega

theorem matching_bounded_by_vertex_cover (matching : List Ray)
    (disjoint : matching.Pairwise Disjoint) (cover : List Nat)
    (covers : ∀ ray ∈ matching, ∃ v ∈ cover, Incident ray v) :
    matching.length ≤ cover.length := by
  induction matching generalizing cover with
  | nil => simp
  | cons ray rays ih =>
    obtain ⟨v, vMem, hit⟩ := covers ray List.mem_cons_self
    obtain ⟨separates, tail⟩ := List.pairwise_cons.mp disjoint
    have remaining : ∀ r ∈ rays, ∃ w ∈ cover.erase v, Incident r w := by
      intro r rMem
      obtain ⟨w, wMem, incident⟩ := covers r (List.mem_cons_of_mem ray rMem)
      have other : w ≠ v := fun same => separates r rMem v hit (same ▸ incident)
      exact ⟨w, (List.mem_erase_of_ne other).mpr wMem, incident⟩
    have cap := ih tail (cover.erase v) remaining
    have shrunk := List.length_erase_of_mem vMem
    have nonempty := List.length_pos_of_mem vMem
    simp only [List.length_cons]
    omega

def archivedModel : IncidenceModel where
  contexts := archivedBases
  rays := archivedRays
  incidence := archived_incidence_permutation
  contextIdsUnique := by decide
  rowIdsUnique := by
    intro row member
    have checked : archivedBases.all (fun r => decide r.2.Nodup) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp checked row member)
  rayIdsUnique := by decide

def firstNineRays : Support := fun _ r => decide (r < 9)

private def restrictedExampleChoice (v : Nat) : Nat :=
  ([2, 5, 7, 2, 3, 5, 6, 7, 8] : List Nat)[v]?.getD 0

theorem archived_restricted_minimum_three :
    (∀ choice, Legal archivedModel firstNineRays choice → 3 ≤ defectOf archivedModel choice) ∧
    ∃ choice, Legal archivedModel firstNineRays choice ∧ defectOf archivedModel choice = 3 := by
  constructor
  · intro choice legal
    have valid := mutual_rays_form_matching archivedModel firstNineRays choice legal
    have checked : archivedRays.all (fun r =>
        !(firstNineRays r.2.1 r.1) || [0, 1, 2].any (fun v => decide (v = r.2.1 ∨ v = r.2.2))) = true := by
      decide
    have covers : ∀ r ∈ mutualRays archivedModel choice, ∃ v ∈ [0, 1, 2], Incident r v := by
      intro r member
      have hit := List.all_eq_true.mp checked r (valid.1.subset member)
      rw [(valid.2.2 r member).1] at hit
      simp only [Bool.not_true, Bool.false_or] at hit
      obtain ⟨v, inCover, incident⟩ := List.any_eq_true.mp hit
      exact ⟨v, inCover, (of_decide_eq_true incident : v = r.2.1 ∨ v = r.2.2)⟩
    have cap : (mutualRays archivedModel choice).length ≤ 3 :=
      matching_bounded_by_vertex_cover _ valid.2.1 [0, 1, 2] covers
    have balance := selection_balance archivedModel firstNineRays choice legal
    have size : archivedModel.contexts.length = 9 := by decide
    omega
  · refine ⟨restrictedExampleChoice, ?_, by decide⟩
    have checked : archivedBases.all (fun row => decide (restrictedExampleChoice row.1 ∈ row.2)
      && firstNineRays row.1 (restrictedExampleChoice row.1)) = true := by decide
    intro row member
    have yes := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked row member)
    exact ⟨of_decide_eq_true yes.1, yes.2⟩

#print axioms legal_iff_available
#print axioms selection_balance
#print axioms mutual_rays_form_matching
#print axioms matching_extends_legal_selection
#print axioms finite_matching_maximum
#print axioms maximum_matching_exact_defect
#print axioms zero_defect_iff_perfect_matching
#print axioms matching_deficiency_monotone
#print axioms matching_bounded_by_vertex_cover
#print axioms archived_restricted_minimum_three

end OneClickGluing

namespace OneClickGluing

structure Four (R : Type) where
  x : R
  y : R
  z : R
  w : R

def archivedVector (id : Nat) : Four Int :=
  let v := archivedVectors[id]?.getD []
  ⟨v[0]?.getD 0, v[1]?.getD 0, v[2]?.getD 0, v[3]?.getD 0⟩

def detThree {R : Type} [Add R] [Sub R] [Mul R]
    (a b c d e f g h i : R) : R :=
  a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)

def detFour {R : Type} [Add R] [Sub R] [Mul R] (a b c d : Four R) : R :=
  a.x * detThree b.y b.z b.w c.y c.z c.w d.y d.z d.w -
  a.y * detThree b.x b.z b.w c.x c.z c.w d.x d.z d.w +
  a.z * detThree b.x b.y b.w c.x c.y c.w d.x d.y d.w -
  a.w * detThree b.x b.y b.z c.x c.y c.z d.x d.y d.z

def rayDet (a b c d : Nat) : Int :=
  detFour (archivedVector a) (archivedVector b) (archivedVector c) (archivedVector d)

def RankSupport (allowed : Nat → Bool) : Prop :=
  ∀ a b c d, rayDet a b c d ≠ 0 →
    allowed a = true ∨ allowed b = true ∨ allowed c = true ∨ allowed d = true

def supportFromRays (allowed : Nat → Bool) : Support := fun _ ray => allowed ray

def witnessMatchings : List (List Nat) :=
  [[3,4,10,16], [2,5,8,12], [1,7,13,14], [0,6,9,15], [3,4,11,17]]

def transversals : List (List Nat) → List (List Nat)
  | [] => [[]]
  | row :: rows => row.flatMap (fun id => (transversals rows).map (id :: ·))

private def containsSpanningFour : List Nat → Bool
  | [a,b,c,d,e] =>
    rayDet a b c d != 0 || rayDet a b c e != 0 || rayDet a b d e != 0 ||
    rayDet a c d e != 0 || rayDet b c d e != 0
  | _ => false

theorem every_matching_transversal_spans :
    (transversals witnessMatchings).all containsSpanningFour = true := by
  decide +kernel

private theorem permitted_in_spanning_hit (allowed : Nat → Bool) (rank : RankSupport allowed)
    (hits : List Nat) (spans : containsSpanningFour hits = true) :
    ∃ r ∈ hits, allowed r = true := by
  match hits with
  | [a,b,c,d,e] =>
    simp only [containsSpanningFour, Bool.or_eq_true_iff, bne_iff_ne] at spans
    have someAllowed : allowed a = true ∨ allowed b = true ∨ allowed c = true ∨
        allowed d = true ∨ allowed e = true := by
      have abcd := rank a b c d
      have abce := rank a b c e
      have abde := rank a b d e
      have acde := rank a c d e
      have bcde := rank b c d e
      clear rank
      grind
    rcases someAllowed with yes | yes | yes | yes | yes
    · exact ⟨a, by simp, yes⟩
    · exact ⟨b, by simp, yes⟩
    · exact ⟨c, by simp, yes⟩
    · exact ⟨d, by simp, yes⟩
    · exact ⟨e, by simp, yes⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => contradiction

private theorem pick_blockers (allowed : Nat → Bool) (rows : List (List Nat))
    (blocked : ∀ row ∈ rows, ∃ ray ∈ row, allowed ray = false) :
    ∃ hits ∈ transversals rows, ∀ r ∈ hits, allowed r = false := by
  induction rows with
  | nil => exact ⟨[], by simp [transversals], by simp⟩
  | cons row rest ih =>
    obtain ⟨ray, rayIn, zero⟩ := blocked row List.mem_cons_self
    obtain ⟨hits, hitsIn, tail⟩ := ih (fun rs member => blocked rs (List.mem_cons_of_mem row member))
    refine ⟨ray :: hits, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨ray, rayIn, List.mem_map.mpr ⟨hits, hitsIn, rfl⟩⟩
    · intro r member
      rcases List.mem_cons.mp member with rfl | later
      · exact zero
      · exact tail r later

theorem rank_support_survives_a_matching (allowed : Nat → Bool) (rank : RankSupport allowed) :
    ∃ ids ∈ witnessMatchings, ∀ r ∈ ids, allowed r = true := by
  classical
  apply Classical.byContradiction
  intro noneAllowed
  have blocked : ∀ ids ∈ witnessMatchings, ∃ r ∈ ids, allowed r = false := by
    intro ids member
    apply Classical.byContradiction
    intro noBlocker
    apply noneAllowed
    refine ⟨ids, member, fun r inIds => ?_⟩
    cases active : allowed r
    · exact (noBlocker ⟨r, inIds, active⟩).elim
    · rfl
  obtain ⟨hits, member, zero⟩ := pick_blockers allowed witnessMatchings blocked
  obtain ⟨r, hr, yes⟩ := permitted_in_spanning_hit allowed rank hits
    (List.all_eq_true.mp every_matching_transversal_spans hits member)
  rw [zero r hr] at yes
  contradiction

private def selectedRays (ids : List Nat) : List Ray :=
  archivedRays.filter (fun ray => ids.contains ray.1)

private def distinctEnds (a b : Ray) : Bool :=
  a.2.1 != b.2.1 && a.2.1 != b.2.2 && a.2.2 != b.2.1 && a.2.2 != b.2.2

private def checkedDisjoint : List Ray → Bool
  | [] => true
  | ray :: rest => rest.all (distinctEnds ray) && checkedDisjoint rest

private theorem checked_disjoint_sound (rays : List Ray) (checked : checkedDisjoint rays = true) :
    rays.Pairwise Disjoint := by
  induction rays with
  | nil => simp
  | cons ray rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checked
    refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
    intro other member v onRay onOther
    have distinct := List.all_eq_true.mp head other member
    rcases onRay with eq | eq <;> rcases onOther with also | also <;>
      simp_all [distinctEnds]

theorem witness_matchings_checked :
    witnessMatchings.all (fun ids =>
      (selectedRays ids).length == 4 && checkedDisjoint (selectedRays ids)) = true := by
  decide

theorem archived_bases_span :
    archivedBases.all (fun row => match row.2 with
      | [a,b,c,d] => rayDet a b c d != 0
      | _ => false) = true := by
  decide

theorem rank_support_defect_one (allowed : Nat → Bool) (rank : RankSupport allowed) :
    (∀ choice, Legal archivedModel (supportFromRays allowed) choice → 1 ≤ defectOf archivedModel choice) ∧
    ∃ choice, Legal archivedModel (supportFromRays allowed) choice ∧ defectOf archivedModel choice = 1 := by
  have feasible : ∃ choice, Legal archivedModel (supportFromRays allowed) choice := by
    apply (legal_iff_available _ _).mpr
    intro row member
    have fullRank := List.all_eq_true.mp archived_bases_span row member
    obtain ⟨v, ids⟩ := row
    match ids with
    | [a,b,c,d] =>
      have permit := rank a b c d (bne_iff_ne.mp fullRank)
      rcases permit with x | x | x | x
      · exact ⟨a, by simp, x⟩
      · exact ⟨b, by simp, x⟩
      · exact ⟨c, by simp, x⟩
      · exact ⟨d, by simp, x⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => contradiction
  obtain ⟨ids, member, keep⟩ := rank_support_survives_a_matching allowed rank
  obtain ⟨length4, disjoint⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp witness_matchings_checked ids member)
  have good : Matching archivedModel (supportFromRays allowed) (selectedRays ids) := by
    refine ⟨List.filter_sublist, checked_disjoint_sound _ disjoint, ?_⟩
    intro ray inMatching
    have rayInIds := List.contains_iff_mem.mp (List.mem_filter.mp inMatching).2
    exact ⟨keep _ rayInIds, keep _ rayInIds⟩
  obtain ⟨matching, maximum⟩ := finite_matching_maximum archivedModel (supportFromRays allowed)
  have cap := maximum.2 _ good
  have four : (selectedRays ids).length = 4 := beq_iff_eq.mp length4
  have nine : archivedModel.contexts.length = 9 := by decide
  have lower (choice : Nat → Nat) (legal : Legal archivedModel (supportFromRays allowed) choice) :
      1 ≤ defectOf archivedModel choice := by
    have balance := selection_balance _ _ _ legal
    omega
  obtain ⟨choice, legal, value⟩ := (maximum_matching_exact_defect _ _ matching maximum feasible).2
  exact ⟨lower, choice, legal, by have bound := lower choice legal; omega⟩

theorem abstract_restriction_excludes_rank_support :
    ¬ RankSupport (fun ray => firstNineRays 0 ray) := by
  intro admissible
  have nonzero : rayDet 9 10 12 14 ≠ 0 := by decide
  have hit := admissible 9 10 12 14 nonzero
  simp [firstNineRays] at hit

def rationalVector (a : Four Int) : Four Rat := ⟨a.x, a.y, a.z, a.w⟩

def amplitude (a v : Four Rat) : Rat := a.x*v.x + a.y*v.y + a.z*v.z + a.w*v.w

def NonzeroVector (v : Four Rat) : Prop :=
  v.x ≠ 0 ∨ v.y ≠ 0 ∨ v.z ≠ 0 ∨ v.w ≠ 0

private theorem rational_det_cast (a b c d : Four Int) :
    detFour (rationalVector a) (rationalVector b) (rationalVector c) (rationalVector d) =
      ((detFour a b c d : Int) : Rat) := by
  simp [rationalVector, detFour, detThree]

private theorem cramer_x (a b c d v : Four Rat) :
    detFour ⟨amplitude a v, a.y, a.z, a.w⟩ ⟨amplitude b v, b.y, b.z, b.w⟩
      ⟨amplitude c v, c.y, c.z, c.w⟩ ⟨amplitude d v, d.y, d.z, d.w⟩ =
      v.x * detFour a b c d := by
  grind only [detFour, detThree, amplitude]

private theorem cramer_y (a b c d v : Four Rat) :
    detFour ⟨a.x, amplitude a v, a.z, a.w⟩ ⟨b.x, amplitude b v, b.z, b.w⟩
      ⟨c.x, amplitude c v, c.z, c.w⟩ ⟨d.x, amplitude d v, d.z, d.w⟩ =
      v.y * detFour a b c d := by
  grind only [detFour, detThree, amplitude]

private theorem cramer_z (a b c d v : Four Rat) :
    detFour ⟨a.x, a.y, amplitude a v, a.w⟩ ⟨b.x, b.y, amplitude b v, b.w⟩
      ⟨c.x, c.y, amplitude c v, c.w⟩ ⟨d.x, d.y, amplitude d v, d.w⟩ =
      v.z * detFour a b c d := by
  grind only [detFour, detThree, amplitude]

private theorem cramer_w (a b c d v : Four Rat) :
    detFour ⟨a.x, a.y, a.z, amplitude a v⟩ ⟨b.x, b.y, b.z, amplitude b v⟩
      ⟨c.x, c.y, c.z, amplitude c v⟩ ⟨d.x, d.y, d.z, amplitude d v⟩ =
      v.w * detFour a b c d := by
  grind only [detFour, detThree, amplitude]

theorem full_rank_annihilator_is_zero (a b c d v : Four Rat)
    (rank : detFour a b c d ≠ 0) (ha : amplitude a v = 0) (hb : amplitude b v = 0)
    (hc : amplitude c v = 0) (hd : amplitude d v = 0) : ¬ NonzeroVector v := by
  have x := cramer_x a b c d v
  have y := cramer_y a b c d v
  have z := cramer_z a b c d v
  have w := cramer_w a b c d v
  rw [ha, hb, hc, hd] at x y z w
  simp only [detFour, detThree, Rat.mul_zero, Rat.zero_mul, Rat.add_zero,
    Rat.sub_eq_add_neg, Rat.neg_zero] at x y z w
  have coordinateZero (t : Rat) (product : t * detFour a b c d = 0) : t = 0 :=
    (Rat.mul_eq_zero.mp product).resolve_right rank
  intro active
  rcases active with live | live | live | live
  · exact live (coordinateZero _ (by simpa only [detFour, detThree, Rat.sub_eq_add_neg] using x.symm))
  · exact live (coordinateZero _ (by simpa only [detFour, detThree, Rat.sub_eq_add_neg] using y.symm))
  · exact live (coordinateZero _ (by simpa only [detFour, detThree, Rat.sub_eq_add_neg] using z.symm))
  · exact live (coordinateZero _ (by simpa only [detFour, detThree, Rat.sub_eq_add_neg] using w.symm))

def rationalSupport (re im : Four Rat) (ray : Nat) : Bool :=
  let a := rationalVector (archivedVector ray)
  decide (amplitude a re ≠ 0) || decide (amplitude a im ≠ 0)

theorem rational_complex_support_has_rank (re im : Four Rat)
    (active : NonzeroVector re ∨ NonzeroVector im) : RankSupport (rationalSupport re im) := by
  intro a b c d nonzero
  apply Classical.byContradiction
  intro blocked
  have absent (ray : Nat) (off : rationalSupport re im ray ≠ true) :
      amplitude (rationalVector (archivedVector ray)) re = 0 ∧
      amplitude (rationalVector (archivedVector ray)) im = 0 := by
    simpa [rationalSupport] using off
  have h₁ := absent a (fun on => blocked (Or.inl on))
  have h₂ := absent b (fun on => blocked (Or.inr (Or.inl on)))
  have h₃ := absent c (fun on => blocked (Or.inr (Or.inr (Or.inl on))))
  have h₄ := absent d (fun on => blocked (Or.inr (Or.inr (Or.inr on))))
  have det : detFour (rationalVector (archivedVector a)) (rationalVector (archivedVector b))
      (rationalVector (archivedVector c)) (rationalVector (archivedVector d)) ≠ 0 := by
    rw [rational_det_cast]
    simpa [rayDet] using nonzero
  rcases active with live | live
  · exact full_rank_annihilator_is_zero _ _ _ _ re det h₁.1 h₂.1 h₃.1 h₄.1 live
  · exact full_rank_annihilator_is_zero _ _ _ _ im det h₁.2 h₂.2 h₃.2 h₄.2 live

abbrev WeightedVector := Rat × Four Rat × Four Rat

def ensembleSupport (states : List WeightedVector) (ray : Nat) : Bool :=
  states.any (fun state => decide (0 < state.1) && rationalSupport state.2.1 state.2.2 ray)

theorem positive_ensemble_support_has_rank (states : List WeightedVector)
    (active : ∃ state ∈ states, 0 < state.1 ∧
      (NonzeroVector state.2.1 ∨ NonzeroVector state.2.2)) :
    RankSupport (ensembleSupport states) := by
  obtain ⟨state, member, weight, nonzero⟩ := active
  have rank := rational_complex_support_has_rank state.2.1 state.2.2 nonzero
  have includes (ray : Nat) (allowed : rationalSupport state.2.1 state.2.2 ray = true) :
      ensembleSupport states ray = true :=
    List.any_eq_true.mpr ⟨state, member, Bool.and_eq_true_iff.mpr ⟨decide_eq_true weight, allowed⟩⟩
  intro a b c d span
  have someRay := rank a b c d span
  rcases someRay with on | on | on | on
  · exact Or.inl (includes _ on)
  · exact Or.inr (Or.inl (includes _ on))
  · exact Or.inr (Or.inr (Or.inl (includes _ on)))
  · exact Or.inr (Or.inr (Or.inr (includes _ on)))

theorem positive_ensemble_defect_one (states : List WeightedVector)
    (active : ∃ state ∈ states, 0 < state.1 ∧
      (NonzeroVector state.2.1 ∨ NonzeroVector state.2.2)) :
    (∀ choice, Legal archivedModel (supportFromRays (ensembleSupport states)) choice →
      1 ≤ defectOf archivedModel choice) ∧
    ∃ choice, Legal archivedModel (supportFromRays (ensembleSupport states)) choice ∧
      defectOf archivedModel choice = 1 :=
  rank_support_defect_one _ (positive_ensemble_support_has_rank states active)

def bornTerm (state : WeightedVector) (ray : Nat) : Rat :=
  let u := rationalVector (archivedVector ray)
  let x := amplitude u state.2.1
  let y := amplitude u state.2.2
  state.1 * (x*x + y*y)

def bornNumerator (ray : Nat) : List WeightedVector → Rat
  | [] => 0
  | state :: states => bornTerm state ray + bornNumerator ray states

private theorem square_nonnegative (x : Rat) : 0 ≤ x*x := by
  rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with pos | neg
  · exact Rat.mul_nonneg pos pos
  · have opposite : 0 ≤ -x := by grind
    have product := Rat.mul_nonneg opposite opposite
    simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using product

private theorem born_nonnegative (state : WeightedVector) (ray : Nat) (weight : 0 ≤ state.1) :
    0 ≤ bornTerm state ray :=
  Rat.mul_nonneg weight (Rat.add_nonneg (square_nonnegative _) (square_nonnegative _))

private theorem contribution_pos_iff (state : WeightedVector) (ray : Nat) (weight : 0 ≤ state.1) :
    0 < bornTerm state ray ↔
      (decide (0 < state.1) && rationalSupport state.2.1 state.2.2 ray) = true := by
  by_cases positive : 0 < state.1
  · simp only [bornTerm, Rat.mul_pos_iff_of_pos_left positive, positive, decide_true, Bool.true_and,
      rationalSupport, Bool.or_eq_true_iff, decide_eq_true_eq]
    let a := amplitude (rationalVector (archivedVector ray)) state.2.1
    let b := amplitude (rationalVector (archivedVector ray)) state.2.2
    change (0 < a*a + b*b ↔ a ≠ 0 ∨ b ≠ 0)
    have sa := square_nonnegative a
    have sb := square_nonnegative b
    have za : a*a = 0 ↔ a = 0 := by simp [Rat.mul_eq_zero]
    have zb : b*b = 0 ↔ b = 0 := by simp [Rat.mul_eq_zero]
    grind
  · have zero : state.1 = 0 := by grind
    simp [bornTerm, zero, Rat.zero_mul]

private theorem numerator_nonnegative (states : List WeightedVector) (ray : Nat)
    (weights : ∀ state ∈ states, 0 ≤ state.1) : 0 ≤ bornNumerator ray states := by
  induction states with
  | nil => exact Rat.le_refl
  | cons state rest ih =>
    exact Rat.add_nonneg (born_nonnegative state ray (weights state List.mem_cons_self))
      (ih (fun s member => weights s (List.mem_cons_of_mem state member)))

theorem born_numerator_pos_iff (states : List WeightedVector) (ray : Nat)
    (weights : ∀ state ∈ states, 0 ≤ state.1) :
    0 < bornNumerator ray states ↔ ensembleSupport states ray = true := by
  induction states with
  | nil => simp [bornNumerator, ensembleSupport, Rat.lt_irrefl]
  | cons state rest ih =>
    have weight := weights state List.mem_cons_self
    have tailWeights : ∀ s ∈ rest, 0 ≤ s.1 := fun s member => weights s (List.mem_cons_of_mem state member)
    have head := born_nonnegative state ray weight
    have tail := numerator_nonnegative rest ray tailWeights
    simp only [ensembleSupport, List.any_cons, Bool.or_eq_true_iff, bornNumerator]
    rw [← contribution_pos_iff state ray weight,
      ← show (0 < bornNumerator ray rest ↔
        rest.any (fun s => decide (0 < s.1) && rationalSupport s.2.1 s.2.2 ray) = true)
        from ih tailWeights]
    grind

theorem positive_born_weights_defect_one (states : List WeightedVector)
    (weights : ∀ state ∈ states, 0 ≤ state.1)
    (active : ∃ state ∈ states, 0 < state.1 ∧
      (NonzeroVector state.2.1 ∨ NonzeroVector state.2.2)) :
    let allowed := fun ray => decide (0 < bornNumerator ray states)
    (∀ choice, Legal archivedModel (supportFromRays allowed) choice → 1 ≤ defectOf archivedModel choice) ∧
    ∃ choice, Legal archivedModel (supportFromRays allowed) choice ∧ defectOf archivedModel choice = 1 := by
  have same : (fun ray => decide (0 < bornNumerator ray states)) = ensembleSupport states := by
    funext ray
    have condition := born_numerator_pos_iff states ray weights
    cases on : ensembleSupport states ray
    · exact decide_eq_false (fun yes => Bool.false_ne_true (on.symm.trans (condition.mp yes)))
    · exact decide_eq_true (condition.mpr on)
  dsimp only
  rw [same]
  exact positive_ensemble_defect_one states active

theorem basis_state_truncates_first_context :
    ([0, 1, 2, 3] : List Nat).filter
      (rationalSupport ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩) = [0] := by
  decide +kernel

#print axioms every_matching_transversal_spans
#print axioms rank_support_survives_a_matching
#print axioms witness_matchings_checked
#print axioms archived_bases_span
#print axioms rank_support_defect_one
#print axioms abstract_restriction_excludes_rank_support
#print axioms full_rank_annihilator_is_zero
#print axioms rational_complex_support_has_rank
#print axioms positive_ensemble_support_has_rank
#print axioms positive_ensemble_defect_one
#print axioms born_numerator_pos_iff
#print axioms positive_born_weights_defect_one
#print axioms basis_state_truncates_first_context

end OneClickGluing
