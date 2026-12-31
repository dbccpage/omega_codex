/-
FRAGMENT. This file does not compile: the definitions it depends on are lost.
Nothing cites it, and no statement in it counts as proved.
-/
 BagTree V I} (hrip : ValidRIP t) (hsc : ScopesInBags (fun i => (fam i).scope) t)
    (hod : OwnedDisjoint t) :
    let fam₁ := fun i => pullbackConstraint f (fam i)
    (globalFeasDP fam₁ t = true → globalFeasDP fam t = true) ∧
    globalMinCostDP fam t ≤ globalMinCostDP fam₁ t := by
  let fam₁ := fun i => pullbackConstraint f (fam i)
  have hsc₁ : ScopesInBags (fun i => (fam₁ i).scope) t := hsc
  have hsat_map : ∀ α : Assign D₁ t.vars,
      GlobalSat fam₁ t.constraints t.vars α ↔
        GlobalSat fam t.constraints t.vars (mapAssign f α) := by
    intro α
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · have hsub := scope_subset_vars_of_mem_constraints (fun j => (fam j).scope) t hsc i hi
      have hi1 := h i hi
      simpa only [evalSat, fam₁, pullbackConstraint, dif_pos hsub] using hi1
    · have hsub := scope_subset_vars_of_mem_constraints (fun j => (fam j).scope) t hsc i hi
      have hi2 := h i hi
      simpa only [evalSat, fam₁, pullbackConstraint, dif_pos hsub] using hi2
  have hchg_map : ∀ α : Assign D₁ t.vars,
      globalCharge fam₁ t.constraints t.vars α =
        globalCharge fam t.constraints t.vars (mapAssign f α) := by
    intro α
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hsub := scope_subset_vars_of_mem_constraints (fun j => (fam j).scope) t hsc i hi
    simp only [evalCharge, fam₁, pullbackConstraint, dif_pos hsub]
    rfl
  constructor
  · rw [globalFeasDP_iff fam₁ hrip hsc₁, globalFeasDP_iff fam hrip hsc]
    rintro ⟨α, hsat⟩
    exact ⟨mapAssign f α, (hsat_map α).mp hsat⟩
  · rw [globalMinCostDP_eq_inf_all fam hrip hsc hod,
      globalMinCostDP_eq_inf_all fam₁ hrip hsc₁ hod]
    refine le_fintypeInf (fun α => ?_)
    have hle := fintypeInf_le (fun γ : Assign D₂ t.vars =>
      globalCostWithTop fam t.constraints t.vars γ) (mapAssign f α)
    have hEq : globalCostWithTop fam₁ t.constraints t.vars α =
        globalCostWithTop fam t.constraints t.vars (mapAssign f α) := by
      unfold globalCostWithTop
      by_cases hs : GlobalSat fam₁ t.constraints t.vars α
      · rw [if_pos hs, if_pos ((hsat_map α).mp hs), hchg_map α]
      · rw [if_neg hs, if_neg (fun h => hs ((hsat_map α).mpr h))]
    rwa [← hEq] at hle

theorem domainMap_count_le_of_injective {C : Type c}
    (f : ∀ v : V, D₁ v → D₂ v) (hinj : ∀ v, Function.Injective (f v))
    (fam : I → QuantConstraint V D₂ C)
    {t : BagTree V I} (hrip : ValidRIP t) (hsc : ScopesInBags (fun i => (fam i).scope) t)
    (hod : OwnedDisjoint t) :
    globalCountDP (fun i => pullbackConstraint f (fam i)) t ≤ globalCountDP fam t := by
  let fam₁ := fun i => pullbackConstraint f (fam i)
  have hsc₁ : ScopesInBags (fun i => (fam₁ i).scope) t := hsc
  rw [globalCountDP_eq_solutionCount fam₁ hrip hsc₁ hod,
    globalCountDP_eq_solutionCount fam hrip hsc hod]
  unfold solutionCount
  have hinjA : Function.Injective (mapAssign f (S := t.vars)) := by
    intro α₁ α₂ hEq
    funext x
    exact hinj x.1 (congrFun hEq x)
  let s₁ := Finset.univ.filter (fun α : Assign D₁ t.vars => GlobalSat fam₁ t.constraints t.vars α)
  let s₂ := Finset.univ.filter (fun α : Assign D₂ t.vars => GlobalSat fam t.constraints t.vars α)
  have hsub : s₁.image (mapAssign f) ⊆ s₂ := by
    intro α₂ hα₂
    rcases Finset.mem_image.mp hα₂ with ⟨α₁, hα₁, rfl⟩
    have hsat := (Finset.mem_filter.mp hα₁).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    have hsubi := scope_subset_vars_of_mem_constraints (fun j => (fam j).scope) t hsc i hi
    have hi1 := hsat i hi
    simpa only [evalSat, fam₁, pullbackConstraint, dif_pos hsubi] using hi1
  calc s₁.card
      = (s₁.image (mapAssign f)).card := (Finset.card_image_of_injective s₁ hinjA).symm
    _ ≤ s₂.card := Finset.card_le_card hsub

-- Constructive reflection given explicit domain sections (zero Classical.choice).
theorem domainMap_reflect_of_section {C : Type c}
    [AddCommMonoid C] [LinearOrder C] [IsOrderedAddMonoid C]
    (f : ∀ v : V, D₁ v → D₂ v) (g : ∀ v : V, D₂ v → D₁ v)
    (hfg : ∀ v y, f v (g v y) = y)
    (fam : I → QuantConstraint V D₂ C)
    {t : BagTree V I} (hrip : ValidRIP t) (hsc : ScopesInBags (fun i => (fam i).scope) t)
    (hod : OwnedDisjoint t) :
    let fam₁ := fun i => pullbackConstraint f (fam i)
    globalFeasDP fam₁ t = globalFeasDP fam t ∧
    globalMinCostDP fam₁ t = globalMinCostDP fam t := by
  let fam₁ := fun i => pullbackConstraint f (fam i)
  have hsc₁ : ScopesInBags (fun i => (fam₁ i).scope) t := hsc
  have hpres := domainMap_preserve_and_compare f fam hrip hsc hod
  have hmap_comp : ∀ α₂ : Assign D₂ t.vars, mapAssign f (mapAssign g α₂) = α₂ := by
    intro α₂
    funext x
    exact hfg x.1 (α₂ x)
  have hsat_g : ∀ α₂ : Assign D₂ t.vars,
      GlobalSat fam t.constraints t.vars α₂ →
        GlobalSat fam₁ t.constraints t.vars (mapAssign g α₂) := by
    intro α₂ hsat i hi
    have hsubi := scope_subset_vars_of_mem_constraints (fun j => (fam j).scope) t hsc i hi
    have h1 := hsat i hi
    simp only [evalSat, fam₁, pullbackConstraint, dif_pos hsubi] at h1 ⊢
    have hres : mapAssign f (restrict hsubi (mapAssign g α₂)) = restrict hsubi α₂ := by
      funext x
      exact hfg x.1 (α₂ ⟨x.1, hsubi x.2⟩)
    rwa [hres]
  have hchg_g : ∀ α₂ : Assign D₂ t.vars,
      globalCharge fam₁ t.constraints t.vars (mapAssign g α₂) =
        globalCharge fam t.constraints t.vars α₂ := by
    intro α₂
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hsubi := scope_subset_vars_of_mem_constraints (fun j => (fam j).scope) t hsc i hi
    simp only [evalCharge, fam₁, pullbackConstraint, dif_pos hsubi]
    have hres : mapAssign f (restrict hsubi (mapAssign g α₂)) = restrict hsubi α₂ := by
      funext x
      exact hfg x.1 (α₂ ⟨x.1, hsubi x.2⟩)
    rw [hres]
  constructor
  · apply Bool.eq_iff_iff.mpr
    refine ⟨hpres.1, ?_⟩
    rw [globalFeasDP_iff fam hrip hsc, globalFeasDP_iff fam₁ hrip hsc₁]
    rintro ⟨α₂, hsat⟩
    exact ⟨mapAssign g α₂, hsat_g α₂ hsat⟩
  · apply le_antisymm _ hpres.2
    rw [globalMinCostDP_eq_inf_all fam₁ hrip hsc₁ hod,
      globalMinCostDP_eq_inf_all fam hrip hsc hod]
    refine le_fintypeInf (fun α₂ => ?_)
    have hle := fintypeInf_le (fun γ : Assign D₁ t.vars =>
      globalCostWithTop fam₁ t.constraints t.vars γ) (mapAssign g α₂)
    refine le_trans hle ?_
    unfold globalCostWithTop
    by_cases hs : GlobalSat fam t.constraints t.vars α₂
    · rw [if_pos (hsat_g α₂ hs), if_pos hs, hchg_g α₂]
    · rw [if_neg hs]
      exact le_top

-- Classical reflection under propositional surjectivity.
theorem domainMap_reflect_of_surjective {C : Type c}
    [AddCommMonoid C] [LinearOrder C] [IsOrderedAddMonoid C]
    (f : ∀ v : V, D₁ v → D₂ v) (hsurj : ∀ v, Function.Surjective (f v))
    (fam : I → QuantConstraint V D₂ C)
    {t : BagTree V I} (hrip : ValidRIP t) (hsc : ScopesInBags (fun i => (fam i).scope) t)
    (hod : OwnedDisjoint t) :
    let fam₁ := fun i => pullbackConstraint f (fam i)
    globalFeasDP fam₁ t = globalFeasDP fam t ∧
    globalMinCostDP fam₁ t = globalMinCostDP fam t :=
  domainMap_reflect_of_section f (fun v y => Classical.choose (hsurj v y))
    (fun v y => Classical.choose_spec (hsurj v y)) fam hrip hsc hod

theorem domainMap_count_eq_of_bijective {C : Type c}
    (f : ∀ v : V, D₁ v → D₂ v) (hbij : ∀ v, Function.Bijective (f v))
    (fam : I → QuantConstraint V D₂ C)
    {t : BagTree V I} (hrip : ValidRIP t) (hsc : ScopesInBags (fun i => (fam i).scope) t)
    (hod : OwnedDisjoint t) :
    globalCountDP (fun i => pullbackConstraint f (fam i)) t = globalCountDP fam t := by
  let fam₁ := fun i => pullbackConstraint f (fam i)
  have hsc₁ : ScopesInBags (fun i => (fam₁ i).scope) t := hsc
  apply le_antisymm (domainMap_count_le_of_injective f (fun v => (hbij v).1) fam hrip hsc hod)
  rw [globalCountDP_eq_solutionCount fam₁ hrip hsc₁ hod,
    globalCountDP_eq_solutionCount fam hrip hsc hod]
  unfold solutionCount
  let g : ∀ v : V, D₂ v → D₁ v := fun v y => Classical.choose ((hbij v).2 y)
  have hfg : ∀ v y, f v (g v y) = y := fun v y => Classical.choose_spec ((hbij v).2 y)
  have hinjG : Function.Injective (mapAssign g (S := t.vars)) := by
    intro α₁ α₂ hEq
    funext x
    have h1 := congrArg (f x.1) (congrFun hEq x)
    simpa [mapAssign, hfg] using h1
  let s₁ := Finset.univ.filter (fun α : Assign D₁ t.vars => GlobalSat fam₁ t.constraints t.vars α)
  let s₂ := Finset.univ.filter (fun α : Assign D₂ t.vars => GlobalSat fam t.constraints t.vars α)
  have hsub : s₂.image (mapAssign g) ⊆ s₁ := by
    intro α₁ hα₁
    rcases Finset.mem_image.mp hα₁ with ⟨α₂, hα₂, rfl⟩
    have hsat := (Finset.mem_filter.mp hα₂).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    have hsubi := scope_subset_vars_of_mem_constraints (fun j => (fam j).scope) t hsc i hi
    have hi2 := hsat i hi
    simp only [evalSat, fam₁, pullbackConstraint, dif_pos hsubi] at hi2 ⊢
    have hres : mapAssign f (restrict hsubi (mapAssign g α₂)) = restrict hsubi α₂ := by
      funext x
      exact hfg x.1 (α₂ ⟨x.1, hsubi x.2⟩)
    rwa [hres]
  calc s₂.card
      = (s₂.image (mapAssign g)).card := (Finset.card_image_of_injective s₂ hinjG).symm
    _ ≤ s₁.card := Finset.card_le_card hsub

end DomainTransport

/-!
## 7. Operational Bottom-Up Contraction Reachability vs Equivalence Closure
-/

def ContractStep {V : Type u} [DecidableEq V] {I : Type w} [DecidableEq I]
    (t₁ t₂ : BagTree V I) : Prop :=
  ∃ (B Bc : Finset V) (O Oc : Finset I) (rest : List (BagTree V I)),
    t₁ = .node B O (.node Bc Oc [] :: rest) ∧
    t₂ = .node (B ∪ Bc) (O ∪ Oc) rest

theorem contractStep_preserves_structure {V : Type u} [DecidableEq V]
    {I : Type w} [DecidableEq I] (scopeOf : I → Finset V)
    {t₁ t₂ : BagTree V I} (h : ContractStep t₁ t₂) :
    t₂.vars = t₁.vars ∧
    t₂.constraints = t₁.constraints ∧
    t₂.nodeCount + 1 = t₁.nodeCount ∧
    (ValidRIP t₁ → ValidRIP t₂) ∧
    (ScopesInBags scopeOf t₁ → ScopesInBags scopeOf t₂) ∧
    (OwnedDisjoint t₁ → OwnedDisjoint t₂) := by
  rcases h with ⟨B, Bc, O, Oc, rest, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (B ∪ Bc) ∪ BagTree.varsList rest = B ∪ ((Bc ∪ ∅) ∪ BagTree.varsList rest)
    rw [Finset.union_empty, Finset.union_assoc]
  · change (O ∪ Oc) ∪ BagTree.constraintsList rest = O ∪ ((Oc ∪ ∅) ∪ BagTree.constraintsList rest)
    rw [Finset.union_empty, Finset.union_assoc]
  · change (1 + BagTree.nodeCountList rest) + 1 = 1 + ((1 + 0) + BagTree.nodeCountList rest)
    omega
  · intro ⟨hpc, hsib, _, hripR⟩
    rcases List.pairwise_cons.mp hsib with ⟨hsibH, hsibT⟩
    refine ⟨fun c' hc' => ?_, hsibT.imp (fun h => h.trans Finset.subset_union_left), hripR⟩
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvBBc, hvc'⟩
    have hvB : v ∈ B := by
      rcases Finset.mem_union.mp hvBBc with hvB | hvBc
      · exact hvB
      · exact hsibH c' hc' (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hvBc, hvc'⟩)
    exact hpc c' (List.Mem.tail _ hc') (Finset.mem_inter.mpr ⟨hvB, hvc'⟩)
  · intro ⟨hO, ⟨hOc, _⟩, hscR⟩
    refine ⟨fun i hi => ?_, hscR⟩
    rcases Finset.mem_union.mp hi with hiO | hiOc
    · exact (hO i hiO).trans Finset.subset_union_left
    · exact (hOc i hiOc).trans Finset.subset_union_right
  · intro ⟨hOdisj, hOcDisj, _, hodR⟩
    refine ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, hodR⟩
    · exact hOdisj.mono_right Finset.subset_union_right
    · exact hOcDisj.mono_left Finset.subset_union_left

theorem contractReachable_preserves_semantics {V : Type u} [DecidableEq V]
    {D : V → Type v} [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    {I : Type w} [DecidableEq I] {C : Type c}
    [AddCommMonoid C] [LinearOrder C] [IsOrderedAddMonoid C]
    (fam : I → QuantConstraint V D C)
    {t₁ t₂ : BagTree V I} (h : Relation.ReflTransGen ContractStep t₁ t₂) :
    t₂.nodeCount ≤ t₁.nodeCount ∧
    (ValidRIP t₁ → ScopesInBags (fun i => (fam i).scope) t₁ → OwnedDisjoint t₁ →
      globalFeasDP fam t₁ = globalFeasDP fam t₂ ∧
      globalCountDP fam t₁ = globalCountDP fam t₂ ∧
      globalMinCostDP fam t₁ = globalMinCostDP fam t₂) := by
  have haux :
      t₂.vars = t₁.vars ∧
      t₂.constraints = t₁.constraints ∧
      t₂.nodeCount ≤ t₁.nodeCount ∧
      (ValidRIP t₁ → ValidRIP t₂) ∧
      (ScopesInBags (fun i => (fam i).scope) t₁ → ScopesInBags (fun i => (fam i).scope) t₂) ∧
      (OwnedDisjoint t₁ → OwnedDisjoint t₂) := by
    induction h with
    | refl => exact ⟨rfl, rfl, le_rfl, id, id, id⟩
    | @tail b c _ hstep ih =>
      rcases contractStep_preserves_structure (fun i => (fam i).scope) hstep with
        ⟨hv, hc, hn, hr, hs, ho⟩
      exact ⟨hv.trans ih.1, hc.trans ih.2.1, by omega,
        fun h1 => hr (ih.2.2.2.1 h1),
        fun h1 => hs (ih.2.2.2.2.1 h1),
        fun h1 => ho (ih.2.2.2.2.2 h1)⟩
  refine ⟨haux.2.2.1, fun hrip hsc hod => ?_⟩
  exact ownership_allocation_invariance fam hrip hsc hod
    (haux.2.2.2.1 hrip) (haux.2.2.2.2.1 hsc) (haux.2.2.2.2.2 hod)
    haux.1.symm haux.2.1.symm

theorem contractReachable_ne_eqvGen_counterexample :
    let t₁ : BagTree (Fin 1) Empty := .node {0} ∅ [.node {0} ∅ []]
    let t₂ : BagTree (Fin 1) Empty := .node {0} ∅ []
    ContractStep t₁ t₂ ∧
    Relation.EqvGen ContractStep t₂ t₁ ∧
    ¬ Relation.ReflTransGen ContractStep t₂ t₁ := by
  let t₁ : BagTree (Fin 1) Empty := .node {0} ∅ [.node {0} ∅ []]
  let t₂ : BagTree (Fin 1) Empty := .node {0} ∅ []
  have hstep : ContractStep t₁ t₂ :=
    ⟨{0}, {0}, ∅, ∅, [], rfl, by simp [t₂]⟩
  have heqv : Relation.EqvGen ContractStep t₂ t₁ :=
    Relation.EqvGen.symm t₁ t₂ (Relation.EqvGen.rel t₁ t₂ hstep)
  have hnot : ¬ Relation.ReflTransGen ContractStep t₂ t₁ := by
    intro hr
    have hle : t₁.nodeCount ≤ t₂.nodeCount :=
      (contractReachable_preserves_semantics (D := fun _ => Unit) (C := ℕ) Empty.elim hr).1
    simp [t₁, t₂, BagTree.nodeCount, BagTree.nodeCountList] at hle
  exact ⟨hstep, heqv, hnot⟩

/-!
## 8. Explicit Countermodels and Degenerate Boundary Cases
-/

-- Countermodel 1: Duplicate constraint charges corrupt min-cost and weighted counting,
-- while Boolean feasibility hides the error via idempotence of conjunction.
def cm1Fam : Fin 1 → QuantConstraint (Fin 1) (fun _ => Unit) ℕ :=
  fun _ => ⟨{0}, fun _ => True, fun _ => 1⟩

def cm1WFam : Fin 1 → WeightedConstraint (Fin 1) (fun _ => Unit) ℕ :=
  fun _ => ⟨{0}, fun _ => 2⟩

def cm1Raw : RawBagTree (Fin 1) := .node {0} [.node {0} []]

def cm1DupTree : BagTree (Fin 1) (Fin 1) := .node {0} {0} [.node {0} {0} []]

def cm1DedupTree : BagTree (Fin 1) (Fin 1) :=
  assignOwnership (fun i => (cm1Fam i).scope) cm1Raw {0}

theorem cm1_duplicate_charges_corrupt_quant_not_feas :
    ValidRIP cm1DupTree ∧
    ScopesInBags (fun i => (cm1Fam i).scope) cm1DupTree ∧
    ¬ OwnedDisjoint cm1DupTree ∧
    Multiset.count (0 : Fin 1) cm1DupTree.chargeMultiset = 2 ∧
    OwnedDisjoint cm1DedupTree ∧
    Multiset.count (0 : Fin 1) cm1DedupTree.chargeMultiset = 1 ∧
    globalFeasDP cm1Fam cm1DupTree = true ∧
    globalFeasDP cm1Fam cm1DedupTree = true ∧
    globalMinCostDP cm1Fam cm1DupTree = (2 : WithTop ℕ) ∧
    globalMinCostDP cm1Fam cm1DedupTree = (1 : WithTop ℕ) ∧
    globalWeightDP cm1WFam cm1DupTree = 4 ∧
    globalWeightDP cm1WFam cm1DedupTree = 2 := by
  have hdedup_eq : cm1DedupTree = .node {0} {0} [.node {0} ∅ []] := by
    simp [cm1DedupTree, assignOwnership, assignOwnershipAux, assignOwnershipList, cm1Raw, cm1Fam]
  have hrip_dup : ValidRIP cm1DupTree := by
    refine ⟨fun c hc => ?_, List.pairwise_singleton _ _, ⟨?_, List.Pairwise.nil, trivial⟩, trivial⟩
    · rcases List.mem_singleton.mp hc with rfl
      simp [BagTree.vars, BagTree.varsList, BagTree.bag]
    · intro c hc; cases hc
  have hsc_dup : ScopesInBags (fun i => (cm1Fam i).scope) cm1DupTree := by
    refine ⟨fun i _ => Finset.Subset.refl _, ⟨fun i _ => Finset.Subset.refl _, trivial⟩, trivial⟩
  have hnot_od : ¬ OwnedDisjoint cm1DupTree := by
    rintro ⟨hdisj, _⟩
    have hmem : (0 : Fin 1) ∈ BagTree.constraintsList [.node {0} {0} []] := by
      simp [BagTree.constraintsList, BagTree.constraints]
    exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self 0) hmem
  have hcnt_dup : Multiset.count (0 : Fin 1) cm1DupTree.chargeMultiset = 2 := by
    simp [cm1DupTree, BagTree.chargeMultiset, BagTree.chargeMultisetList]
  have hod_dedup : OwnedDisjoint cm1DedupTree := by
    rw [hdedup_eq]
    refine ⟨by simp [BagTree.constraintsList, BagTree.constraints],
      by simp [BagTree.constraintsList], ⟨by simp [BagTree.constraintsList], trivial⟩, trivial⟩
  have hcnt_dedup : Multiset.count (0 : Fin 1) cm1DedupTree.chargeMultiset = 1 := by
    rw [hdedup_eq]
    simp [BagTree.chargeMultiset, BagTree.chargeMultisetList]
  have hinf_unit : ∀ (f : Assign (fun _ : Fin 1 => Unit) {0} → WithTop ℕ),
      fintypeInf f = f (fun _ => ()) := fun f =>
    le_antisymm (fintypeInf_le f (fun _ => ()))
      (le_fintypeInf (fun a => by rw [Subsingleton.elim a (fun _ => ())]))
  have hsum_unit : ∀ (f : Assign (fun _ : Fin 1 => Unit) {0} → ℕ),
      (∑ a : Assign (fun _ : Fin 1 => Unit) {0}, f a) = f (fun _ => ()) := fun f =>
    Fintype.sum_unique f
  have hfeas_dup : globalFeasDP cm1Fam cm1DupTree = true := by
    simp only [globalFeasDP, decide_eq_true_eq]
    refine ⟨fun _ => (), ?_⟩
    simp only [cm1DupTree, dpFeas, dpFeasList, Bool.and_eq_true, decide_eq_true_eq,
      GlobalSat, evalSat, cm1Fam, Finset.Subset.refl, ↓reduceDIte, implies_true, true_and]
    exact ⟨fun _ => (), Subsingleton.elim _ _, trivial⟩
  have hfeas_dedup : globalFeasDP cm1Fam cm1DedupTree = true := by
    rw [hdedup_eq]
    simp only [globalFeasDP, decide_eq_true_eq]
    refine ⟨fun _ => (), ?_⟩
    simp only [dpFeas, dpFeasList, Bool.and_eq_true, decide_eq_true_eq,
      GlobalSat, evalSat, cm1Fam, Finset.Subset.refl, ↓reduceDIte, implies_true, true_and]
    exact ⟨fun _ => (), Subsingleton.elim _ _, trivial⟩
  have hmin_dup : globalMinCostDP cm1Fam cm1DupTree = (2 : WithTop ℕ) := by
    unfold globalMinCostDP
    rw [hinf_unit]
    simp only [cm1DupTree, dpMinCost, dpMinCostList, hinf_unit, add_zero]
    have hag : Agrees (fun _ : { v : Fin 1 // v ∈ ({0} : Finset (Fin 1)) } => ())
        (fun _ : { v : Fin 1 // v ∈ ({0} : Finset (Fin 1)) } => ()) := rfl
    rw [if_pos hag]
    have h1 : globalCostWithTop cm1Fam {0} {0} (fun _ => ()) = (1 : WithTop ℕ) := by
      simp [globalCostWithTop, GlobalSat, globalCharge, evalSat, evalCharge, cm1Fam]
    rw [h1]
    rfl
  have hmin_dedup : globalMinCostDP cm1Fam cm1DedupTree = (1 : WithTop ℕ) := by
    rw [hdedup_eq]
    unfold globalMinCostDP
    rw [hinf_unit]
    simp only [dpMinCost, dpMinCostList, hinf_unit, add_zero]
    have hag : Agrees (fun _ : { v : Fin 1 // v ∈ ({0} : Finset (Fin 1)) } => ())
        (fun _ : { v : Fin 1 // v ∈ ({0} : Finset (Fin 1)) } => ()) := rfl
    rw [if_pos hag]
    have h1 : globalCostWithTop cm1Fam {0} {0} (fun _ => ()) = (1 : WithTop ℕ) := by
      simp [globalCostWithTop, GlobalSat, globalCharge, evalSat, evalCharge, cm1Fam]
    have h0 : globalCostWithTop cm1Fam ∅ {0} (fun _ => ()) = (0 : WithTop ℕ) := by
      simp [globalCostWithTop, GlobalSat, globalCharge]
    rw [h1, h0, add_zero]
  have hw_dup : globalWeightDP cm1WFam cm1DupTree = 4 := by
    unfold globalWeightDP
    rw [hsum_unit]
    simp only [cm1DupTree, dpWeight, dpWeightList, hsum_unit, mul_one]
    have hag : Agrees (fun _ : { v : Fin 1 // v ∈ ({0} : Finset (Fin 1)) } => ())
        (fun _ : { v : Fin 1 // v ∈ ({0} : Finset (Fin 1)) } => ()) := rfl
    rw [if_pos hag]
    have h2 : globalWeight cm1WFam {0} {0} (fun _ => ()) = 2 := by
      simp [globalWeight, evalWeight, cm1WFam]
    rw [h2]
  have hw_dedup : globalWeightDP cm1WFam cm1DedupTree = 2 := by
    rw [hdedup_eq]
    unfold globalWeightDP
    rw [hsum_unit]
    simp only [dpWeight, dpWeightList, hsum_unit, mul_one]
    have hag : Agrees (fun _ : { v : Fin 1 // v ∈ ({0} : Finset (Fin 1)) } => ())
        (fun _ : { v : Fin 1 // v ∈ ({0} : Finset (Fin 1)) } => ()) := rfl
    rw [if_pos hag]
    have h2 : globalWeight cm1WFam {0} {0} (fun _ => ()) = 2 := by
      simp [globalWeight, evalWeight, cm1WFam]
    have h1 : globalWeight cm1WFam ∅ {0} (fun _ => ()) = 1 := by
      simp [globalWeight]
    rw [h2, h1, mul_one]
  exact ⟨hrip_dup, hsc_dup, hnot_od, hcnt_dup, hod_dedup, hcnt_dedup,
    hfeas_dup, hfeas_dedup, hmin_dup, hmin_dedup, hw_dup, hw_dedup⟩

-- Countermodel 2: Broken Running Intersection Property corrupts feasibility, counting, and min-cost.
def cm2Fam : Fin 2 → QuantConstraint (Fin 1) (fun _ => Bool) ℕ := fun i =>
  if i = 0 then ⟨{0}, fun α => α ⟨0, Finset.mem_singleton_self 0⟩ = false, fun _ => 0⟩
  else ⟨{0}, fun α => α ⟨0, Finset.mem_singleton_self 0⟩ = true, fun _ => 0⟩

def cm2BadTree : BagTree (Fin 1) (Fin 2) :=
  .node {0} {0} [.node ∅ ∅ [.node {0} {1} []]]

private def boolEquivAssignFin1 : Bool ≃ Assign (fun _ : Fin 1 => Bool) {0} where
  toFun b _ := b
  invFun α := α ⟨0, Finset.mem_singleton_self 0⟩
  left_inv _ := rfl
  right_inv α := by
    funext ⟨v, hv⟩
    rcases Finset.mem_singleton.mp hv with rfl
    rfl

theorem cm2_broken_rip_corrupts_all_three_semantics :
    ¬ ValidRIP cm2BadTree ∧
    ScopesInBags (fun i => (cm2Fam i).scope) cm2BadTree ∧
    OwnedDisjoint cm2BadTree ∧
    (¬ ∃ α : Assign (fun _ : Fin 1 => Bool) cm2BadTree.vars,
      GlobalSat cm2Fam cm2BadTree.constraints cm2BadTree.vars α) ∧
    solutionCount cm2Fam cm2BadTree = 0 ∧
    globalFeasDP cm2Fam cm2BadTree = true ∧
    globalCountDP cm2Fam cm2BadTree = 1 ∧
    globalMinCostDP cm2Fam cm2BadTree = (0 : WithTop ℕ) := by
  have hnot_rip : ¬ ValidRIP cm2BadTree := by
    rintro ⟨hpc, _⟩
    have h0 : (0 : Fin 1) ∈ ({0} : Finset (Fin 1)) ∩ (.node ∅ ∅ [.node {0} {1} []] :
        BagTree (Fin 1) (Fin 2)).vars := by
      simp [BagTree.vars, BagTree.varsList]
    have hmem := hpc (.node ∅ ∅ [.node {0} {1} []]) (List.Mem.head []) h0
    simp [BagTree.bag] at hmem
  have hsc : ScopesInBags (fun i => (cm2Fam i).scope) cm2BadTree := by
    refine ⟨fun i hi => by rw [Finset.mem_singleton.mp hi]; simp [cm2Fam],
      ⟨⟨fun _ hi => by cases hi,
        ⟨fun i hi => by rw [Finset.mem_singleton.mp hi]; simp [cm2Fam], trivial⟩, trivial⟩,
       trivial⟩⟩
  have hod : OwnedDisjoint cm2BadTree := by
    refine ⟨by simp [BagTree.constraintsList, BagTree.constraints],
      by simp [BagTree.constraintsList],
      ⟨by simp [BagTree.constraintsList],
        by simp [BagTree.constraintsList],
        ⟨by simp [BagTree.constraintsList], trivial⟩, trivial⟩, trivial⟩
  have hvars : cm2BadTree.vars = {0} := by
    simp [cm2BadTree, BagTree.vars, BagTree.varsList]
  have hunsat : ¬ ∃ α : Assign (fun _ : Fin 1 => Bool) cm2BadTree.vars,
      GlobalSat cm2Fam cm2BadTree.constraints cm2BadTree.vars α := by
    rintro ⟨α, hsat⟩
    have h0mem : (0 : Fin 2) ∈ cm2BadTree.constraints := by
      simp [cm2BadTree, BagTree.constraints, BagTree.constraintsList]
    have h1mem : (1 : Fin 2) ∈ cm2BadTree.constraints := by
      simp [cm2BadTree, BagTree.constraints, BagTree.constraintsList]
    have hs0 := hsat 0 h0mem
    have hs1 := hsat 1 h1mem
    have hsub0 : (cm2Fam 0).scope ⊆ cm2BadTree.vars := by rw [hvars]; simp [cm2Fam]
    have hsub1 : (cm2Fam 1).scope ⊆ cm2BadTree.vars := by rw [hvars]; simp [cm2Fam]
    simp only [evalSat, dif_pos hsub0, cm2Fam, ↓reduceIte, restrict] at hs0
    simp only [evalSat, dif_pos hsub1, cm2Fam, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat,
      ↓reduceIte, restrict] at hs1
    have hft : false = true := hs0.symm.trans hs1
    cases hft
  have hsol0 : solutionCount cm2Fam cm2BadTree = 0 := by
    unfold solutionCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro α _ hsat
    exact hunsat ⟨α, hsat⟩
  let βE : Assign (fun _ : Fin 1 => Bool) ∅ := fun x => False.elim (Finset.notMem_empty x.1 x.2)
  have hAgE_l : ∀ β : Assign (fun _ : Fin 1 => Bool) {0}, Agrees β βE := fun _ => by
    funext ⟨v, hv⟩; simp at hv
  have hAgE_r : ∀ γ : Assign (fun _ : Fin 1 => Bool) {0}, Agrees βE γ := fun _ => by
    funext ⟨v, hv⟩; simp at hv
  have hfeas_bad : globalFeasDP cm2Fam cm2BadTree = true := by
    simp only [globalFeasDP, decide_eq_true_eq]
    refine ⟨boolEquivAssignFin1 false, ?_⟩
    simp only [cm2BadTree, dpFeas, dpFeasList, Bool.and_eq_true, decide_eq_true_eq, and_true]
    refine ⟨fun i hi => by rw [Finset.mem_singleton.mp hi]; simp [evalSat, cm2Fam, boolEquivAssignFin1, restrict],
      ⟨βE, hAgE_l _, fun _ hi => by cases hi,
        ⟨boolEquivAssignFin1 true, hAgE_r _,
          fun i hi => by rw [Finset.mem_singleton.mp hi]; simp [evalSat, cm2Fam, boolEquivAssignFin1, restrict]⟩⟩⟩
  have hcount_leaf : ∀ b : Bool,
      dpCount cm2Fam (.node {0} {1} []) (boolEquivAssignFin1 b) = if b = true then 1 else 0 := by
    intro b
    cases b <;>
      simp [dpCount, dpWeight, dpWeightList, globalWeight, evalWeight, toCountConstraint,
        cm2Fam, boolEquivAssignFin1, restrict]
  have hcount_mid : dpCount cm2Fam (.node ∅ ∅ [.node {0} {1} []]) βE = 1 := by
    simp only [dpCount, dpWeight, dpWeightList, globalWeight, Finset.prod_empty, one_mul, mul_one]
    have hsum : (∑ γ : Assign (fun _ : Fin 1 => Bool) {0},
        if Agrees βE γ then dpWeight (fun i => toCountConstraint (cm2Fam i)) (.node {0} {1} []) γ else 0) =
        ∑ b : Bool, dpCount cm2Fam (.node {0} {1} []) (boolEquivAssignFin1 b) := by
      refine (Fintype.sum_equiv boolEquivAssignFin1 _ _ (fun b => ?_)).symm
      rw [if_pos (hAgE_r _)]
      rfl
    rw [hsum, Fintype.sum_bool, hcount_leaf true, hcount_leaf false]
  have hcount_bad : globalCountDP cm2Fam cm2BadTree = 1 := by
    unfold globalCountDP globalWeightDP
    rw [← Fintype.sum_equiv boolEquivAssignFin1 _ _ (fun _ => rfl), Fintype.sum_bool]
    have hsumE : ∀ b : Bool,
        (∑ γ : Assign (fun _ : Fin 1 => Bool) ∅,
          if Agrees (boolEquivAssignFin1 b) γ then
            dpWeight (fun i => toCountConstraint (cm2Fam i)) (.node ∅ ∅ [.node {0} {1} []]) γ
          else 0) = 1 := fun b => by
      have huniq : ∀ γ : Assign (fun _ : Fin 1 => Bool) ∅, γ = βE := fun γ =>
        Subsingleton.elim γ βE
      rw [Finset.sum_eq_single βE (fun γ _ hne => absurd (huniq γ) hne)
        (fun h => absurd (Finset.mem_univ βE) h), if_pos (hAgE_l _)]
      exact hcount_mid
    have hT : dpWeight (fun i => toCountConstraint (cm2Fam i)) cm2BadTree (boolEquivAssignFin1 true) = 0 := by
      simp [cm2BadTree, dpWeight, dpWeightList, globalWeight, evalWeight, toCountConstraint,
        cm2Fam, boolEquivAssignFin1, restrict]
    have hF : dpWeight (fun i => toCountConstraint (cm2Fam i)) cm2BadTree (boolEquivAssignFin1 false) = 1 := by
      dsimp only [cm2BadTree, dpWeight, dpWeightList]
      rw [mul_one, hsumE false, mul_one]
      simp [globalWeight, evalWeight, toCountConstraint, cm2Fam, boolEquivAssignFin1, restrict]
    rw [hT, hF]
  have hmin_bad : globalMinCostDP cm2Fam cm2BadTree = (0 : WithTop ℕ) := by
    apply le_antisymm _ (le_fintypeInf (fun _ => by exact zero_le _))
    have hle := fintypeInf_le (dpMinCost cm2Fam cm2BadTree) (boolEquivAssignFin1 false)
    refine le_trans hle ?_
    dsimp only [cm2BadTree, dpMinCost, dpMinCostList]
    have hroot : globalCostWithTop cm2Fam {0} {0} (boolEquivAssignFin1 false) = (0 : WithTop ℕ) := by
      simp [globalCostWithTop, GlobalSat, globalCharge, evalSat, evalCharge, cm2Fam,
        boolEquivAssignFin1, restrict]
    have hmid : dpMinCost cm2Fam (.node ∅ ∅ [.node {0} {1} []]) βE ≤ (0 : WithTop ℕ) := by
      dsimp only [dpMinCost, dpMinCostList]
      have h0 : globalCostWithTop cm2Fam ∅ ∅ βE = (0 : WithTop ℕ) := by
        simp [globalCostWithTop, GlobalSat, globalCharge]
      rw [h0, zero_add, add_zero]
      have hleaf := fintypeInf_le (fun γ : Assign (fun _ : Fin 1 => Bool) {0} =>
        if Agrees βE γ then dpMinCost cm2Fam (.node {0} {1} []) γ else ⊤) (boolEquivAssignFin1 true)
      rw [if_pos (hAgE_r _)] at hleaf
      have hleaf0 : dpMinCost cm2Fam (.node {0} {1} []) (boolEquivAssignFin1 true) = (0 : WithTop ℕ) := by
        simp [dpMinCost, dpMinCostList, globalCostWithTop, GlobalSat, globalCharge,
          evalSat, evalCharge, cm2Fam, boolEquivAssignFin1, restrict]
      exact hleaf.trans (le_of_eq hleaf0)
    have hstep := fintypeInf_le (fun γ : Assign (fun _ : Fin 1 => Bool) ∅ =>
      if Agrees (boolEquivAssignFin1 false) γ then
        dpMinCost cm2Fam (.node ∅ ∅ [.node {0} {1} []]) γ
      else ⊤) βE
    rw [if_pos (hAgE_l _)] at hstep
    rw [hroot, zero_add, add_zero]
    exact hstep.trans hmid
  exact ⟨hnot_rip, hsc, hod, hunsat, hsol0, hfeas_bad, hcount_bad, hmin_bad⟩

-- Countermodel 3: Feasibility vs minimality and non-uniqueness of optimal witnesses under zero costs.
def cm3Fam : Fin 1 → QuantConstraint (Fin 1) (fun _ => Fin 3) ℕ :=
  fun _ => ⟨{0}, fun _ => True, fun α => if α ⟨0, Finset.mem_singleton_self 0⟩ = 2 then 1 else 0⟩

def cm3Tree : BagTree (Fin 1) (Fin 1) := .node {0} {0} []

theorem cm3_feasibility_vs_minimality_and_zero_cost_ties :
    ValidRIP cm3Tree ∧
    ScopesInBags (fun i => (cm3Fam i).scope) cm3Tree ∧
    OwnedDisjoint cm3Tree ∧
    globalFeasDP cm3Fam cm3Tree = true ∧
    globalCountDP cm3Fam cm3Tree = 3 ∧
    globalMinCostDP cm3Fam cm3Tree = (0 : WithTop ℕ) ∧
    (∃ α₀ α₁ α₂ : Assign (fun _ : Fin 1 => Fin 3) cm3Tree.vars,
      α₀ ≠ α₁ ∧
      GlobalSat cm3Fam cm3Tree.constraints cm3Tree.vars α₀ ∧
      GlobalSat cm3Fam cm3Tree.constraints cm3Tree.vars α₁ ∧
      GlobalSat cm3Fam cm3Tree.constraints cm3Tree.vars α₂ ∧
      globalCharge cm3Fam cm3Tree.constraints cm3Tree.vars α₀ = 0 ∧
      globalCharge cm3Fam cm3Tree.constraints cm3Tree.vars α₁ = 0 ∧
      globalCharge cm3Fam cm3Tree.constraints cm3Tree.vars α₂ = 1) := by
  have hrip : ValidRIP cm3Tree := ⟨fun _ h => by cases h, List.Pairwise.nil, trivial⟩
  have hsc : ScopesInBags (fun i => (cm3Fam i).scope) cm3Tree :=
    ⟨fun _ _ => Finset.Subset.refl _, trivial⟩
  have hod : OwnedDisjoint cm3Tree := ⟨by simp [BagTree.constraintsList], trivial⟩
  let e : Fin 3 ≃ Assign (fun _ : Fin 1 => Fin 3) cm3Tree.vars :=
    { toFun := fun k _ => k
      invFun := fun α => α ⟨0, by simp [cm3Tree, BagTree.vars, BagTree.varsList]⟩
      left_inv := fun _ => rfl
      right_inv := fun α => by
        funext ⟨v, hv⟩
        have hv0 : v = 0 := by simpa [cm3Tree, BagTree.vars, BagTree.varsList] using hv
        subst hv0; rfl }
  have hsat_all : ∀ α : Assign (fun _ : Fin 1 => Fin 3) cm3Tree.vars,
      GlobalSat cm3Fam cm3Tree.constraints cm3Tree.vars α := by
    intro α i _
    have hsub : (cm3Fam i).scope ⊆ cm3Tree.vars := by simp [cm3Fam, cm3Tree, BagTree.vars, BagTree.varsList]
    simp [evalSat, dif_pos hsub, cm3Fam]
  have hfeas : globalFeasDP cm3Fam cm3Tree = true :=
    (globalFeasDP_iff cm3Fam hrip hsc).mpr ⟨e 0, hsat_all (e 0)⟩
  have hcnt : globalCountDP cm3Fam cm3Tree = 3 := by
    rw [globalCountDP_eq_solutionCount cm3Fam hrip hsc hod]
    unfold solutionCount
    have hf : Finset.univ.filter (fun α : Assign (fun _ : Fin 1 => Fin 3) cm3Tree.vars =>
        GlobalSat cm3Fam cm3Tree.constraints cm3Tree.vars α) = Finset.univ := by
      rw [Finset.filter_eq_self]
      exact fun α _ => hsat_all α
    rw [hf, Finset.card_univ, ← Fintype.card_congr e, Fintype.card_fin]
  have hchg : ∀ k : Fin 3,
      globalCharge cm3Fam cm3Tree.constraints cm3Tree.vars (e k) = if k = 2 then 1 else 0 := by
    intro k
    have hcons : cm3Tree.constraints = {0} := by
      simp [cm3Tree, BagTree.constraints, BagTree.constraintsList]
    have hsub : (cm3Fam 0).scope ⊆ cm3Tree.vars := by
      simp [cm3Fam, cm3Tree, BagTree.vars, BagTree.varsList]
    rw [hcons]
    simp [globalCharge, evalCharge, dif_pos hsub, cm3Fam, e, restrict]
  have hmin : globalMinCostDP cm3Fam cm3Tree = (0 : WithTop ℕ) := by
    rw [globalMinCostDP_eq_inf_all cm3Fam hrip hsc hod]
    apply le_antisymm _ (le_fintypeInf (fun _ => zero_le _))
    have hle := fintypeInf_le (fun α : Assign (fun _ : Fin 1 => Fin 3) cm3Tree.vars =>
      globalCostWithTop cm3Fam cm3Tree.constraints cm3Tree.vars α) (e 0)
    have h0 : globalCostWithTop cm3Fam cm3Tree.constraints cm3Tree.vars (e 0) = (0 : WithTop ℕ) := by
      simp [globalCostWithTop, hsat_all (e 0), hchg 0]
    exact hle.trans (le_of_eq h0)
  refine ⟨hrip, hsc, hod, hfeas, hcnt, hmin, e 0, e 1, e 2, ?_,
    hsat_all (e 0), hsat_all (e 1), hsat_all (e 2), by simp [hchg 0], by simp [hchg 1], by simp [hchg 2]⟩
  intro hEq
  have h01 : (0 : Fin 3) = 1 := e.injective hEq
  exact absurd (congrArg Fin.val h01) (by decide)

-- Countermodel 4: Empty variable sets, empty constraint sets, empty domains, and negative costs.
theorem cm4_empty_degenerate_and_negative_costs :
    (let tE : BagTree Empty Empty := .node ∅ ∅ []
     let fE : Empty → QuantConstraint Empty Empty.elim ℕ := Empty.elim
     globalFeasDP fE tE = true ∧ globalCountDP fE tE = 1 ∧ globalMinCostDP fE tE = (0 : WithTop ℕ)) ∧
    (let tEU : BagTree Empty Unit := .node ∅ {()} []
     let fEU : Unit → QuantConstraint Empty Empty.elim ℕ := fun _ => ⟨∅, fun _ => False, fun _ => 0⟩
     globalFeasDP fEU tEU = false ∧ globalCountDP fEU tEU = 0 ∧ globalMinCostDP fEU tEU = ⊤) ∧
    (let tED : BagTree (Fin 1) Empty := .node {0} ∅ []
     let fED : Empty → QuantConstraint (Fin 1) (fun _ => Empty) ℕ := Empty.elim
     globalFeasDP fED tED = false ∧ globalCountDP fED tED = 0 ∧ globalMinCostDP fED tED = ⊤) ∧
    (let tN : BagTree (Fin 1) (Fin 1) := .node {0} {0} []
     let fN : Fin 1 → QuantConstraint (Fin 1) (fun _ => Bool) ℤ :=
       fun _ => ⟨{0}, fun _ => True, fun α => if α ⟨0, Finset.mem_singleton_self 0⟩ then -3 else -1⟩
     globalMinCostDP fN tN = ((-3 : ℤ) : WithTop ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let tE : BagTree Empty Empty := .node ∅ ∅ []
    let fE : Empty → QuantConstraint Empty Empty.elim ℕ := Empty.elim
    let α0 : Assign Empty.elim (∅ : Finset Empty) := fun x => Empty.elim x.1
    have huniq : ∀ α : Assign Empty.elim (∅ : Finset Empty), α = α0 := fun α =>
      funext (fun x => Empty.elim x.1)
    refine ⟨by simp only [globalFeasDP, decide_eq_true_eq]; exact ⟨α0, by simp [tE, dpFeas, dpFeasList, GlobalSat]⟩,
      ?_, ?_⟩
    · unfold globalCountDP globalWeightDP
      rw [Finset.sum_eq_single α0 (fun a _ h => absurd (huniq a) h) (fun h => absurd (Finset.mem_univ _) h)]
      simp [tE, dpWeight, dpWeightList, globalWeight]
    · unfold globalMinCostDP
      apply le_antisymm
      · exact (fintypeInf_le _ α0).trans (by simp [tE, dpMinCost, dpMinCostList, globalCostWithTop, GlobalSat, globalCharge])
      · exact le_fintypeInf (fun a => by rw [huniq a]; simp [tE, dpMinCost, dpMinCostList, globalCostWithTop, GlobalSat, globalCharge])
  · let tEU : BagTree Empty Unit := .node ∅ {()} []
    let fEU : Unit → QuantConstraint Empty Empty.elim ℕ := fun _ => ⟨∅, fun _ => False, fun _ => 0⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [globalFeasDP, decide_eq_false_iff_not, not_exists]
      intro β hβ
      simp [tEU, dpFeas, dpFeasList, GlobalSat, evalSat, fEU] at hβ
    · unfold globalCountDP globalWeightDP
      refine Finset.sum_eq_zero (fun β _ => ?_)
      simp [tEU, dpWeight, dpWeightList, globalWeight, evalWeight, toCountConstraint, fEU]
    · unfold globalMinCostDP
      apply le_antisymm le_top
      refine le_fintypeInf (fun β => ?_)
      simp [tEU, dpMinCost, dpMinCostList, globalCostWithTop, GlobalSat, evalSat, fEU]
  · let tED : BagTree (Fin 1) Empty := .node {0} ∅ []
    let fED : Empty → QuantConstraint (Fin 1) (fun _ => Empty) ℕ := Empty.elim
    have hemp : IsEmpty (Assign (fun _ : Fin 1 => Empty) {0}) :=
      ⟨fun α => Empty.elim (α ⟨0, Finset.mem_singleton_self 0⟩)⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [globalFeasDP, decide_eq_false_iff_not, not_exists]
      intro β _
      exact hemp.false β
    · unfold globalCountDP globalWeightDP
      exact Finset.sum_eq_zero (fun β _ => False.elim (hemp.false β))
    · unfold globalMinCostDP
      apply le_antisymm le_top
      exact le_fintypeInf (fun β => False.elim (hemp.false β))
  · let tN : BagTree (Fin 1) (Fin 1) := .node {0} {0} []
    let fN : Fin 1 → QuantConstraint (Fin 1) (fun _ => Bool) ℤ :=
      fun _ => ⟨{0}, fun _ => True, fun α => if α ⟨0, Finset.mem_singleton_self 0⟩ then -3 else -1⟩
    unfold globalMinCostDP
    rw [← fintypeInf_congr_equiv boolEquivAssignFin1]
    apply le_antisymm
    · have hle := fintypeInf_le (fun b : Bool => dpMinCost fN tN (boolEquivAssignFin1 b)) true
      refine hle.trans (le_of_eq ?_)
      simp [tN, dpMinCost, dpMinCostList, globalCostWithTop, GlobalSat, globalCharge,
        evalSat, evalCharge, fN, boolEquivAssignFin1, restrict]
    · refine le_fintypeInf (fun b => ?_)
      cases b <;>
        simp [tN, dpMinCost, dpMinCostList, globalCostWithTop, GlobalSat, globalCharge,
          evalSat, evalCharge, fN, boolEquivAssignFin1, restrict]

-- Countermodel 5: Non-surjective domain embedding preserves feasibility forward,
-- yet fails to reflect feasibility and strictly changes counts and minimum costs.
theorem cm5_nonsurjective_domain_map_fails_reflection :
    let f : ∀ _ : Fin 1, Unit → Bool := fun _ _ => false
    let fam : Fin 1 → QuantConstraint (Fin 1) (fun _ => Bool) ℕ :=
      fun _ => ⟨{0}, fun α => α ⟨0, Finset.mem_singleton_self 0⟩ = true, fun _ => 0⟩
    let fam₁ := fun i => pullbackConstraint f (fam i)
    let t : BagTree (Fin 1) (Fin 1) := .node {0} {0} []
    ¬ Function.Surjective (f 0) ∧
    globalFeasDP fam t = true ∧
    globalFeasDP fam₁ t = false ∧
    globalCountDP fam₁ t = 0 ∧
    globalCountDP fam t = 1 ∧
    globalMinCostDP fam t = (0 : WithTop ℕ) ∧
    globalMinCostDP fam₁ t = ⊤ := by
  let f : ∀ _ : Fin 1, Unit → Bool := fun _ _ => false
  let fam : Fin 1 → QuantConstraint (Fin 1) (fun _ => Bool) ℕ :=
    fun _ => ⟨{0}, fun α => α ⟨0, Finset.mem_singleton_self 0⟩ = true, fun _ => 0⟩
  let fam₁ := fun i => pullbackConstraint f (fam i)
  let t : BagTree (Fin 1) (Fin 1) := .node {0} {0} []
  refine ⟨fun hs => let ⟨_, h⟩ := hs true; by cases h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [globalFeasDP, decide_eq_true_eq]
    refine ⟨boolEquivAssignFin1 true, ?_⟩
    simp [t, dpFeas, dpFeasList, GlobalSat, evalSat, fam, boolEquivAssignFin1, restrict]
  · simp only [globalFeasDP, decide_eq_false_iff_not, not_exists]
    intro β hβ
    simp [t, dpFeas, dpFeasList, GlobalSat, evalSat, fam₁, pullbackConstraint, fam,
      mapAssign, f] at hβ
  · unfold globalCountDP globalWeightDP
    refine Finset.sum_eq_zero (fun β _ => ?_)
    simp [t, dpWeight, dpWeightList, globalWeight, evalWeight, toCountConstraint,
      fam₁, pullbackConstraint, fam, mapAssign, f]
  · unfold globalCountDP globalWeightDP
    rw [← Fintype.sum_equiv boolEquivAssignFin1 _ _ (fun _ => rfl), Fintype.sum_bool]
    have hT : dpWeight (fun i => toCountConstraint (fam i)) t (boolEquivAssignFin1 true) = 1 := by
      simp [t, dpWeight, dpWeightList, globalWeight, evalWeight, toCountConstraint,
        fam, boolEquivAssignFin1, restrict]
    have hF : dpWeight (fun i => toCountConstraint (fam i)) t (boolEquivAssignFin1 false) = 0 := by
      simp [t, dpWeight, dpWeightList, globalWeight, evalWeight, toCountConstraint,
        fam, boolEquivAssignFin1, restrict]
    rw [hT, hF]
  · unfold globalMinCostDP
    apply le_antisymm _ (le_fintypeInf (fun _ => zero_le _))
    exact (fintypeInf_le _ (boolEquivAssignFin1 true)).trans
      (le_of_eq (by simp [t, dpMinCost, dpMinCostList, globalCostWithTop, GlobalSat,
        globalCharge, evalSat, evalCharge, fam, boolEquivAssignFin1, restrict]))
  · unfold globalMinCostDP
    apply le_antisymm le_top
    refine le_fintypeInf (fun β => ?_)
    simp [t, dpMinCost, dpMinCostList, globalCostWithTop, GlobalSat, evalSat,
      fam₁, pullbackConstraint, fam, mapAssign, f]

end QuantitativeGlobalization

#print axioms QuantitativeGlobalization.chargeMultiset_eq_constraints_val
#print axioms QuantitativeGlobalization.chargeMultiset_count_eq_one_or_zero
#print axioms QuantitativeGlobalization.assignOwnership_complete
#print axioms QuantitativeGlobalization.treeCharge_eq_globalCharge
#print axioms QuantitativeGlobalization.treeWeight_eq_globalWeight
#print axioms QuantitativeGlobalization.dpFeas_node_sep_recurrence
#print axioms QuantitativeGlobalization.dpFeas_iff_exists_extension
#print axioms QuantitativeGlobalization.globalFeasDP_iff
#print axioms QuantitativeGlobalization.dpWeight_node_sep_recurrence
#print axioms QuantitativeGlobalization.dpWeight_eq_sum_extensions
#print axioms QuantitativeGlobalization.globalWeightDP_eq_sum_all
#print axioms QuantitativeGlobalization.globalCountDP_eq_solutionCount
#print axioms QuantitativeGlobalization.globalCountDP_pos_iff_feasible
#print axioms QuantitativeGlobalization.dpMinCost_node_sep_recurrence
#print axioms QuantitativeGlobalization.dpMinCost_eq_inf_extensions
#print axioms QuantitativeGlobalization.globalMinCostDP_eq_inf_all
#print axioms QuantitativeGlobalization.globalMinCostDP_ne_top_iff_feasible
#print axioms QuantitativeGlobalization.exists_globalMinCost_witness
#print axioms QuantitativeGlobalization.reconstructFeas_spec
#print axioms QuantitativeGlobalization.globalReconstructFeas_spec
#print axioms QuantitativeGlobalization.reconstructMinCost_spec
#print axioms QuantitativeGlobalization.globalReconstructMinCost_spec
#print axioms QuantitativeGlobalization.ownership_allocation_invariance
#print axioms QuantitativeGlobalization.domainMap_preserve_and_compare
#print axioms QuantitativeGlobalization.domainMap_count_le_of_injective
#print axioms QuantitativeGlobalization.domainMap_reflect_of_section
#print axioms QuantitativeGlobalization.domainMap_reflect_of_surjective
#print axioms QuantitativeGlobalization.domainMap_count_eq_of_bijective
#print axioms QuantitativeGlobalization.contractReachable_preserves_semantics
#print axioms QuantitativeGlobalization.contractReachable_ne_eqvGen_counterexample
#print axioms QuantitativeGlobalization.cm1_duplicate_charges_corrupt_quant_not_feas
#print axioms QuantitativeGlobalization.cm2_broken_rip_corrupts_all_three_semantics
#print axioms QuantitativeGlobalization.cm3_feasibility_vs_minimality_and_zero_cost_ties
#print axioms QuantitativeGlobalization.cm4_empty_degenerate_and_negative_costs
#print axioms QuantitativeGlobalization.cm5_nonsurjective_domain_map_fails_reflection