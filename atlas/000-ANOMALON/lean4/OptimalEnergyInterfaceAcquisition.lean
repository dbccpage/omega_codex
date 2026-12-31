/-
FRAGMENT. This file does not compile: the definitions it depends on are lost.
Nothing cites it, and no statement in it counts as proved.
-/
          intro i hi
          exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_toFinset.mp (hSM' hi)))
        have hcert_mem : sp.1 ∈ Ω := by
          refine List.mem_filterMap.mpr ⟨S, hSmem, ?_⟩
          dsimp only [certForSubset, sp]
          rw [dif_pos hSM']
          dsimp only
          rw [hdec]
          cases r
          rfl
        exact ((isObstructionCert_iff_base_and_not_hits P S sp.1).mp sp.2.1).2 (hhit sp.1 hcert_mem)

-- Exact duality characterization of global minimum cost via sparse base certificates.
theorem isOptimalInterface_iff_exists_sparse_dual_cert {C : Type c} [LinearOrder C]
    (P : EnergyInterfaceProblem K E B ι) (M : Finset ι)
    (setCost : Finset ι → C) (S : Finset ι) (hSM : S ⊆ M) :
    IsOptimalInterface P M setCost S ↔
      AffineSynthesizable P S ∧
      ∃ Ω : List (E → K),
        (∀ μ ∈ Ω, IsBaseCert P μ ∧ (certSupport μ).card ≤ Fintype.card B + M.card + 1) ∧
        (∀ S' : Finset ι, S' ⊆ M → HittingSet P Ω S' → setCost S ≤ setCost S') := by
  constructor
  · intro hopt
    rcases exists_exact_sparse_certBasis P M with ⟨Ω, hΩ, hiff⟩
    refine ⟨hopt.2.1, Ω, hΩ, fun S' hS'M hhit => ?_⟩
    exact hopt.2.2 S' hS'M ((hiff S' hS'M).mpr hhit)
  · rintro ⟨hsyn, Ω, hΩ, hmin⟩
    exact isOptimalInterface_of_dual_cert P M setCost S Ω hSM hsyn (fun μ hμ => (hΩ μ hμ).1) hmin

-- Degenerate cases: empty constraints, empty menu, and identically zero costs.
theorem empty_constraints_affineSynthesizable [IsEmpty E]
    (P : EnergyInterfaceProblem K E B ι) (S : Finset ι) :
    AffineSynthesizable P S ∧ StrictAffineSynthesizable P S :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ _ => rfl, fun e => isEmptyElim e⟩,
   ⟨fun _ => 0, fun _ => 0, fun _ _ => rfl, fun e => isEmptyElim e⟩⟩

theorem empty_menu_optimal_iff {C : Type c} [LinearOrder C]
    (P : EnergyInterfaceProblem K E B ι) (setCost : Finset ι → C) (S : Finset ι) :
    IsOptimalInterface P ∅ setCost S ↔ S = ∅ ∧ AffineSynthesizable P ∅ := by
  constructor
  · rintro ⟨hsub, hsyn, _⟩
    have hS : S = ∅ := Finset.subset_empty.mp hsub
    subst hS
    exact ⟨rfl, hsyn⟩
  · rintro ⟨rfl, hsyn⟩
    refine ⟨Finset.Subset.refl ∅, hsyn, fun S' hsub _ => ?_⟩
    rw [Finset.subset_empty.mp hsub]

theorem zero_cost_optimal_iff {C : Type c} [AddCommMonoid C] [LinearOrder C]
    (P : EnergyInterfaceProblem K E B ι) (M : Finset ι) (cost : ι → C)
    (hzero : ∀ i ∈ M, cost i = 0) (S : Finset ι) :
    IsOptimalInterface P M (additiveCost cost) S ↔ S ⊆ M ∧ AffineSynthesizable P S := by
  constructor
  · rintro ⟨hSM, hsyn, _⟩
    exact ⟨hSM, hsyn⟩
  · rintro ⟨hSM, hsyn⟩
    refine ⟨hSM, hsyn, fun S' hS'M _ => ?_⟩
    have h1 : additiveCost cost S = 0 :=
      Finset.sum_eq_zero (fun i hi => hzero i (hSM hi))
    have h2 : additiveCost cost S' = 0 :=
      Finset.sum_eq_zero (fun i hi => hzero i (hS'M hi))
    rw [h1, h2]

end EnergySynthesis

/-!
## 7. Interface Menu Reindexing: Preservation vs Reflection
-/

def EnergyInterfaceProblem.reindex {K : Type u} {E : Type v} {B : Type w}
    {ι : Type z} {ι' : Type c}
    (P : EnergyInterfaceProblem K E B ι) (φ : ι' → ι) : EnergyInterfaceProblem K E B ι' where
  base := P.base
  feat := fun i' => P.feat (φ i')
  rhs  := P.rhs

section Reindexing

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {E : Type v} [Fintype E] [DecidableEq E]
variable {B : Type w} [Fintype B] [DecidableEq B]
variable {ι : Type z} [DecidableEq ι]
variable {ι' : Type c} [DecidableEq ι']

theorem sum_image_le_of_nonneg {C : Type*} [AddCommMonoid C] [LinearOrder C] [IsOrderedAddMonoid C]
    {s : Finset ι'} {φ : ι' → ι} {f : ι → C} (hnn : ∀ b ∈ s.image φ, 0 ≤ f b) :
    ∑ b ∈ s.image φ, f b ≤ ∑ a ∈ s, f (φ a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.image_insert, Finset.sum_insert has]
    have hih : ∑ b ∈ s.image φ, f b ≤ ∑ x ∈ s, f (φ x) :=
      ih (fun b hb => hnn b (Finset.mem_image.mpr (by
        rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
        exact ⟨x, Finset.mem_insert_of_mem hx, rfl⟩)))
    by_cases hmem : φ a ∈ s.image φ
    · rw [Finset.insert_eq_of_mem hmem]
      have h0 : 0 ≤ f (φ a) :=
        hnn (φ a) (Finset.mem_image_of_mem φ (Finset.mem_insert_self a s))
      calc ∑ b ∈ s.image φ, f b
          ≤ ∑ x ∈ s, f (φ x) := hih
        _ = 0 + ∑ x ∈ s, f (φ x) := (zero_add _).symm
        _ ≤ f (φ a) + ∑ x ∈ s, f (φ x) := add_le_add h0 le_rfl
    · rw [Finset.sum_insert hmem]
      exact add_le_add le_rfl hih

-- Preservation (pushforward along arbitrary, possibly non-injective and non-surjective maps).
theorem affineSynthesizable_image_of_reindex (P : EnergyInterfaceProblem K E B ι)
    (φ : ι' → ι) {S' : Finset ι'} (h : AffineSynthesizable (P.reindex φ) S') :
    AffineSynthesizable P (S'.image φ) := by
  rcases h with ⟨u, w', _, heval⟩
  let w : ι → K := fun i => ∑ j ∈ S'.filter (fun j => φ j = i), w' j
  refine ⟨u, w, fun i hi => ?_, fun e => ?_⟩
  · refine Finset.sum_eq_zero (fun j hj => ?_)
    exfalso
    rcases Finset.mem_filter.mp hj with ⟨hjS', hφj⟩
    exact hi (Finset.mem_image.mpr ⟨j, hjS', hφj⟩)
  · have hsum : ∑ i ∈ S'.image φ, w i * P.feat i e =
        ∑ j ∈ S', w' j * (P.reindex φ).feat j e := by
      have h1 : ∑ i ∈ S'.image φ, w i * P.feat i e =
          ∑ i ∈ S'.image φ, ∑ j ∈ S'.filter (fun j => φ j = i), w' j * P.feat (φ j) e := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [w]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [(Finset.mem_filter.mp hj).2]
      rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem φ hj)
        (fun j => w' j * P.feat (φ j) e)
    simpa only [affineEval, EnergyInterfaceProblem.reindex, ← hsum] using heval e

theorem menuFeasible_image_of_reindex (P : EnergyInterfaceProblem K E B ι)
    (φ : ι' → ι) {M' : Finset ι'} (h : MenuFeasible (P.reindex φ) M') :
    MenuFeasible P (M'.image φ) := by
  rcases h with ⟨S', hS'M', hsyn⟩
  exact ⟨S'.image φ, Finset.image_subset_image hS'M', affineSynthesizable_image_of_reindex P φ hsyn⟩

-- Reflection (pullback when the target subset is covered by the image of `φ`).
theorem affineSynthesizable_reindex_of_subset_image (P : EnergyInterfaceProblem K E B ι)
    (φ : ι' → ι) {S : Finset ι} {S' : Finset ι'}
    (hcov : S ⊆ S'.image φ) (h : AffineSynthesizable P S) :
    AffineSynthesizable (P.reindex φ) S' := by
  rw [affineSynthesis_iff_no_obstructionCert] at h ⊢
  intro ⟨μ, hμ⟩
  apply h
  refine ⟨μ, hμ.1, fun i hi => ?_⟩
  rcases Finset.mem_image.mp (hcov hi) with ⟨j, hjS', rfl⟩
  exact hμ.2 j hjS'

theorem menuFeasible_reindex_of_subset_image (P : EnergyInterfaceProblem K E B ι)
    (φ : ι' → ι) {M : Finset ι} {M' : Finset ι'}
    (hcov : M ⊆ M'.image φ) (h : MenuFeasible P M) :
    MenuFeasible (P.reindex φ) M' := by
  rw [menuFeasible_iff_affineSynthesizable_menu] at h ⊢
  exact affineSynthesizable_reindex_of_subset_image P φ hcov h

-- Global minimum cost comparison under menu reindexing.
theorem optimalCost_image_le_reindex {C : Type*}
    [AddCommMonoid C] [LinearOrder C] [IsOrderedAddMonoid C]
    (P : EnergyInterfaceProblem K E B ι) (φ : ι' → ι) {M' : Finset ι'}
    {cost : ι → C} {cost' : ι' → C}
    (hnn : ∀ i ∈ M'.image φ, 0 ≤ cost i)
    (hle : ∀ j ∈ M', cost (φ j) ≤ cost' j)
    {S : Finset ι} {S' : Finset ι'}
    (hopt : IsOptimalInterface P (M'.image φ) (additiveCost cost) S)
    (hopt' : IsOptimalInterface (P.reindex φ) M' (additiveCost cost') S') :
    additiveCost cost S ≤ additiveCost cost' S' := by
  have himg_sub : S'.image φ ⊆ M'.image φ := Finset.image_subset_image hopt'.1
  have himg_syn : AffineSynthesizable P (S'.image φ) :=
    affineSynthesizable_image_of_reindex P φ hopt'.2.1
  calc additiveCost cost S
      ≤ additiveCost cost (S'.image φ) := hopt.2.2 (S'.image φ) himg_sub himg_syn
    _ ≤ ∑ j ∈ S', cost (φ j) :=
        sum_image_le_of_nonneg (fun b hb => hnn b (himg_sub hb))
    _ ≤ additiveCost cost' S' :=
        Finset.sum_le_sum (fun j hj => hle j (hopt'.1 hj))

theorem optimalCost_reindex_eq_of_injOn {C : Type*}
    [AddCommMonoid C] [LinearOrder C]
    (P : EnergyInterfaceProblem K E B ι) (φ : ι' → ι) {M' : Finset ι'}
    (hinj : Set.InjOn φ (M' : Set ι'))
    {cost : ι → C} {cost' : ι' → C}
    (heq : ∀ j ∈ M', cost' j = cost (φ j))
    {S : Finset ι} {S' : Finset ι'}
    (hopt : IsOptimalInterface P (M'.image φ) (additiveCost cost) S)
    (hopt' : IsOptimalInterface (P.reindex φ) M' (additiveCost cost') S') :
    additiveCost cost S = additiveCost cost' S' := by
  apply le_antisymm
  · have himg_sub : S'.image φ ⊆ M'.image φ := Finset.image_subset_image hopt'.1
    have himg_syn : AffineSynthesizable P (S'.image φ) :=
      affineSynthesizable_image_of_reindex P φ hopt'.2.1
    have hsum : additiveCost cost (S'.image φ) = additiveCost cost' S' := by
      unfold additiveCost
      rw [Finset.sum_image (fun x hx y hy hxy => hinj (hopt'.1 hx) (hopt'.1 hy) hxy)]
      exact Finset.sum_congr rfl (fun j hj => (heq j (hopt'.1 hj)).symm)
    rw [← hsum]
    exact hopt.2.2 (S'.image φ) himg_sub himg_syn
  · let T' : Finset ι' := M'.filter (fun j => φ j ∈ S)
    have hT'sub : T' ⊆ M' := Finset.filter_subset _ M'
    have hT'img : T'.image φ = S := by
      ext i
      simp only [T', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨j, ⟨_, hjS⟩, rfl⟩
        exact hjS
      · intro hiS
        rcases Finset.mem_image.mp (hopt.1 hiS) with ⟨j, hjM', rfl⟩
        exact ⟨j, ⟨hjM', hiS⟩, rfl⟩
    have hT'syn : AffineSynthesizable (P.reindex φ) T' :=
      affineSynthesizable_reindex_of_subset_image P φ (hT'img.symm ▸ Finset.Subset.refl S) hopt.2.1
    have hsum : additiveCost cost' T' = additiveCost cost S := by
      unfold additiveCost
      rw [← hT'img, Finset.sum_image (fun x hx y hy hxy => hinj (hT'sub hx) (hT'sub hy) hxy)]
      exact Finset.sum_congr rfl (fun j hj => heq j (hT'sub hj))
    rw [← hsum]
    exact hopt'.2.2 T' hT'sub hT'syn

end Reindexing

/-!
## 8. Explicit Countermodels
-/

-- Countermodel 1: Greedy certificate-space descent is suboptimal vs optimal CEGA,
-- and operational descent reachability strictly differs from equivalence closure.
def cm1Prob : EnergyInterfaceProblem ℚ (Fin 2) Empty (Fin 3) where
  base := Empty.elim
  feat := fun i e =>
    if i = 0 then (if e = 0 then 1 else 0)
    else if i = 1 then (if e = 0 then 0 else 1)
    else 1
  rhs := fun _ => 1

def cm1Cost : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

def cm1μ0 : Fin 2 → ℚ := fun e => if e = 0 then 1 else 0

def cm1μ1 : Fin 2 → ℚ := fun e => if e = 1 then 1 else 0

theorem cm1_greedy_suboptimal_and_reachability_neq_eqv :
    let M : Finset (Fin 3) := Finset.univ
    DescentStep cm1Prob M ∅ {0} ∧
    DescentStep cm1Prob M {0} {0, 1} ∧
    (∀ i : Fin 3, Breaks cm1Prob i cm1μ0 → cm1Cost 0 ≤ cm1Cost i) ∧
    (∀ i : Fin 3, Breaks cm1Prob i cm1μ1 → cm1Cost 1 ≤ cm1Cost i) ∧
    AffineSynthesizable cm1Prob {0, 1} ∧
    (∀ S' : Finset (Fin 3), S' ⊂ {0, 1} → ¬ AffineSynthesizable cm1Prob S') ∧
    IsOptimalInterface cm1Prob M (additiveCost cm1Cost) {2} ∧
    additiveCost cm1Cost {2} = 3 ∧
    additiveCost cm1Cost {0, 1} = 4 ∧
    Relation.EqvGen (DescentStep cm1Prob M) {0, 1} {2} ∧
    ¬ Relation.ReflTransGen (DescentStep cm1Prob M) {0, 1} {2} ∧
    ¬ Relation.ReflTransGen (DescentStep cm1Prob M) {2} {0, 1} ∧
    AffineSynthesizable cm1Prob M ∧
    ¬ Relation.ReflTransGen (DescentStep cm1Prob M) ∅ M := by
  dsimp only
  have hμ0_base : IsBaseCert cm1Prob cm1μ0 := by
    refine ⟨fun e => ?_, fun j => Empty.elim j, ?_⟩
    · fin_cases e <;> norm_num [cm1μ0]
    · rw [Fin.sum_univ_two]; norm_num [cm1μ0, cm1Prob]
  have hμ1_base : IsBaseCert cm1Prob cm1μ1 := by
    refine ⟨fun e => ?_, fun j => Empty.elim j, ?_⟩
    · fin_cases e <;> norm_num [cm1μ1]
    · rw [Fin.sum_univ_two]; norm_num [cm1μ1, cm1Prob]
  have hμ0_f0 : ∑ e : Fin 2, cm1μ0 e * cm1Prob.feat 0 e = 1 := by
    rw [Fin.sum_univ_two]; norm_num [cm1μ0, cm1Prob]
  have hμ0_f1 : ∑ e : Fin 2, cm1μ0 e * cm1Prob.feat 1 e = 0 := by
    rw [Fin.sum_univ_two]; norm_num [cm1μ0, cm1Prob]
  have hμ0_f2 : ∑ e : Fin 2, cm1μ0 e * cm1Prob.feat 2 e = 1 := by
    rw [Fin.sum_univ_two]; norm_num [cm1μ0, cm1Prob]
  have hμ1_f0 : ∑ e : Fin 2, cm1μ1 e * cm1Prob.feat 0 e = 0 := by
    rw [Fin.sum_univ_two]; norm_num [cm1μ1, cm1Prob]
  have hμ1_f1 : ∑ e : Fin 2, cm1μ1 e * cm1Prob.feat 1 e = 1 := by
    rw [Fin.sum_univ_two]; norm_num [cm1μ1, cm1Prob]
  have hμ1_f2 : ∑ e : Fin 2, cm1μ1 e * cm1Prob.feat 2 e = 1 := by
    rw [Fin.sum_univ_two]; norm_num [cm1μ1, cm1Prob]
  have hobs_empty : IsObstructionCert cm1Prob ∅ cm1μ0 :=
    ⟨hμ0_base, fun _ hi => by cases hi⟩
  have hobs_0 : IsObstructionCert cm1Prob {0} cm1μ1 :=
    ⟨hμ1_base, fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hμ1_f0⟩
  have hobs_1 : IsObstructionCert cm1Prob {1} cm1μ0 :=
    ⟨hμ0_base, fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hμ0_f1⟩
  have hstep1 : DescentStep cm1Prob Finset.univ ∅ {0} :=
    ⟨cm1μ0, 0, Finset.mem_univ 0, Finset.notMem_empty 0, hobs_empty,
      by simp [Breaks, hμ0_f0], by ext x; simp⟩
  have hstep2 : DescentStep cm1Prob Finset.univ {0} {0, 1} :=
    ⟨cm1μ1, 1, Finset.mem_univ 1, by simp, hobs_0,
      by simp [Breaks, hμ1_f1], by ext x; simp [or_comm]⟩
  have hstep2' : DescentStep cm1Prob Finset.univ ∅ {2} :=
    ⟨cm1μ0, 2, Finset.mem_univ 2, Finset.notMem_empty 2, hobs_empty,
      by simp [Breaks, hμ0_f2], by ext x; simp⟩
  have hcheap0 : ∀ i : Fin 3, Breaks cm1Prob i cm1μ0 → cm1Cost 0 ≤ cm1Cost i := by
    intro i hbr
    fin_cases i
    · exact le_rfl
    · exact absurd hμ0_f1 hbr
    · simp [cm1Cost]
  have hcheap1 : ∀ i : Fin 3, Breaks cm1Prob i cm1μ1 → cm1Cost 1 ≤ cm1Cost i := by
    intro i hbr
    fin_cases i
    · exact absurd hμ1_f0 hbr
    · exact le_rfl
    · simp [cm1Cost]
  have hsyn01 : AffineSynthesizable cm1Prob {0, 1} := by
    refine ⟨Empty.elim, fun i => if i = 0 ∨ i = 1 then 1 else 0, fun i hi => ?_, fun e => ?_⟩
    · have hnot : ¬ (i = 0 ∨ i = 1) := by simpa using hi
      rw [if_neg hnot]
    · dsimp only [affineEval]
      rw [Finset.sum_empty, zero_add, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      fin_cases e <;> norm_num [cm1Prob]
  have hmin01 : ∀ S' : Finset (Fin 3), S' ⊂ {0, 1} → ¬ AffineSynthesizable cm1Prob S' := by
    intro S' hssub hsyn'
    have hnotSub : ¬ ({0, 1} : Finset (Fin 3)) ⊆ S' := (lt_iff_le_not_le.mp hssub).2
    by_cases h0 : (0 : Fin 3) ∈ S'
    · have h1 : (1 : Fin 3) ∉ S' := fun h1 => hnotSub (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact h0
        · rw [Finset.mem_singleton.mp hx1]; exact h1)
      have hsub0 : S' ⊆ {0} := fun x hx => by
        have hx01 := hssub.1 hx
        rcases Finset.mem_insert.mp hx01 with rfl | hx1
        · exact Finset.mem_singleton_self 0
        · exact absurd (Finset.mem_singleton.mp hx1 ▸ hx) h1
      rcases hsyn' with ⟨u, w, hsyn'⟩
      exact affineSynthesizable_not_obstructionCert cm1Prob hsyn' (hobs_0.anti hsub0)
    · have hsub1 : S' ⊆ {1} := fun x hx => by
        have hx01 := hssub.1 hx
        rcases Finset.mem_insert.mp hx01 with rfl | hx1
        · exact absurd hx h0
        · exact hx1
      rcases hsyn' with ⟨u, w, hsyn'⟩
      exact affineSynthesizable_not_obstructionCert cm1Prob hsyn' (hobs_1.anti hsub1)
  have hsyn2 : AffineSynthesizable cm1Prob {2} := by
    refine ⟨Empty.elim, fun i => if i = 2 then 1 else 0, fun i hi => ?_, fun e => ?_⟩
    · rw [if_neg (by simpa using hi)]
    · dsimp only [affineEval]
      rw [Finset.sum_empty, zero_add, Finset.sum_singleton]
      fin_cases e <;> norm_num [cm1Prob]
  have hcost2 : additiveCost cm1Cost {2} = 3 := by
    simp [additiveCost, cm1Cost]
  have hcost01 : additiveCost cm1Cost {0, 1} = 4 := by
    unfold additiveCost
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    rfl
  have hopt2 : IsOptimalInterface cm1Prob Finset.univ (additiveCost cm1Cost) {2} := by
    refine isOptimalInterface_of_dual_cert cm1Prob Finset.univ (additiveCost cm1Cost) {2}
      [cm1μ0, cm1μ1] (Finset.subset_univ _) hsyn2 ?_ ?_
    · intro ν hν
      rcases List.mem_cons.mp hν with rfl | hrest
      · exact hμ0_base
      · rcases List.mem_singleton.mp hrest with rfl
        exact hμ1_base
    · intro S' _ hhit
      by_cases h2 : (2 : Fin 3) ∈ S'
      · rw [hcost2]
        exact Finset.single_le_sum (f := cm1Cost) (fun _ _ => Nat.zero_le _) h2
      · rcases hhit cm1μ0 (List.Mem.head _) with ⟨i₀, hi₀S', hi₀br⟩
        have h0S' : (0 : Fin 3) ∈ S' := by
          fin_cases i₀
          · exact hi₀S'
          · exact absurd hμ0_f1 hi₀br
          · exact absurd hi₀S' h2
        rcases hhit cm1μ1 (List.Mem.tail _ (List.Mem.head _)) with ⟨i₁, hi₁S', hi₁br⟩
        have h1S' : (1 : Fin 3) ∈ S' := by
          fin_cases i₁
          · exact absurd hμ1_f0 hi₁br
          · exact hi₁S'
          · exact absurd hi₁S' h2
        have hsub01 : ({0, 1} : Finset (Fin 3)) ⊆ S' := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact h0S'
          · rw [Finset.mem_singleton.mp hx1]; exact h1S'
        have hle4 : additiveCost cm1Cost {0, 1} ≤ additiveCost cm1Cost S' :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub01 (fun _ _ _ => Nat.zero_le _)
        omega
  have hreach01 : Relation.ReflTransGen (DescentStep cm1Prob Finset.univ) ∅ {0, 1} :=
    Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2)
  have hreach2 : Relation.ReflTransGen (DescentStep cm1Prob Finset.univ) ∅ {2} :=
    Relation.ReflTransGen.single hstep2'
  have heqv : Relation.EqvGen (DescentStep cm1Prob Finset.univ) {0, 1} {2} :=
    Relation.EqvGen.trans {0, 1} ∅ {2}
      (Relation.EqvGen.symm ∅ {0, 1} (Relation.ReflTransGen.to_eqvGen hreach01))
      (Relation.ReflTransGen.to_eqvGen hreach2)
  have hnot01_2 : ¬ Relation.ReflTransGen (DescentStep cm1Prob Finset.univ) {0, 1} {2} := by
    intro hr
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ {2} := (descentReachable_rank_drop hr).1
    have hmem : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := hsub (by simp)
    exact absurd (Finset.mem_singleton.mp hmem) (by decide)
  have hnot2_01 : ¬ Relation.ReflTransGen (DescentStep cm1Prob Finset.univ) {2} {0, 1} := by
    intro hr
    have hsub : ({2} : Finset (Fin 3)) ⊆ {0, 1} := (descentReachable_rank_drop hr).1
    have hmem : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hsub (by simp)
    simp at hmem
  have hsynM : AffineSynthesizable cm1Prob Finset.univ :=
    hsyn2.mono (Finset.subset_univ _)
  have hnotM : ¬ Relation.ReflTransGen (DescentStep cm1Prob Finset.univ) ∅ Finset.univ := by
    intro hr
    have hcard := (descentReachable_card_le_finrank hr).2
    simp at hcard
  exact ⟨hstep1, hstep2, hcheap0, hcheap1, hsyn01, hmin01, hopt2, hcost2, hcost01,
    heqv, hnot01_2, hnot2_01, hsynM, hnotM⟩

-- Countermodel 2: Zero costs break inclusion-minimality and uniqueness of global minimizers.
def cm2Prob : EnergyInterfaceProblem ℚ (Fin 1) Empty (Fin 2) where
  base := Empty.elim
  feat := fun i _ => if i = 0 then 1 else 0
  rhs := fun _ => 1

def cm2Cost : Fin 2 → ℕ := fun i => if i = 0 then 1 else 0

theorem cm2_zero_cost_nonunique_not_inclusionMinimal :
    IsOptimalInterface cm2Prob Finset.univ (additiveCost cm2Cost) {0} ∧
    IsOptimalInterface cm2Prob Finset.univ (additiveCost cm2Cost) {0, 1} ∧
    ({0} : Finset (Fin 2)) ⊂ {0, 1} ∧
    additiveCost cm2Cost {0} = 1 ∧
    additiveCost cm2Cost {0, 1} = 1 := by
  have hsyn0 : AffineSynthesizable cm2Prob {0} := by
    refine ⟨Empty.elim, fun i => if i = 0 then 1 else 0, fun i hi => ?_, fun e => ?_⟩
    · rw [if_neg (by simpa using hi)]
    · dsimp only [affineEval]
      rw [Finset.sum_empty, zero_add, Finset.sum_singleton]
      norm_num [cm2Prob]
  have hsyn01 : AffineSynthesizable cm2Prob {0, 1} :=
    hsyn0.mono (by intro x hx; simp [Finset.mem_singleton.mp hx])
  have hμ_base : IsBaseCert cm2Prob (fun _ => (1 : ℚ)) := by
    refine ⟨fun _ => zero_le_one, fun j => Empty.elim j, ?_⟩
    rw [Fin.sum_univ_one]; norm_num [cm2Prob]
  have hcost0 : additiveCost cm2Cost {0} = 1 := by simp [additiveCost, cm2Cost]
  have hcost01 : additiveCost cm2Cost {0, 1} = 1 := by
    unfold additiveCost
    rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    simp [cm2Cost]
  have hbound : ∀ S' : Finset (Fin 2), S' ⊆ Finset.univ →
      HittingSet cm2Prob [fun _ => (1 : ℚ)] S' → 1 ≤ additiveCost cm2Cost S' := by
    intro S' _ hhit
    rcases hhit (fun _ => (1 : ℚ)) (List.Mem.head _) with ⟨i, hiS', hibr⟩
    have h0S' : (0 : Fin 2) ∈ S' := by
      fin_cases i
      · exact hiS'
      · exfalso
        apply hibr
        rw [Fin.sum_univ_one]
        norm_num [cm2Prob]
    have hle := Finset.single_le_sum (f := cm2Cost) (fun _ _ => Nat.zero_le _) h0S'
    simpa [cm2Cost] using hle
  have hopt0 : IsOptimalInterface cm2Prob Finset.univ (additiveCost cm2Cost) {0} :=
    isOptimalInterface_of_dual_cert cm2Prob Finset.univ (additiveCost cm2Cost) {0}
      [fun _ => (1 : ℚ)] (Finset.subset_univ _) hsyn0
      (fun _ hν => by rcases List.mem_singleton.mp hν with rfl; exact hμ_base)
      (fun S' hS'M hhit => by rw [hcost0]; exact hbound S' hS'M hhit)
  have hopt01 : IsOptimalInterface cm2Prob Finset.univ (additiveCost cm2Cost) {0, 1} :=
    isOptimalInterface_of_dual_cert cm2Prob Finset.univ (additiveCost cm2Cost) {0, 1}
      [fun _ => (1 : ℚ)] (Finset.subset_univ _) hsyn01
      (fun _ hν => by rcases List.mem_singleton.mp hν with rfl; exact hμ_base)
      (fun S' hS'M hhit => by rw [hcost01]; exact hbound S' hS'M hhit)
  have hssub : ({0} : Finset (Fin 2)) ⊂ {0, 1} := by
    rw [lt_iff_le_not_le]
    refine ⟨by intro x hx; simp [Finset.mem_singleton.mp hx], fun h => ?_⟩
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h (by simp)
    exact absurd (Finset.mem_singleton.mp h1) (by decide)
  exact ⟨hopt0, hopt01, hssub, hcost0, hcost01⟩

-- Countermodel 3: Negative costs break the primal sparsity bound `|S*| ≤ |E|` for cost-minimizers.
def cm3Prob : EnergyInterfaceProblem ℚ (Fin 1) Empty (Fin 2) where
  base := Empty.elim
  feat := fun _ _ => 1
  rhs := fun _ => 0

def cm3Cost : Fin 2 → ℤ := fun _ => -1

theorem cm3_negative_cost_exceeds_constraint_card :
    IsOptimalInterface cm3Prob Finset.univ (additiveCost cm3Cost) Finset.univ ∧
    (∀ S : Finset (Fin 2),
      IsOptimalInterface cm3Prob Finset.univ (additiveCost cm3Cost) S → S = Finset.univ) ∧
    Fintype.card (Fin 1) < (Finset.univ : Finset (Fin 2)).card := by
  have hsyn_all : ∀ S : Finset (Fin 2), AffineSynthesizable cm3Prob S := fun S =>
    ⟨Empty.elim, fun _ => 0, fun _ _ => rfl, fun e => by simp [affineEval, cm3Prob]⟩
  have hcost_formula : ∀ S : Finset (Fin 2), additiveCost cm3Cost S = -(S.card : ℤ) := by
    intro S
    simp [additiveCost, cm3Cost]
  have hopt : IsOptimalInterface cm3Prob Finset.univ (additiveCost cm3Cost) Finset.univ := by
    refine ⟨Finset.Subset.refl _, hsyn_all Finset.univ, fun S' _ _ => ?_⟩
    rw [hcost_formula, hcost_formula]
    have hle : S'.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ S'
    omega
  have huniq : ∀ S : Finset (Fin 2),
      IsOptimalInterface cm3Prob Finset.univ (additiveCost cm3Cost) S → S = Finset.univ := by
    intro S hS
    have hle := hS.2.2 Finset.univ (Finset.Subset.refl _) (hsyn_all Finset.univ)
    rw [hcost_formula, hcost_formula] at hle
    have hcard : S.card = Fintype.card (Fin 2) := by
      have h1 : S.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ S
      have h2 : (Finset.univ : Finset (Fin 2)).card = Fintype.card (Fin 2) := Finset.card_univ
      omega
    exact Finset.eq_univ_of_card S hcard
  exact ⟨hopt, huniq, by simp⟩

-- Countermodel 4: Non-surjective interface reindexing fails reflection of feasibility.
def cm4Prob : EnergyInterfaceProblem ℚ (Fin 1) Empty (Fin 2) where
  base := Empty.elim
  feat := fun i _ => if i = 0 then 0 else 1
  rhs := fun _ => 1

def cm4Phi : Fin 1 → Fin 2 := fun _ => 0

theorem cm4_nonsurjective_reindex_not_reflected :
    ¬ Function.Surjective cm4Phi ∧
    MenuFeasible cm4Prob Finset.univ ∧
    ¬ MenuFeasible (cm4Prob.reindex cm4Phi) Finset.univ := by
  refine ⟨?_, ?_, ?_⟩
  · intro hsurj
    rcases hsurj 1 with ⟨i, hi⟩
    exact absurd hi (by decide)
  · refine ⟨{1}, Finset.subset_univ _, Empty.elim, fun i => if i = 1 then 1 else 0,
      fun i hi => by rw [if_neg (by simpa using hi)], fun e => ?_⟩
    dsimp only [affineEval]
    rw [Finset.sum_empty, zero_add, Finset.sum_singleton]
    norm_num [cm4Prob]
  · rw [menuFeasible_iff_no_obstructionCert]
    refine not_not.mpr ⟨fun _ => (1 : ℚ), ⟨fun _ => zero_le_one, fun j => Empty.elim j, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_one]; norm_num [EnergyInterfaceProblem.reindex, cm4Prob]
    · intro i _
      rw [Fin.sum_univ_one]
      norm_num [EnergyInterfaceProblem.reindex, cm4Prob, cm4Phi]

-- Countermodel 5: Non-strict affine synthesizability does not imply strict synthesizability.
def cm5Prob : EnergyInterfaceProblem ℚ (Fin 1) Empty Empty where
  base := Empty.elim
  feat := Empty.elim
  rhs := fun _ => 0

theorem cm5_nonstrict_not_strict :
    AffineSynthesizable cm5Prob ∅ ∧ ¬ StrictAffineSynthesizable cm5Prob ∅ := by
  refine ⟨⟨Empty.elim, Empty.elim, fun i => Empty.elim i, fun e => ?_⟩, ?_⟩
  · simp [affineEval, cm5Prob]
  · rw [strictAffineSynthesis_iff_no_strictObstructionCert]
    refine not_not.mpr ⟨fun _ => (1 : ℚ),
      ⟨fun _ => zero_le_one, ?_, fun j => Empty.elim j, ?_⟩, fun i => Empty.elim i⟩
    · rw [Fin.sum_univ_one]; norm_num
    · rw [Fin.sum_univ_one]; norm_num [cm5Prob]

-- Countermodel 6: Sharpness of the Carathéodory sparse certificate support bound `|B| + |S| + 1`.
def cm6Prob : EnergyInterfaceProblem ℚ (Fin 2) (Fin 1) Empty where
  base := fun _ e => if e = 0 then 1 else -1
  feat := Empty.elim
  rhs := fun _ => 1

theorem cm6_caratheodory_bound_sharp :
    ¬ AffineSynthesizable cm6Prob ∅ ∧
    ∀ μ : Fin 2 → ℚ, IsObstructionCert cm6Prob ∅ μ →
      (certSupport μ).card = Fintype.card (Fin 1) + (∅ : Finset Empty).card + 1 := by
  refine ⟨?_, ?_⟩
  · rw [affineSynthesis_iff_no_obstructionCert]
    refine not_not.mpr ⟨fun _ => (1 : ℚ), ⟨fun _ => zero_le_one, fun j => ?_, ?_⟩,
      fun i => Empty.elim i⟩
    · rw [Fin.sum_univ_two]; norm_num [cm6Prob]
    · rw [Fin.sum_univ_two]; norm_num [cm6Prob]
  · intro μ hμ
    have hbal := hμ.1.2.1 0
    rw [Fin.sum_univ_two] at hbal
    simp only [cm6Prob, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat, mul_one,
      mul_neg] at hbal
    have heq : μ 0 = μ 1 := by linarith
    have hpos := hμ.1.2.2
    rw [Fin.sum_univ_two] at hpos
    simp only [cm6Prob, mul_one] at hpos
    have h0pos : 0 < μ 0 := by linarith
    have h1pos : 0 < μ 1 := by linarith
    have hsupp : certSupport μ = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro e
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
      fin_cases e
      · exact ne_of_gt h0pos
      · exact ne_of_gt h1pos
    rw [hsupp]
    simp

end OptimalEnergyInterfaceAcquisition

#print axioms OptimalEnergyInterfaceAcquisition.affineSynthesizable_not_obstructionCert
#print axioms OptimalEnergyInterfaceAcquisition.affineSynthesis_alternative
#print axioms OptimalEnergyInterfaceAcquisition.strictAffineSynthesis_alternative
#print axioms OptimalEnergyInterfaceAcquisition.exists_sparse_obstructionCert
#print axioms OptimalEnergyInterfaceAcquisition.exists_sparse_strictObstructionCert
#print axioms OptimalEnergyInterfaceAcquisition.primal_sparse_synthesizer
#print axioms OptimalEnergyInterfaceAcquisition.certAnn_finrank_insert_of_breaks
#print axioms OptimalEnergyInterfaceAcquisition.descentReachable_rank_drop
#print axioms OptimalEnergyInterfaceAcquisition.certSpaceDescent_spec
#print axioms OptimalEnergyInterfaceAcquisition.cegaAcquire_spec
#print axioms OptimalEnergyInterfaceAcquisition.combinedOptimalAcquire_spec
#print axioms OptimalEnergyInterfaceAcquisition.cegaAcquireStrict_spec
#print axioms OptimalEnergyInterfaceAcquisition.exists_optimalInterface_iff_menuFeasible
#print axioms OptimalEnergyInterfaceAcquisition.exists_sparse_optimal_of_nonneg_additiveCost
#print axioms OptimalEnergyInterfaceAcquisition.optimalInterface_inclusionMinimal_of_pos_additiveCost
#print axioms OptimalEnergyInterfaceAcquisition.exists_exact_sparse_certBasis
#print axioms OptimalEnergyInterfaceAcquisition.isOptimalInterface_iff_exists_sparse_dual_cert
#print axioms OptimalEnergyInterfaceAcquisition.affineSynthesizable_image_of_reindex
#print axioms OptimalEnergyInterfaceAcquisition.affineSynthesizable_reindex_of_subset_image
#print axioms OptimalEnergyInterfaceAcquisition.optimalCost_image_le_reindex
#print axioms OptimalEnergyInterfaceAcquisition.optimalCost_reindex_eq_of_injOn
#print axioms OptimalEnergyInterfaceAcquisition.cm1_greedy_suboptimal_and_reachability_neq_eqv
#print axioms OptimalEnergyInterfaceAcquisition.cm2_zero_cost_nonunique_not_inclusionMinimal
#print axioms OptimalEnergyInterfaceAcquisition.cm3_negative_cost_exceeds_constraint_card
#print axioms OptimalEnergyInterfaceAcquisition.cm4_nonsurjective_reindex_not_reflected
#print axioms OptimalEnergyInterfaceAcquisition.cm5_nonstrict_not_strict
#print axioms OptimalEnergyInterfaceAcquisition.cm6_caratheodory_bound_sharp