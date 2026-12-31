/-
FRAGMENT. This file does not compile: the definitions it depends on are lost.
Nothing cites it, and no statement in it counts as proved.
-/
fl, hp⟩
          · rfl
          · rw [proj_mkRow2] at hp; exact False.elim (hsep_ne hp.symm)
        · rintro rfl; simp [proj_mkRow2]
      rw [h, Finset.card_singleton]
    have hf2t : (L₂'.filter (fun r => proj Finset.inter_subset_right r = mkSep true)).card = 1 := by
      have h : L₂'.filter (fun r => proj Finset.inter_subset_right r = mkSep true) = {mkRow2 true 0} := by
        ext r; simp only [L₂', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hp⟩
          · rw [proj_mkRow2] at hp; exact False.elim (hsep_ne hp)
          · rfl
        · rintro rfl; simp [proj_mkRow2]
      rw [h, Finset.card_singleton]
    rw [hf1f, hf1t, hf2f, hf2t]
    norm_num

-- Countermodel 3: 3-child star with strict integrality gap and strict failure of edgewise bounds.
-- Every node has ≤ 4 rows, every pairwise edge bound is 4, fractional LP optimum is 9/2,
-- yet the exact minimum number of global phantom-free rows is 5!
abbrev cm3Dom : Fin 6 → Type := fun _ => Fin 3
abbrev cm3B0 : Finset (Fin 6) := {0, 1, 2}
abbrev cm3C0 : Finset (Fin 6) := {0, 3}
abbrev cm3C1 : Finset (Fin 6) := {1, 4}
abbrev cm3C2 : Finset (Fin 6) := {2, 5}

def cm3RootRow (a b c : Fin 3) : Tuple cm3Dom cm3B0 :=
  fun x => if x.1 = 0 then a else if x.1 = 1 then b else c

def cm3ChildRow (k p : Fin 6) (a b : Fin 3) : Tuple cm3Dom {k, p} :=
  fun x => if x.1 = k then a else b

def cm3R1 : Tuple cm3Dom cm3B0 := cm3RootRow 1 1 0
def cm3R2 : Tuple cm3Dom cm3B0 := cm3RootRow 1 0 1
def cm3R3 : Tuple cm3Dom cm3B0 := cm3RootRow 0 1 1

def cm3L0 : Finset (Tuple cm3Dom cm3B0) := {cm3R1, cm3R2, cm3R3}

def cm3ChildLib (k p : Fin 6) : Finset (Tuple cm3Dom {k, p}) :=
  {cm3ChildRow k p 1 0, cm3ChildRow k p 1 1, cm3ChildRow k p 1 2, cm3ChildRow k p 0 0}

def cm3Tree : LibTree (Fin 6) cm3Dom :=
  .node cm3B0 cm3L0
    [.node cm3C0 (cm3ChildLib 0 3) [],
     .node cm3C1 (cm3ChildLib 1 4) [],
     .node cm3C2 (cm3ChildLib 2 5) []]

private lemma cm3RootRow_inj {a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3}
    (h : cm3RootRow a₁ b₁ c₁ = cm3RootRow a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨by simpa [cm3RootRow] using congrFun h ⟨0, by simp [cm3B0]⟩,
   by simpa [cm3RootRow] using congrFun h ⟨1, by simp [cm3B0]⟩,
   by simpa [cm3RootRow] using congrFun h ⟨2, by simp [cm3B0]⟩⟩

private lemma cm3ChildRow_inj {k p : Fin 6} (hkp : k ≠ p) {a₁ b₁ a₂ b₂ : Fin 3}
    (h : cm3ChildRow k p a₁ b₁ = cm3ChildRow k p a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨by simpa [cm3ChildRow] using congrFun h ⟨k, by simp⟩,
   by simpa [cm3ChildRow, hkp.symm] using congrFun h ⟨p, by simp⟩⟩

theorem cm3_three_child_star_integrality_gap :
    ValidJoinTree cm3Tree ∧
    twoBagFormula cm3B0 cm3C0 cm3L0 (cm3ChildLib 0 3) = 4 ∧
    twoBagFormula cm3B0 cm3C1 cm3L0 (cm3ChildLib 1 4) = 4 ∧
    twoBagFormula cm3B0 cm3C2 cm3L0 (cm3ChildLib 2 5) = 4 ∧
    (∃ (q₁ q₂ q₃ : ℚ), 1 ≤ q₁ ∧ 1 ≤ q₂ ∧ 1 ≤ q₃ ∧
      3 ≤ q₁ + q₂ ∧ 3 ≤ q₁ + q₃ ∧ 3 ≤ q₂ + q₃ ∧ q₁ + q₂ + q₃ = 9 / 2) ∧
    minGlobalRows cm3Tree = (5 : ENat) := by
  have hR12 : cm3R1 ≠ cm3R2 := fun h => absurd (cm3RootRow_inj h).2.1 (by decide)
  have hR13 : cm3R1 ≠ cm3R3 := fun h => absurd (cm3RootRow_inj h).1 (by decide)
  have hR23 : cm3R2 ≠ cm3R3 := fun h => absurd (cm3RootRow_inj h).1 (by decide)
  have hrip : ValidJoinTree cm3Tree := by
    refine ⟨fun c hc => ?_, ?_,
      ⟨fun _ h => by cases h, List.Pairwise.nil, trivial⟩,
      ⟨fun _ h => by cases h, List.Pairwise.nil, trivial⟩,
      ⟨fun _ h => by cases h, List.Pairwise.nil, trivial⟩, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        (intro v hv; fin_cases v <;> simp [LibTree.vars, LibTree.varsList, LibTree.bag,
          cm3B0, cm3C0, cm3C1, cm3C2] at hv ⊢)
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
        (intro v hv; fin_cases v <;> simp [LibTree.vars, LibTree.varsList,
          cm3B0, cm3C0, cm3C1, cm3C2] at hv)
  -- Helper projection lemmas for the three singleton separators `{0}`, `{1}`, `{2}`.
  have hprojR0 : ∀ a b c : Fin 3,
      proj (Finset.inter_subset_left : cm3B0 ∩ cm3C0 ⊆ cm3B0) (cm3RootRow a b c) = fun _ => a := by
    intro a b c; funext ⟨v, hv⟩
    have hv0 : v = 0 := by fin_cases v <;> simp [cm3B0, cm3C0] at hv ⊢
    subst hv0; simp [proj, cm3RootRow]
  have hprojR1 : ∀ a b c : Fin 3,
      proj (Finset.inter_subset_left : cm3B0 ∩ cm3C1 ⊆ cm3B0) (cm3RootRow a b c) = fun _ => b := by
    intro a b c; funext ⟨v, hv⟩
    have hv1 : v = 1 := by fin_cases v <;> simp [cm3B0, cm3C1] at hv ⊢
    subst hv1; simp [proj, cm3RootRow]
  have hprojR2 : ∀ a b c : Fin 3,
      proj (Finset.inter_subset_left : cm3B0 ∩ cm3C2 ⊆ cm3B0) (cm3RootRow a b c) = fun _ => c := by
    intro a b c; funext ⟨v, hv⟩
    have hv2 : v = 2 := by fin_cases v <;> simp [cm3B0, cm3C2] at hv ⊢
    subst hv2; simp [proj, cm3RootRow]
  have hprojC0 : ∀ a b : Fin 3,
      proj (Finset.inter_subset_right : cm3B0 ∩ cm3C0 ⊆ cm3C0) (cm3ChildRow 0 3 a b) = fun _ => a := by
    intro a b; funext ⟨v, hv⟩
    have hv0 : v = 0 := by fin_cases v <;> simp [cm3B0, cm3C0] at hv ⊢
    subst hv0; simp [proj, cm3ChildRow]
  have hprojC1 : ∀ a b : Fin 3,
      proj (Finset.inter_subset_right : cm3B0 ∩ cm3C1 ⊆ cm3C1) (cm3ChildRow 1 4 a b) = fun _ => a := by
    intro a b; funext ⟨v, hv⟩
    have hv1 : v = 1 := by fin_cases v <;> simp [cm3B0, cm3C1] at hv ⊢
    subst hv1; simp [proj, cm3ChildRow]
  have hprojC2 : ∀ a b : Fin 3,
      proj (Finset.inter_subset_right : cm3B0 ∩ cm3C2 ⊆ cm3C2) (cm3ChildRow 2 5 a b) = fun _ => a := by
    intro a b; funext ⟨v, hv⟩
    have hv2 : v = 2 := by fin_cases v <;> simp [cm3B0, cm3C2] at hv ⊢
    subst hv2; simp [proj, cm3ChildRow]
  have hsepEq0 : ∀ σ : Tuple cm3Dom (cm3B0 ∩ cm3C0), σ = fun _ => σ ⟨0, by simp [cm3B0, cm3C0]⟩ := by
    intro σ; funext ⟨v, hv⟩
    have hv0 : v = 0 := by fin_cases v <;> simp [cm3B0, cm3C0] at hv ⊢
    subst hv0; rfl
  have hsepEq1 : ∀ σ : Tuple cm3Dom (cm3B0 ∩ cm3C1), σ = fun _ => σ ⟨1, by simp [cm3B0, cm3C1]⟩ := by
    intro σ; funext ⟨v, hv⟩
    have hv1 : v = 1 := by fin_cases v <;> simp [cm3B0, cm3C1] at hv ⊢
    subst hv1; rfl
  have hsepEq2 : ∀ σ : Tuple cm3Dom (cm3B0 ∩ cm3C2), σ = fun _ => σ ⟨2, by simp [cm3B0, cm3C2]⟩ := by
    intro σ; funext ⟨v, hv⟩
    have hv2 : v = 2 := by fin_cases v <;> simp [cm3B0, cm3C2] at hv ⊢
    subst hv2; rfl
  have hconst_inj : ∀ {S : Finset (Fin 6)} (v : Fin 6) (hv : v ∈ S) {a b : Fin 3},
      (fun _ : { x : Fin 6 // x ∈ S } => a) = (fun _ => b) → a = b :=
    fun v hv h => congrFun h ⟨v, hv⟩
  -- Exact filter characterizations on root and children.
  have hfiltR0_1 : cm3L0.filter (fun r => proj Finset.inter_subset_left r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C0 } => (1 : Fin 3))) = {cm3R1, cm3R2} := by
    ext r; simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hp⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [hprojR0] at hp; exact False.elim (by exact absurd (hconst_inj 0 (by simp [cm3B0, cm3C0]) hp) (by decide))
    · rintro (rfl | rfl) <;> simp [hprojR0]
  have hfiltR0_0 : cm3L0.filter (fun r => proj Finset.inter_subset_left r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C0 } => (0 : Fin 3))) = {cm3R3} := by
    ext r; simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hp⟩
      · rw [hprojR0] at hp; exact False.elim (absurd (hconst_inj 0 (by simp [cm3B0, cm3C0]) hp) (by decide))
      · rw [hprojR0] at hp; exact False.elim (absurd (hconst_inj 0 (by simp [cm3B0, cm3C0]) hp) (by decide))
      · rfl
    · rintro rfl; simp [hprojR0]
  have hfiltR1_1 : cm3L0.filter (fun r => proj Finset.inter_subset_left r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C1 } => (1 : Fin 3))) = {cm3R1, cm3R3} := by
    ext r; simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hp⟩
      · exact Or.inl rfl
      · rw [hprojR1] at hp; exact False.elim (absurd (hconst_inj 1 (by simp [cm3B0, cm3C1]) hp) (by decide))
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> simp [hprojR1]
  have hfiltR1_0 : cm3L0.filter (fun r => proj Finset.inter_subset_left r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C1 } => (0 : Fin 3))) = {cm3R2} := by
    ext r; simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hp⟩
      · rw [hprojR1] at hp; exact False.elim (absurd (hconst_inj 1 (by simp [cm3B0, cm3C1]) hp) (by decide))
      · rfl
      · rw [hprojR1] at hp; exact False.elim (absurd (hconst_inj 1 (by simp [cm3B0, cm3C1]) hp) (by decide))
    · rintro rfl; simp [hprojR1]
  have hfiltR2_1 : cm3L0.filter (fun r => proj Finset.inter_subset_left r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C2 } => (1 : Fin 3))) = {cm3R2, cm3R3} := by
    ext r; simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hp⟩
      · rw [hprojR2] at hp; exact False.elim (absurd (hconst_inj 2 (by simp [cm3B0, cm3C2]) hp) (by decide))
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> simp [hprojR2]
  have hfiltR2_0 : cm3L0.filter (fun r => proj Finset.inter_subset_left r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C2 } => (0 : Fin 3))) = {cm3R1} := by
    ext r; simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hp⟩
      · rfl
      · rw [hprojR2] at hp; exact False.elim (absurd (hconst_inj 2 (by simp [cm3B0, cm3C2]) hp) (by decide))
      · rw [hprojR2] at hp; exact False.elim (absurd (hconst_inj 2 (by simp [cm3B0, cm3C2]) hp) (by decide))
    · rintro rfl; simp [hprojR2]
  have hchild_card1 : ∀ (k p : Fin 6) (hkp : k ≠ p),
      ({cm3ChildRow k p 1 0, cm3ChildRow k p 1 1, cm3ChildRow k p 1 2} : Finset (Tuple cm3Dom {k, p})).card = 3 := by
    intro k p hkp
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [fun h => absurd (cm3ChildRow_inj hkp h).2 (by decide)]
    · simp [fun h => absurd (cm3ChildRow_inj hkp h).2 (by decide)]
  have hfiltC0_1 : (cm3ChildLib 0 3).filter (fun r => proj Finset.inter_subset_right r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C0 } => (1 : Fin 3))) =
      {cm3ChildRow 0 3 1 0, cm3ChildRow 0 3 1 1, cm3ChildRow 0 3 1 2} := by
    ext r; simp only [cm3ChildLib, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hp⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rw [hprojC0] at hp; exact False.elim (absurd (hconst_inj 0 (by simp [cm3B0, cm3C0]) hp) (by decide))
    · rintro (rfl | rfl | rfl) <;> simp [hprojC0]
  have hfiltC0_0 : (cm3ChildLib 0 3).filter (fun r => proj Finset.inter_subset_right r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C0 } => (0 : Fin 3))) = {cm3ChildRow 0 3 0 0} := by
    ext r; simp only [cm3ChildLib, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hp⟩ <;>
        try (rw [hprojC0] at hp; exact False.elim (absurd (hconst_inj 0 (by simp [cm3B0, cm3C0]) hp) (by decide)))
      rfl
    · rintro rfl; simp [hprojC0]
  have hfiltC1_1 : (cm3ChildLib 1 4).filter (fun r => proj Finset.inter_subset_right r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C1 } => (1 : Fin 3))) =
      {cm3ChildRow 1 4 1 0, cm3ChildRow 1 4 1 1, cm3ChildRow 1 4 1 2} := by
    ext r; simp only [cm3ChildLib, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hp⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rw [hprojC1] at hp; exact False.elim (absurd (hconst_inj 1 (by simp [cm3B0, cm3C1]) hp) (by decide))
    · rintro (rfl | rfl | rfl) <;> simp [hprojC1]
  have hfiltC1_0 : (cm3ChildLib 1 4).filter (fun r => proj Finset.inter_subset_right r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C1 } => (0 : Fin 3))) = {cm3ChildRow 1 4 0 0} := by
    ext r; simp only [cm3ChildLib, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hp⟩ <;>
        try (rw [hprojC1] at hp; exact False.elim (absurd (hconst_inj 1 (by simp [cm3B0, cm3C1]) hp) (by decide)))
      rfl
    · rintro rfl; simp [hprojC1]
  have hfiltC2_1 : (cm3ChildLib 2 5).filter (fun r => proj Finset.inter_subset_right r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C2 } => (1 : Fin 3))) =
      {cm3ChildRow 2 5 1 0, cm3ChildRow 2 5 1 1, cm3ChildRow 2 5 1 2} := by
    ext r; simp only [cm3ChildLib, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hp⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rw [hprojC2] at hp; exact False.elim (absurd (hconst_inj 2 (by simp [cm3B0, cm3C2]) hp) (by decide))
    · rintro (rfl | rfl | rfl) <;> simp [hprojC2]
  have hfiltC2_0 : (cm3ChildLib 2 5).filter (fun r => proj Finset.inter_subset_right r =
      (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C2 } => (0 : Fin 3))) = {cm3ChildRow 2 5 0 0} := by
    ext r; simp only [cm3ChildLib, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hp⟩ <;>
        try (rw [hprojC2] at hp; exact False.elim (absurd (hconst_inj 2 (by simp [cm3B0, cm3C2]) hp) (by decide)))
      rfl
    · rintro rfl; simp [hprojC2]
  -- Pairwise edgewise bounds all equal 4.
  have htb0 : twoBagFormula cm3B0 cm3C0 cm3L0 (cm3ChildLib 0 3) = 4 := by
    unfold twoBagFormula
    have himg : cm3L0.image (proj (Finset.inter_subset_left : cm3B0 ∩ cm3C0 ⊆ cm3B0)) =
        {fun _ => (1 : Fin 3), fun _ => 0} := by
      simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.image_insert, Finset.image_singleton, hprojR0]
      ext x; simp
    rw [himg, Finset.sum_pair (fun h => absurd (hconst_inj 0 (by simp [cm3B0, cm3C0]) h) (by decide)),
      hfiltR0_1, hfiltC0_1, hfiltR0_0, hfiltC0_0, Finset.card_pair hR12, hchild_card1 0 3 (by decide),
      Finset.card_singleton, Finset.card_singleton]
  have htb1 : twoBagFormula cm3B0 cm3C1 cm3L0 (cm3ChildLib 1 4) = 4 := by
    unfold twoBagFormula
    have himg : cm3L0.image (proj (Finset.inter_subset_left : cm3B0 ∩ cm3C1 ⊆ cm3B0)) =
        {fun _ => (1 : Fin 3), fun _ => 0} := by
      simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.image_insert, Finset.image_singleton, hprojR1]
      ext x; simp [or_comm, or_left_comm]
    rw [himg, Finset.sum_pair (fun h => absurd (hconst_inj 1 (by simp [cm3B0, cm3C1]) h) (by decide)),
      hfiltR1_1, hfiltC1_1, hfiltR1_0, hfiltC1_0, Finset.card_pair hR13, hchild_card1 1 4 (by decide),
      Finset.card_singleton, Finset.card_singleton]
  have htb2 : twoBagFormula cm3B0 cm3C2 cm3L0 (cm3ChildLib 2 5) = 4 := by
    unfold twoBagFormula
    have himg : cm3L0.image (proj (Finset.inter_subset_left : cm3B0 ∩ cm3C2 ⊆ cm3B0)) =
        {fun _ => (1 : Fin 3), fun _ => 0} := by
      simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.image_insert, Finset.image_singleton, hprojR2]
      ext x; simp [or_comm]
    rw [himg, Finset.sum_pair (fun h => absurd (hconst_inj 2 (by simp [cm3B0, cm3C2]) h) (by decide)),
      hfiltR2_1, hfiltC2_1, hfiltR2_0, hfiltC2_0, Finset.card_pair hR23, hchild_card1 2 5 (by decide),
      Finset.card_singleton, Finset.card_singleton]
  -- Exact minimum global row count = 5 (via `minGlobalRows_eq_minCompatMass`).
  have hmin5 : minGlobalRows cm3Tree = (5 : ENat) := by
    rw [minGlobalRows_eq_minCompatMass hrip]
    apply le_antisymm
    · -- Construct compatible multiplicity tree of total mass 5.
      let μ0 : Tuple cm3Dom cm3B0 → ℕ := fun r =>
        if r = cm3R1 ∨ r = cm3R2 then 2 else if r = cm3R3 then 1 else 0
      let μc0 : Tuple cm3Dom cm3C0 → ℕ := fun r =>
        if r = cm3ChildRow 0 3 1 0 then 2 else if r ∈ cm3ChildLib 0 3 then 1 else 0
      let μc1 : Tuple cm3Dom cm3C1 → ℕ := fun r =>
        if r = cm3ChildRow 1 4 0 0 then 2 else if r ∈ cm3ChildLib 1 4 then 1 else 0
      let μc2 : Tuple cm3Dom cm3C2 → ℕ := fun r =>
        if r = cm3ChildRow 2 5 0 0 then 2 else if r ∈ cm3ChildLib 2 5 then 1 else 0
      let mt : MultTree (Fin 6) cm3Dom :=
        .node cm3B0 cm3L0 μ0
          [.node cm3C0 (cm3ChildLib 0 3) μc0 [],
           .node cm3C1 (cm3ChildLib 1 4) μc1 [],
           .node cm3C2 (cm3ChildLib 2 5) μc2 []]
      have hmass : mt.rootMass = 5 := by
        dsimp only [mt, MultTree.rootMass, MultTree.rows, MultTree.mult, cm3L0]
        rw [Finset.sum_insert (by simp [hR12, hR13]), Finset.sum_insert (by simp [hR23]),
          Finset.sum_singleton]
        simp [μ0, hR13.symm, hR23.symm]
      have hcm : IsCompatMult mt := by
        refine ⟨fun r => ?_, fun c hc σ => ?_,
          ⟨fun r => ?_, fun _ h => by cases h, trivial⟩,
          ⟨fun r => ?_, fun _ h => by cases h, trivial⟩,
          ⟨fun r => ?_, fun _ h => by cases h, trivial⟩, trivial⟩
        · simp only [μ0, cm3L0, Finset.mem_insert, Finset.mem_singleton]
          split_ifs with h1 h2
          · exact ⟨fun _ => h1.elim Or.inl (fun h => Or.inr (Or.inl h)), fun _ => by decide⟩
          · exact ⟨fun _ => Or.inr (Or.inr h2), fun _ => by decide⟩
          · exact ⟨fun h => absurd h (by decide), fun h => by tauto⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · rw [hsepEq0 σ]
            fin_cases (σ ⟨0, by simp [cm3B0, cm3C0]⟩)
            · rw [hfiltR0_0, hfiltC0_0, Finset.sum_singleton, Finset.sum_singleton]
              simp [μ0, μc0, hR13.symm, hR23.symm, cm3ChildLib,
                fun h => absurd (cm3ChildRow_inj (by decide) h).1 (by decide)]
            · rw [hfiltR0_1, hfiltC0_1, Finset.sum_pair hR12,
                Finset.sum_insert (by simp [fun h => absurd (cm3ChildRow_inj (by decide) h).2 (by decide)]),
                Finset.sum_insert (by simp [fun h => absurd (cm3ChildRow_inj (by decide) h).2 (by decide)]),
                Finset.sum_singleton]
              simp [μ0, μc0, cm3ChildLib,
                fun h => absurd (cm3ChildRow_inj (by decide) h).2 (by decide)]
            · have hL : cm3L0.filter (fun r => proj Finset.inter_subset_left r =
                  (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C0 } => (2 : Fin 3))) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro r hr hp
                simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl <;>
                  (rw [hprojR0] at hp; exact absurd (hconst_inj 0 (by simp [cm3B0, cm3C0]) hp) (by decide))
              have hC : (cm3ChildLib 0 3).filter (fun r => proj Finset.inter_subset_right r =
                  (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C0 } => (2 : Fin 3))) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro r hr hp
                simp only [cm3ChildLib, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl | rfl <;>
                  (rw [hprojC0] at hp; exact absurd (hconst_inj 0 (by simp [cm3B0, cm3C0]) hp) (by decide))
              rw [hL, hC]
          · rw [hsepEq1 σ]
            fin_cases (σ ⟨1, by simp [cm3B0, cm3C1]⟩)
            · rw [hfiltR1_0, hfiltC1_0, Finset.sum_singleton, Finset.sum_singleton]
              simp [μ0, μc1]
            · rw [hfiltR1_1, hfiltC1_1, Finset.sum_pair hR13,
                Finset.sum_insert (by simp [fun h => absurd (cm3ChildRow_inj (by decide) h).2 (by decide)]),
                Finset.sum_insert (by simp [fun h => absurd (cm3ChildRow_inj (by decide) h).2 (by decide)]),
                Finset.sum_singleton]
              simp [μ0, μc1, hR13.symm, hR23.symm, cm3ChildLib,
                fun h => absurd (cm3ChildRow_inj (by decide) h).1 (by decide)]
            · have hL : cm3L0.filter (fun r => proj Finset.inter_subset_left r =
                  (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C1 } => (2 : Fin 3))) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro r hr hp
                simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl <;>
                  (rw [hprojR1] at hp; exact absurd (hconst_inj 1 (by simp [cm3B0, cm3C1]) hp) (by decide))
              have hC : (cm3ChildLib 1 4).filter (fun r => proj Finset.inter_subset_right r =
                  (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C1 } => (2 : Fin 3))) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro r hr hp
                simp only [cm3ChildLib, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl | rfl <;>
                  (rw [hprojC1] at hp; exact absurd (hconst_inj 1 (by simp [cm3B0, cm3C1]) hp) (by decide))
              rw [hL, hC]
          · rw [hsepEq2 σ]
            fin_cases (σ ⟨2, by simp [cm3B0, cm3C2]⟩)
            · rw [hfiltR2_0, hfiltC2_0, Finset.sum_singleton, Finset.sum_singleton]
              simp [μ0, μc2]
            · rw [hfiltR2_1, hfiltC2_1, Finset.sum_pair hR23,
                Finset.sum_insert (by simp [fun h => absurd (cm3ChildRow_inj (by decide) h).2 (by decide)]),
                Finset.sum_insert (by simp [fun h => absurd (cm3ChildRow_inj (by decide) h).2 (by decide)]),
                Finset.sum_singleton]
              simp [μ0, μc2, hR13.symm, hR23.symm, cm3ChildLib,
                fun h => absurd (cm3ChildRow_inj (by decide) h).1 (by decide)]
            · have hL : cm3L0.filter (fun r => proj Finset.inter_subset_left r =
                  (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C2 } => (2 : Fin 3))) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro r hr hp
                simp only [cm3L0, cm3R1, cm3R2, cm3R3, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl <;>
                  (rw [hprojR2] at hp; exact absurd (hconst_inj 2 (by simp [cm3B0, cm3C2]) hp) (by decide))
              have hC : (cm3ChildLib 2 5).filter (fun r => proj Finset.inter_subset_right r =
                  (fun _ : { x : Fin 6 // x ∈ cm3B0 ∩ cm3C2 } => (2 : Fin 3))) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro r hr hp
                simp only [cm3ChildLib, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl | rfl <;>
                  (rw [hprojC2] at hp; exact absurd (hconst_inj 2 (by simp [cm3B0, cm3C2]) hp) (by decide))
              rw [hL, hC]
        · dsimp only [μc0]; split_ifs with h1 h2
          · subst h1; exact ⟨fun _ => by simp [cm3ChildLib], fun _ => by decide⟩
          · exact ⟨fun _ => h2, fun _ => by decide⟩
          · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩
        · dsimp only [μc1]; split_ifs with h1 h2
          · subst h1; exact ⟨fun _ => by simp [cm3ChildLib], fun _ => by decide⟩
          · exact ⟨fun _ => h2, fun _ => by decide⟩
          · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩
        · dsimp only [μc2]; split_ifs with h1 h2
          · subst h1; exact ⟨fun _ => by simp [cm3ChildLib], fun _ => by decide⟩
          · exact ⟨fun _ => h2, fun _ => by decide⟩
          · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩
      exact sInf_le ⟨mt, rfl, hcm, by rw [hmass]⟩
    · -- Lower bound: every compatible multiplicity tree has rootMass ≥ 5.
      refine le_sInf ?_
      rintro n ⟨mt, hforg, hcm, rfl⟩
      cases mt with
      | node B' L' μ₀ cs =>
        cases cs with
        | nil => simp [MultTree.forget, MultTree.forgetList, cm3Tree] at hforg
        | cons c0 cs1 =>
          cases cs1 with
          | nil => simp [MultTree.forget, MultTree.forgetList, cm3Tree] at hforg
          | cons c1 cs2 =>
            cases cs2 with
            | nil => simp [MultTree.forget, MultTree.forgetList, cm3Tree] at hforg
            | cons c2 cs3 =>
              cases cs3 with
              | cons _ _ => simp [MultTree.forget, MultTree.forgetList, cm3Tree] at hforg
              | nil =>
                cases c0 with
                | node C0' Lc0' μc0 cs0 =>
                  cases c1 with
                  | node C1' Lc1' μc1 cs1' =>
                    cases c2 with
                    | node C2' Lc2' μc2 cs2' =>
                      cases cs0 <;> cases cs1' <;> cases cs2' <;>
                        try (simp [MultTree.forget, MultTree.forgetList, cm3Tree] at hforg)
                      simp only [MultTree.forget, MultTree.forgetList, cm3Tree,
                        LibTree.node.injEq, List.cons.injEq, and_true] at hforg
                      rcases hforg with ⟨rfl, hL', ⟨rfl, hLc0⟩, ⟨rfl, hLc1⟩, ⟨rfl, hLc2⟩⟩
                      have hL'e : L' = cm3L0 := eq_of_heq hL'
                      have hLc0e : Lc0' = cm3ChildLib 0 3 := eq_of_heq hLc0
                      have hLc1e : Lc1' = cm3ChildLib 1 4 := eq_of_heq hLc1
                      have hLc2e : Lc2' = cm3ChildLib 2 5 := eq_of_heq hLc2
                      subst hL'e; subst hLc0e; subst hLc1e; subst hLc2e
                      rcases hcm with ⟨_, hedge, ⟨hsp0, _, _⟩, ⟨hsp1, _, _⟩, ⟨hsp2, _, _⟩, _⟩
                      have he0 : μ₀ cm3R1 + μ₀ cm3R2 ≥ 3 := by
                        have h := hedge (.node cm3C0 (cm3ChildLib 0 3) μc0 []) (by simp) (fun _ => 1)
                        rw [hfiltR0_1, Finset.sum_pair hR12, hfiltC0_1] at h
                        rw [h]
                        calc 3 = ({cm3ChildRow 0 3 1 0, cm3ChildRow 0 3 1 1, cm3ChildRow 0 3 1 2} :
                              Finset _).card := (hchild_card1 0 3 (by decide)).symm
                          _ = ∑ _ ∈ _, 1 := by simp
                          _ ≤ ∑ r ∈ _, μc0 r := Finset.sum_le_sum (fun r hr => (hsp0 r).mpr (by
                              simp only [cm3ChildLib, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
                              tauto))
                      have he1 : μ₀ cm3R1 + μ₀ cm3R3 ≥ 3 := by
                        have h := hedge (.node cm3C1 (cm3ChildLib 1 4) μc1 []) (by simp) (fun _ => 1)
                        rw [hfiltR1_1, Finset.sum_pair hR13, hfiltC1_1] at h
                        rw [h]
                        calc 3 = ({cm3ChildRow 1 4 1 0, cm3ChildRow 1 4 1 1, cm3ChildRow 1 4 1 2} :
                              Finset _).card := (hchild_card1 1 4 (by decide)).symm
                          _ = ∑ _ ∈ _, 1 := by simp
                          _ ≤ ∑ r ∈ _, μc1 r := Finset.sum_le_sum (fun r hr => (hsp1 r).mpr (by
                              simp only [cm3ChildLib, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
                              tauto))
                      have he2 : μ₀ cm3R2 + μ₀ cm3R3 ≥ 3 := by
                        have h := hedge (.node cm3C2 (cm3ChildLib 2 5) μc2 []) (by simp) (fun _ => 1)
                        rw [hfiltR2_1, Finset.sum_pair hR23, hfiltC2_1] at h
                        rw [h]
                        calc 3 = ({cm3ChildRow 2 5 1 0, cm3ChildRow 2 5 1 1, cm3ChildRow 2 5 1 2} :
                              Finset _).card := (hchild_card1 2 5 (by decide)).symm
                          _ = ∑ _ ∈ _, 1 := by simp
                          _ ≤ ∑ r ∈ _, μc2 r := Finset.sum_le_sum (fun r hr => (hsp2 r).mpr (by
                              simp only [cm3ChildLib, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
                              tauto))
                      apply Nat.cast_le.mpr
                      dsimp only [MultTree.rootMass, MultTree.rows, MultTree.mult, cm3L0]
                      rw [Finset.sum_insert (by simp [hR12, hR13]), Finset.sum_insert (by simp [hR23]),
                        Finset.sum_singleton]
                      omega
  exact ⟨hrip, htb0, htb1, htb2, ⟨3 / 2, 3 / 2, 3 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩, hmin5⟩

-- Countermodel 4: Acyclicity is strictly necessary — 3-cycle of pairwise edge-consistent
-- binary inequality libraries has NO phantom-free global row!
theorem cm4_cyclic_overlap_edgeConsistent_infeasible :
    let B01 : Finset (Fin 3) := {0, 1}
    let B12 : Finset (Fin 3) := {1, 2}
    let B20 : Finset (Fin 3) := {2, 0}
    let L01 : Finset (Tuple (fun _ : Fin 3 => Bool) B01) :=
      Finset.univ.filter (fun r => r ⟨0, by simp [B01]⟩ ≠ r ⟨1, by simp [B01]⟩)
    let L12 : Finset (Tuple (fun _ : Fin 3 => Bool) B12) :=
      Finset.univ.filter (fun r => r ⟨1, by simp [B12]⟩ ≠ r ⟨2, by simp [B12]⟩)
    let L20 : Finset (Tuple (fun _ : Fin 3 => Bool) B20) :=
      Finset.univ.filter (fun r => r ⟨2, by simp [B20]⟩ ≠ r ⟨0, by simp [B20]⟩)
    (∀ b : Bool, (∃ r ∈ L01, r ⟨0, by simp [B01]⟩ = b) ∧ (∃ r ∈ L01, r ⟨1, by simp [B01]⟩ = b)) ∧
    (∀ b : Bool, (∃ r ∈ L12, r ⟨1, by simp [B12]⟩ = b) ∧ (∃ r ∈ L12, r ⟨2, by simp [B12]⟩ = b)) ∧
    (∀ b : Bool, (∃ r ∈ L20, r ⟨2, by simp [B20]⟩ = b) ∧ (∃ r ∈ L20, r ⟨0, by simp [B20]⟩ = b)) ∧
    ¬ ∃ g : Tuple (fun _ : Fin 3 => Bool) Finset.univ,
        proj (Finset.subset_univ B01) g ∈ L01 ∧
        proj (Finset.subset_univ B12) g ∈ L12 ∧
        proj (Finset.subset_univ B20) g ∈ L20 := by
  let B01 : Finset (Fin 3) := {0, 1}
  let B12 : Finset (Fin 3) := {1, 2}
  let B20 : Finset (Fin 3) := {2, 0}
  let L01 : Finset (Tuple (fun _ : Fin 3 => Bool) B01) :=
    Finset.univ.filter (fun r => r ⟨0, by simp [B01]⟩ ≠ r ⟨1, by simp [B01]⟩)
  let L12 : Finset (Tuple (fun _ : Fin 3 => Bool) B12) :=
    Finset.univ.filter (fun r => r ⟨1, by simp [B12]⟩ ≠ r ⟨2, by simp [B12]⟩)
  let L20 : Finset (Tuple (fun _ : Fin 3 => Bool) B20) :=
    Finset.univ.filter (fun r => r ⟨2, by simp [B20]⟩ ≠ r ⟨0, by simp [B20]⟩)
  refine ⟨fun b => ⟨⟨fun x => if x.1 = 0 then b else !b, ?_, by simp⟩,
      ⟨fun x => if x.1 = 1 then b else !b, ?_, by simp⟩⟩,
    fun b => ⟨⟨fun x => if x.1 = 1 then b else !b, ?_, by simp⟩,
      ⟨fun x => if x.1 = 2 then b else !b, ?_, by simp⟩⟩,
    fun b => ⟨⟨fun x => if x.1 = 2 then b else !b, ?_, by simp⟩,
      ⟨fun x => if x.1 = 0 then b else !b, ?_, by simp⟩⟩, ?_⟩
  · simp [L01]
  · simp [L01]
  · simp [L12]
  · simp [L12]
  · simp [L20]
  · simp [L20]
  · rintro ⟨g, h01, h12, h20⟩
    have h1 : g ⟨0, Finset.mem_univ 0⟩ ≠ g ⟨1, Finset.mem_univ 1⟩ := (Finset.mem_filter.mp h01).2
    have h2 : g ⟨1, Finset.mem_univ 1⟩ ≠ g ⟨2, Finset.mem_univ 2⟩ := (Finset.mem_filter.mp h12).2
    have h3 : g ⟨2, Finset.mem_univ 2⟩ ≠ g ⟨0, Finset.mem_univ 0⟩ := (Finset.mem_filter.mp h20).2
    cases hA : g ⟨0, Finset.mem_univ 0⟩ <;>
    cases hB : g ⟨1, Finset.mem_univ 1⟩ <;>
    cases hC : g ⟨2, Finset.mem_univ 2⟩ <;>
      simp [hA, hB, hC] at h1 h2 h3

-- Countermodel 5: Empty local libraries, empty bag, non-injective domain map strictly shrinking
-- `minGlobalRows`, and operational `AddRowStep` reachability ≠ `EqvGen (AddRowStep)`.
theorem cm5_degenerate_empty_noninjective_and_operational :
    -- 5A: Empty local libraries on two bags → 0 global rows
    (minGlobalRows (twoBagTree cm1B1 cm1B2 (∅ : Finset (Tuple cm1Dom cm1B1)) ∅) = 0) ∧
    -- 5B: Empty bag with unique empty tuple → 1 global row
    (let tE : LibTree Empty Empty.elim := .node ∅ {fun x => Empty.elim x.1} []
     minGlobalRows tE = 1) ∧
    -- 5C: Non-injective domain map strictly shrinks `minGlobalRows` (2 → 1)
    (let tBool : LibTree (Fin 1) (fun _ => Bool) := .node {0} Finset.univ []
     let f : ∀ _ : Fin 1, Bool → Unit := fun _ _ => ()
     minGlobalRows tBool = 2 ∧ minGlobalRows (mapLibTree f tBool) = 1) ∧
    -- 5D: Operational `AddRowStep` reachability strictly differs from `EqvGen`
    (let t1 : LibTree (Fin 1) (fun _ => Unit) := .node {0} {fun _ => ()} []
     let g0 : Tuple (fun _ : Fin 1 => Unit) t1.vars := fun _ => ()
     AddRowStep t1 ∅ {g0} ∧
     Relation.EqvGen (AddRowStep t1) {g0} ∅ ∧
     ¬ Relation.ReflTransGen (AddRowStep t1) {g0} ∅) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoBag_minGlobalRows_exact cm1B1 cm1B2 ∅ ∅ (by simp)]
    simp [twoBagFormula]
  · let tE : LibTree Empty Empty.elim := .node ∅ {fun x => Empty.elim x.1} []
    refine minGlobalRows_eq_of_isLeast ⟨{fun x => Empty.elim x.1}, Finset.card_singleton _, ?_⟩ ?_
    · refine ⟨?_, trivial⟩
      ext r; simp only [Finset.image_singleton, Finset.mem_singleton]
      exact ⟨fun h => by funext x; exact Empty.elim x.1, fun h => by funext x; exact Empty.elim x.1⟩
    · intro G ⟨himg, _⟩
      have hle : ({fun x => Empty.elim x.1} : Finset (Tuple Empty.elim ∅)).card ≤ G.card := by
        rw [← himg]; exact Finset.card_image_le
      simpa using hle
  · let tBool : LibTree (Fin 1) (fun _ => Bool) := .node {0} Finset.univ []
    let f : ∀ _ : Fin 1, Bool → Unit := fun _ _ => ()
    let eB : Bool ≃ Tuple (fun _ : Fin 1 => Bool) {0} :=
      { toFun := fun b _ => b
        invFun := fun r => r ⟨0, Finset.mem_singleton_self 0⟩
        left_inv := fun _ => rfl
        right_inv := fun r => by funext ⟨v, hv⟩; rw [Finset.mem_singleton.mp hv] }
    have hcardB : (Finset.univ : Finset (Tuple (fun _ : Fin 1 => Bool) {0})).card = 2 := by
      rw [Finset.card_univ, ← Fintype.card_congr eB, Fintype.card_bool]
    have hm1 : minGlobalRows tBool = 2 := by
      refine minGlobalRows_eq_of_isLeast ⟨Finset.univ, ?_, ?_, trivial⟩ ?_
      · have hEq : tBool.vars = {0} := by simp [tBool, LibTree.vars, LibTree.varsList]
        let eV : Tuple (fun _ : Fin 1 => Bool) {0} ≃ Tuple (fun _ : Fin 1 => Bool) tBool.vars :=
          { toFun := castTuple hEq.symm, invFun := castTuple hEq,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Finset.card_univ, ← Fintype.card_congr eV, ← Finset.card_univ, hcardB]
      · ext r
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨castTuple (by simp [tBool, LibTree.vars, LibTree.varsList] : ({0} : Finset (Fin 1)) = tBool.vars) r,
          by funext ⟨v, hv⟩; rfl⟩
      · intro G ⟨himg, _⟩
        rw [← hcardB, ← himg]
        exact Finset.card_image_le
    have hm2 : minGlobalRows (mapLibTree f tBool) = 1 := by
      refine minGlobalRows_eq_of_isLeast ⟨{fun _ => ()}, Finset.card_singleton _, ?_, trivial⟩ ?_
      · ext r
        simp only [mapLibTree, Finset.image_singleton, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨fun _ => ⟨eB false, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
      · intro G ⟨himg, _⟩
        have h1 : (fun _ => () : Tuple (fun _ : Fin 1 => Unit) {0}) ∈
            (Finset.univ : Finset (Tuple (fun _ : Fin 1 => Bool) {0})).image (mapTuple f) :=
          Finset.mem_image.mpr ⟨eB false, Finset.mem_univ _, rfl⟩
        rw [← himg] at h1
        rcases Finset.mem_image.mp h1 with ⟨g, hg, _⟩
        exact Finset.card_pos.mpr ⟨g, hg⟩
    exact ⟨hm1, hm2⟩
  · let t1 : LibTree (Fin 1) (fun _ => Unit) := .node {0} {fun _ => ()} []
    let g0 : Tuple (fun _ : Fin 1 => Unit) t1.vars := fun _ => ()
    have hg0_mem : g0 ∈ natJoin t1 := by
      simp only [natJoin, natJoinList, t1, Finset.mem_biUnion, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter]
      refine ⟨fun _ => (), rfl, fun x => False.elim (Finset.notMem_empty x.1 x.2),
        ⟨rfl, by funext ⟨v, hv⟩; simp at hv⟩, Subsingleton.elim _ _⟩
    have hstep : AddRowStep t1 ∅ {g0} :=
      ⟨Finset.empty_subset _, g0, hg0_mem, Finset.notMem_empty g0, by simp⟩
    have heqv : Relation.EqvGen (AddRowStep t1) {g0} ∅ :=
      Relation.EqvGen.symm ∅ {g0} (Relation.EqvGen.rel ∅ {g0} hstep)
    have hnot : ¬ Relation.ReflTransGen (AddRowStep t1) {g0} ∅ := by
      intro hr
      have hle := (addRowReachable_subset_and_card_le hr).2
      simp at hle
    exact ⟨hstep, heqv, hnot⟩

end MinimumPhantomFreeLibraries

#print axioms MinimumPhantomFreeLibraries.zipBySepAux_spec
#print axioms MinimumPhantomFreeLibraries.realizesMultList_of_multiset_eq
#print axioms MinimumPhantomFreeLibraries.realizesExact_toFinset_of_realizesMultList
#print axioms MinimumPhantomFreeLibraries.induceMultTree_sound
#print axioms MinimumPhantomFreeLibraries.exists_realizeFromMult
#print axioms MinimumPhantomFreeLibraries.minGlobalRows_eq_minCompatMass
#print axioms MinimumPhantomFreeLibraries.optimal_realizeFromMult_nodup
#print axioms MinimumPhantomFreeLibraries.root_rows_card_le_minGlobalRows
#print axioms MinimumPhantomFreeLibraries.twoBag_minGlobalRows_exact
#print axioms MinimumPhantomFreeLibraries.twoBag_infeasible_of_not_edgeConsistent
#print axioms MinimumPhantomFreeLibraries.addRowReachable_subset_and_card_le
#print axioms MinimumPhantomFreeLibraries.mapLibTree_preserves_realizesExact
#print axioms MinimumPhantomFreeLibraries.minGlobalRows_mapLibTree_le
#print axioms MinimumPhantomFreeLibraries.cm1_independently_minimal_local_not_globally_minimal
#print axioms MinimumPhantomFreeLibraries.cm2_independently_minimal_incompatible
#print axioms MinimumPhantomFreeLibraries.cm3_three_child_star_integrality_gap
#print axioms MinimumPhantomFreeLibraries.cm4_cyclic_overlap_edgeConsistent_infeasible
#print axioms MinimumPhantomFreeLibraries.cm5_degenerate_empty_noninjective_and_operational