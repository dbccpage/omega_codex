import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.VanishingCycles
open MulAction

structure SerreGraph (C B : Type) where
  source : B → C
  reverse : B → B
  reverse_reverse : ∀ b, reverse (reverse b) = b
  connected : ∀ S : Set C, S.Nonempty → (∀ b, source b ∈ S → source (reverse b) ∈ S) → S = .univ

namespace SerreGraph
variable {C B : Type} (Γ : SerreGraph C B) (G : Type) [Group G] [MulAction G C] [MulAction G B]

class IsAction : Prop where
  source_smul : ∀ (γ : G) b, Γ.source (γ • b) = γ • Γ.source b
  reverse_smul : ∀ (γ : G) b, Γ.reverse (γ • b) = γ • Γ.reverse b
  smul_ne_reverse : ∀ (γ : G) b, γ • b ≠ Γ.reverse b

export IsAction (source_smul reverse_smul smul_ne_reverse)

attribute [simp] reverse_reverse source_smul reverse_smul

def Leaves (S : Set C) (b : B) : Prop := Γ.source b ∈ S ∧ Γ.source (Γ.reverse b) ∉ S

theorem exists_leaves {S : Set C} (h : S.Nonempty) (h' : Sᶜ.Nonempty) : ∃ b, Γ.Leaves S b := by
  by_contra! hS
  exact Set.nonempty_compl.1 h' (Γ.connected S h (by simpa [Leaves] using hS))

def valence (c : C) : ℕ := (Quotient.mk (orbitRel G B) '' {b | Γ.source b = c}).ncard

variable [Γ.IsAction G]

instance instIsActionSubtypeMemSubgroup (K : Subgroup G) : Γ.IsAction K :=
  ⟨fun γ => source_smul γ.1, fun γ => reverse_smul γ.1, fun γ => smul_ne_reverse γ.1⟩

def edgeSetoid : Setoid B where
  r a b := ∃ γ : G, γ • b = a ∨ γ • Γ.reverse b = a
  iseqv.refl _ := ⟨1, by simp⟩
  iseqv.symm := by rintro _ b ⟨γ, rfl | rfl⟩ <;> exact ⟨γ⁻¹, by simp⟩
  iseqv.trans := by rintro _ _ b ⟨γ, rfl | rfl⟩ ⟨δ, rfl | rfl⟩ <;> exact ⟨γ * δ, by simp [mul_smul]⟩

abbrev Edge := Quotient (Γ.edgeSetoid G)

def edge (b : B) : Γ.Edge G := ⟦b⟧

structure IsSide (S : Set C) : Prop where
  smul_mem : ∀ (γ : G) c, γ • c ∈ S ↔ c ∈ S
  nonempty : S.Nonempty
  nonempty_compl : Sᶜ.Nonempty
  exists_edge : ∃ e, ∀ b, Γ.Leaves S b → Γ.edge G b = e

def IsBridgeless : Prop := ∀ S, ¬Γ.IsSide G S

variable {G}

def IsForest (T : Set (Γ.Edge G)) : Prop := ∀ Z ⊆ T, Z.Nonempty →
  ∃ b, Γ.edge G b ∈ Z ∧ ∀ a, Γ.source a = Γ.source b → Γ.edge G a ∈ Z → a ∈ orbit G b

variable {Γ} {a b : B} {S : Set C}

theorem edge_eq_edge : Γ.edge G a = Γ.edge G b ↔ ∃ γ : G, γ • b = a ∨ γ • Γ.reverse b = a := Quotient.eq

@[simp] theorem edge_out (e : Γ.Edge G) : Γ.edge G e.out = e := e.out_eq

@[simp] theorem edge_smul (γ : G) : Γ.edge G (γ • b) = Γ.edge G b := edge_eq_edge.2 ⟨γ, .inl rfl⟩

@[simp] theorem edge_reverse : Γ.edge G (Γ.reverse b) = Γ.edge G b := edge_eq_edge.2 ⟨1, by simp⟩

@[simp] theorem stabilizer_reverse : stabilizer G (Γ.reverse b) = stabilizer G b := by
  ext γ
  simp only [mem_stabilizer_iff, ← reverse_smul, (Function.Involutive.injective Γ.reverse_reverse).eq_iff]

theorem stabilizer_le_source : stabilizer G b ≤ stabilizer G (Γ.source b) :=
  fun γ h => (source_smul γ b).symm.trans (congrArg _ h)

theorem Leaves.mem_orbit (hb : Γ.Leaves S b) (hS : ∀ (γ : G) c, γ • c ∈ S ↔ c ∈ S) (ha : Γ.source a ∈ S)
    (h : Γ.edge G a = Γ.edge G b) : a ∈ orbit G b := by
  obtain ⟨γ, rfl | rfl⟩ := edge_eq_edge.1 h
  exacts [⟨γ, rfl⟩, (hb.2 (by simpa [hS] using ha)).elim]

theorem IsSide.exists_branch (h : Γ.IsSide G S) : ∃ b, Γ.Leaves S b ∧ ∀ a, Γ.Leaves S a → a ∈ orbit G b :=
  let ⟨b, hb⟩ := Γ.exists_leaves h.nonempty h.nonempty_compl
  let ⟨_, he⟩ := h.exists_edge
  ⟨b, hb, fun a ha => hb.mem_orbit h.smul_mem ha.1 ((he a ha).trans (he b hb).symm)⟩

theorem edge_eq_of_not_iff (h : ∀ a, Γ.Leaves S a → a ∈ orbit G b)
    (ha : ¬(Γ.source a ∈ S ↔ Γ.source (Γ.reverse a) ∈ S)) : Γ.edge G a = Γ.edge G b := by
  have : Γ.Leaves S a ∨ Γ.Leaves S (Γ.reverse a) := by simp only [Leaves, reverse_reverse]; tauto
  obtain ⟨γ, hγ⟩ | ⟨γ, hγ⟩ := this.imp (h _) (h _) <;> simpa using congrArg (Γ.edge G) hγ.symm

theorem IsBridgeless.of_orbit_subset [Finite G] (h : Γ.IsBridgeless G) {H : Type} [Group H] [MulAction H C]
    [MulAction H B] [Γ.IsAction H] (le : ∀ b : B, orbit H b ⊆ orbit G b) : Γ.IsBridgeless H := fun S hS => by
  obtain ⟨b, hb, unique⟩ := hS.exists_branch
  replace unique := fun a ha => le b (unique a ha)
  let f (c : C) := {γ : G | γ • c ∈ S}.ncard
  have invariant (γ : G) (c) : f (γ • c) = f c :=
    Nat.card_congr ((Equiv.mulRight γ).subtypeEquiv (by simp [mul_smul]))
  refine h {c | f c = f (Γ.source b)} ⟨by simp [invariant], ⟨_, rfl⟩, ⟨Γ.source (Γ.reverse b), ?_⟩,
    Γ.edge G b, fun a ha => by_contra fun ne => ha.2 (.trans ?_ ha.1)⟩
  · refine (Set.ncard_lt_ncard ⟨fun γ hγ => by_contra fun hγ' => ?_, fun h => ?_⟩).ne
    · obtain ⟨δ, hδ⟩ := unique (γ • Γ.reverse b) ⟨by simpa, by simpa⟩
      exact smul_ne_reverse (Γ := Γ) (γ⁻¹ * δ) b (by simp [mul_smul, hδ])
    · simpa [hb.1, hb.2] using @h 1
  · refine congrArg Set.ncard (Set.ext fun γ => .symm (by_contra fun hγ => ne ?_))
    simpa using edge_eq_of_not_iff (a := γ • a) unique (by simpa)

variable [Finite C] [Finite B]

theorem exists_spanningTree (e : Γ.Edge G) : ∃ T : Set (Γ.Edge G), Γ.IsForest T ∧
    Nat.card (orbitRel.Quotient G C) ≤ T.ncard + 1 ∧ (Γ.IsBridgeless G → e ∉ T) := by
  let trees := {T : Set (Γ.Edge G) | Γ.IsForest T ∧ (Γ.IsBridgeless G → e ∉ T) ∧
    ∃ S : Set (orbitRel.Quotient G C), S.ncard = T.ncard + 1 ∧ ∀ b, Γ.edge G b ∈ T → ⟦Γ.source b⟧ ∈ S}
  obtain ⟨T, ⟨forest, avoids, S, card, ends⟩, maximal⟩ := trees.toFinite.exists_maximal
    ⟨∅, by simp [IsForest], by simp, {⟦Γ.source e.out⟧}, by simp⟩
  refine ⟨T, forest, by_contra fun lt => ?_, avoids⟩
  let U : Set C := {c | ⟦c⟧ ∉ S}
  have mk_smul (γ : G) (c : C) : (⟦γ • c⟧ : orbitRel.Quotient G C) = ⟦c⟧ := Quotient.sound ⟨γ, rfl⟩
  have hU (γ : G) (c) : γ • c ∈ U ↔ c ∈ U := by simp [U, mk_smul]
  have h₁ : U.Nonempty :=
    (Set.nonempty_compl (s := S).2 (by rintro rfl; simp [← card] at lt)).preimage Quotient.mk_surjective
  have h₂ : Uᶜ.Nonempty := ((Set.nonempty_of_ncard_ne_zero (s := S) (by omega)).preimage
    Quotient.mk_surjective).mono fun _ => not_not_intro
  obtain ⟨b, hb, ne⟩ : ∃ b, Γ.Leaves U b ∧ (Γ.IsBridgeless G → Γ.edge G b ≠ e) := by
    by_contra! h
    obtain ⟨b, hb⟩ := Γ.exists_leaves h₁ h₂
    exact (h b hb).1 U ⟨hU, h₁, h₂, e, fun a ha => (h a ha).2⟩
  have new : Γ.edge G b ∉ T := mt (ends b) hb.1
  refine new (maximal ⟨fun Z hZ hZ' => ?_, by grind, insert ⟦Γ.source b⟧ S, ?_, ?_⟩
    (T.subset_insert (Γ.edge G b)) (.inl rfl))
  · by_cases h : Γ.edge G b ∈ Z
    · refine ⟨b, h, fun a ha ha' => ?_⟩
      have : Γ.source a ∈ U := ha ▸ hb.1
      exact hb.mem_orbit hU this ((hZ ha').resolve_right (mt (ends a) this))
    · exact forest Z (by grind) hZ'
  · rw [Set.ncard_insert_of_notMem new, Set.ncard_insert_of_notMem hb.1, card]
  · rintro a (ha | ha)
    · obtain ⟨γ, rfl | rfl⟩ := edge_eq_edge.1 ha <;> simp [mk_smul, not_not.1 hb.2]
    · exact .inr (ends a ha)

omit [Finite C] in
variable (Γ) in
theorem two_mul_card_edge_le [Fintype (orbitRel.Quotient G C)] {r : orbitRel.Quotient G C → C}
    (hr : ∀ v, ⟦r v⟧ = v) : 2 * Nat.card (Γ.Edge G) ≤ ∑ v, Γ.valence G (r v) := by
  refine le_trans ?_ (Set.ncard_iUnion_le_of_fintype _)
  rw [Set.iUnion_eq_univ_iff.2 (Quotient.ind fun b => ?_), Set.ncard_univ, two_mul, ← Nat.card_sum]
  · refine Nat.card_le_card_of_injective (Sum.elim (⟦·.out⟧) (⟦Γ.reverse ·.out⟧)) (.sumElim ?_ ?_ ?_)
    all_goals
      intro e e' h
      obtain ⟨γ, hγ⟩ := Quotient.exact h.symm
      obtain rfl : e = e' := by simpa using congrArg (Γ.edge G) hγ
    exacts [rfl, rfl, smul_ne_reverse γ _ hγ]
  · obtain ⟨γ, hγ⟩ := Quotient.exact (hr ⟦Γ.source b⟧)
    exact ⟨_, γ • b, (source_smul γ b).trans hγ, Quotient.sound ⟨γ, rfl⟩⟩

omit [Finite B] in
theorem isBridgeless_of_coboundaries {A : Type} (M : Subgroup G) [normal : M.Normal]
    (free : ∀ b : B, stabilizer G b ≤ M)
    (coboundary : ∀ b, ∃ f : C → A, (∀ (γ : M) c, f (γ • c) = f c) ∧
      ∀ a, f (Γ.source a) ≠ f (Γ.source (Γ.reverse a)) ↔ Γ.edge G a = Γ.edge G b)
    (leaf : ∀ b, stabilizer G (Γ.source b) ≤ M → 1 < Γ.valence G (Γ.source b)) : Γ.IsBridgeless M := fun S hS => by
  induction S using WellFoundedLT.induction with | _ S minimal
  obtain ⟨b, hb, unique⟩ := hS.exists_branch
  have constant {A : Type} (f : C → A) (e) (hf : ∀ (γ : M) c, f (γ • c) = f c)
      (h : ∀ a, Γ.source a ∈ S → f (Γ.source a) ≠ f (Γ.source (Γ.reverse a)) → Γ.edge M a = e) :
      ∀ c ∈ S, f c = f (Γ.source b) := by
    by_contra! ne
    refine minimal {c ∈ S | f c ≠ f (Γ.source b)} ⟨fun _ => And.left, fun h => (h hb.1).2 rfl⟩
      ⟨by simp only [Set.mem_ofPred, hf, hS.smul_mem, implies_true], ne, ⟨Γ.source b, by simp⟩, e,
        fun a ha => h a ha.1.1 fun eq => ?_⟩
    obtain ⟨γ, rfl⟩ := unique a ⟨ha.1.1, fun h => ha.2 ⟨h, eq ▸ ha.1.2⟩⟩
    exact ha.1.2 (by rw [source_smul, hf])
  have translate (γ : G) : ∀ c ∈ S, (γ • c ∈ S) = (γ • Γ.source b ∈ S) := by
    refine constant (γ • · ∈ S) (Γ.edge M (γ⁻¹ • b)) (fun δ c => ?_) fun a _ ha => ?_
    · simpa [mul_smul, Subgroup.smul_def] using hS.smul_mem ⟨_, normal.conj_mem _ δ.2 γ⟩ (γ • c)
    obtain ⟨δ, hδ⟩ := edge_eq_edge.1 (edge_eq_of_not_iff (a := γ • a) unique (by simpa using ha))
    exact edge_eq_edge.2 ⟨⟨_, normal.conj_mem' _ δ.2 γ⟩, by
      simpa [mul_smul, inv_smul_eq_iff, Subgroup.smul_def] using hδ⟩
  have disjoint {γ : G} {c} (hc : c ∈ S) (h : γ • c ∈ S) : γ ∈ M := by
    obtain ⟨δ, hδ⟩ := unique (γ • b) ⟨by rwa [source_smul, ← translate γ c hc], fun h' => by
      simpa [hc, hb.2] using (translate γ⁻¹ _ h').trans (translate γ⁻¹ _ h).symm⟩
    exact (M.mul_mem_cancel_left δ⁻¹.2).1 (free b ((mul_smul ..).trans (inv_smul_eq_iff.2 hδ.symm)))
  obtain ⟨_, ⟨a, ha : Γ.source a = _, rfl⟩, ne⟩ :=
    Set.exists_ne_of_one_lt_ncard (leaf b fun γ (h : γ • _ = _) => disjoint hb.1 (h.symm ▸ hb.1)) ⟦b⟧
  have h₁ : Γ.source a ∈ S := ha ▸ hb.1
  have h₂ : Γ.source (Γ.reverse a) ∈ S :=
    by_contra fun h => ne (Quotient.sound (orbit_subgroup_subset M b (unique a ⟨h₁, h⟩)))
  obtain ⟨f, hf, support⟩ := coboundary a
  refine (support a).2 rfl (ha ▸ (constant f (Γ.edge M a) hf (fun e he h => ?_) _ h₂).symm)
  obtain ⟨γ, hγ⟩ := edge_eq_edge.1 ((support e).1 h)
  refine edge_eq_edge.2 ⟨⟨γ, ?_⟩, hγ⟩
  obtain rfl | rfl := hγ <;> rw [source_smul] at he
  exacts [disjoint h₁ he, disjoint h₂ he]

end SerreGraph
end MainClauses.AnabelianReciprocity.Forms.Prym.VanishingCycles
