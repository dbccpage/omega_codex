import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs.OperatorAction

namespace AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section

theorem rel_right_unique_of_left_unique {α β : Type} (sa : Finset α) (sb : Finset β) (R : α → β → Prop) (hc : sb.card = sa.card)
    (h1 : ∀ i ∈ sa, ∃ j ∈ sb, R i j) (h2 : ∀ (i i' : α) (j : β), R i j → R i' j → i = i') {i : α} {j j' : β}
    (hj : j ∈ sb) (hj' : j' ∈ sb) (r : R i j) (r' : R i j') : j = j' := by
  choose f f1 f2 using h1
  have hs := Finset.surj_on_of_inj_on_of_card_le f f1
    (fun i1 i2 a1 a2 e => h2 i1 i2 _ (f2 i1 a1) (e ▸ f2 i2 a2)) hc.le
  obtain ⟨i1, a1, rfl⟩ := hs j hj
  obtain ⟨i2, a2, rfl⟩ := hs j' hj'
  obtain rfl := h2 _ _ _ r (f2 i1 a1)
  obtain rfl := h2 _ _ _ r' (f2 i2 a2)
  rfl

theorem rel_one_zero_of_odd {α : Type} {r : α → α → Prop} (hr : Equivalence r) (f : ℕ → α) (x1 x2 : α)
    (h1 : ∀ i k : ℕ, r (f i) (f k) → r (f (i + 1)) (f (k + 1))) (h2 : ∀ i : ℕ, r (f i) x1 ∨ r (f i) x2)
    {n : ℕ} (hn : Odd n) (h : r (f n) (f 0)) : r (f 1) (f 0) := by
  have sh : ∀ l i k : ℕ, r (f i) (f k) → r (f (i + l)) (f (k + l)) := fun l i k h => by
    induction l with
    | zero => exact h
    | succ l ih => exact h1 _ _ ih
  have h3 : r (f 1) (f 0) ∨ r (f 2) (f 1) ∨ r (f 2) (f 0) := by
    rcases h2 0 with a | a <;> rcases h2 1 with b | b <;> rcases h2 2 with c | c <;>
      first
      | exact Or.inl (hr.trans b (hr.symm a))
      | exact Or.inr (Or.inl (hr.trans c (hr.symm b)))
      | exact Or.inr (Or.inr (hr.trans c (hr.symm a)))
  obtain ⟨k, rfl⟩ := hn
  rcases h3 with a | a | a
  · exact a
  · have : ∀ l : ℕ, r (f (l + 1)) (f 1) := fun l => by
      induction l with
      | zero => exact hr.refl _
      | succ l ih =>
        have b := sh l _ _ a
        rw [add_comm 2 l, add_comm 1 l] at b
        exact hr.trans b ih
    exact hr.trans (hr.symm (this _)) h
  · have : ∀ l : ℕ, r (f (2 * l + 1)) (f 1) := fun l => by
      induction l with
      | zero => exact hr.refl _
      | succ l ih =>
        have b := sh (2 * l + 1) _ _ a
        rw [show 2 + (2 * l + 1) = 2 * (l + 1) + 1 by ring, zero_add] at b
        exact hr.trans b ih
    exact hr.trans (hr.symm (this _)) h

def walkTo {α : Type} (P : α → Prop) (R : α → α → Prop) : ℕ → α → Prop
  | 0, v => P v
  | n + 1, v => ∃ w : α, R v w ∧ walkTo P R n w
def walkDist {α : Type} (P : α → Prop) (R : α → α → Prop) (v : α) : ℕ := sInf {n : ℕ | walkTo P R n v}

theorem walkTo_map {α : Type} {P : α → Prop} {R : α → α → Prop} (f : α → α) (h1 : ∀ v : α, P v → P (f v))
    (h2 : ∀ v w : α, R v w → R (f v) (f w)) (n : ℕ) : ∀ v : α, walkTo P R n v → walkTo P R n (f v) := by
  induction n with
  | zero => exact h1
  | succ n ih => exact fun v ⟨w, a, b⟩ => ⟨f w, h2 v w a, ih w b⟩
theorem exists_rel_walkDist_lt {α : Type} {P : α → Prop} {R : α → α → Prop} {v : α} (h : ∃ n : ℕ, walkTo P R n v)
    (hv : ¬ P v) : ∃ w : α, R v w ∧ walkDist P R w < walkDist P R v := by
  have h1 : walkTo P R (walkDist P R v) v := Nat.sInf_mem (s := {n : ℕ | walkTo P R n v}) h
  generalize walkDist P R v = n at h1
  cases n with
  | zero => exact absurd h1 hv
  | succ n =>
    obtain ⟨w, a, b⟩ := h1
    exact ⟨w, a, Nat.lt_succ_of_le (Nat.sInf_le b)⟩

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
theorem exists_conj_representatives_of_finite (S : Set (Subgroup F)) (A : Subgroup F) (S0 : Set (Subgroup F)) (h0 : S0.Finite)
    (h : ∀ X ∈ S, ∃ Y ∈ S0, Y ∈ S ∧ ∃ m ∈ A, X = cj m Y) : ∃ (n : ℕ) (r : Fin n → Subgroup F), IsConjugacyRepresentatives S A r := by
  have : Finite (S0 ∩ S : Set (Subgroup F)) := (h0.inter_of_left _).to_subtype
  have : Finite (Quotient (ClS cj cj_one_eq_self cj_mul_eq_cj_cj A S)) :=
    Finite.of_surjective (fun t : (S0 ∩ S : Set (Subgroup F)) => Quotient.mk _ (⟨t.1, t.2.2⟩ : S)) fun q => by
      induction q using Quotient.inductionOn with
      | h W =>
        obtain ⟨Y, y1, y2, y3⟩ := h W.1 W.2
        exact ⟨⟨Y, y1, y2⟩, Quotient.sound y3⟩
  let q := Finite.equivFin (Quotient (ClS cj cj_one_eq_self cj_mul_eq_cj_cj A S))
  refine ⟨_, fun i => (q.symm i).out.1, fun i => (q.symm i).out.2, fun W hW => ?_⟩
  have key : ∀ i, (∃ m ∈ A, W = cj m (q.symm i).out.1) ↔ i = q (Quotient.mk _ ⟨W, hW⟩) := fun i => by
    rw [← Equiv.symm_apply_eq, ← Quotient.out_eq (q.symm i), Quotient.eq, Quotient.out_eq]
    rfl
  exact ⟨_, (key _).2 rfl, fun i hi => (key i).1 hi⟩

variable {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {g : ℕ}
theorem edge_ends_eq_or_swap {N : Subgroup F} (a : T.Ax1 p (nil F) g N) {C U U' W W' : Subgroup F} (h : T.AreEndsOfEdge N C U U')
    (h' : T.AreEndsOfEdge N C W W') : (W = U ∧ W' = U') ∨ (W = U' ∧ W' = U) := by
  rcases a.two C U U' h W h'.2.1 h'.2.2.2.2.1 with e | e <;>
    rcases a.two C U U' h W' h'.2.2.1 h'.2.2.2.2.2 with e' | e'
  · exact absurd (e.trans e'.symm) h'.2.2.2.1
  · exact Or.inl ⟨e, e'⟩
  · exact Or.inr ⟨e, e'⟩
  · exact absurd (e.trans e'.symm) h'.2.2.2.1
theorem edge_ends_symm {N C U U' : Subgroup F} (h : T.AreEndsOfEdge N C U U') : T.AreEndsOfEdge N C U' U :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩
theorem edge_ends_conj {N : Subgroup F} (a : T.Ax1 p (nil F) g N) {m : F} (hm : m ∈ SubgroupNormaliser N) {C U U' : Subgroup F}
    (h : T.AreEndsOfEdge N C U U') : T.AreEndsOfEdge N (cj m C) (cj m U) (cj m U') := conjSubgroupTriple_mem_Ds a m hm (C, U, U') h
def edgeStepMovedByConj (T : SubgroupTreeData F) (M A : Subgroup F) (φ : MulAut F) (U U' : Subgroup F) : Prop :=
  ∃ C : Subgroup F, T.AreEndsOfEdge M C U U' ∧ ∃ m ∈ A, cA φ C = cj m C ∧ cA φ U = cj m U ∧ cA φ U' = cj m U'
theorem edgeStepMovedByConj_of_eq_conj {M A : Subgroup F} (a : T.Ax1 p (nil F) g M) (hA : A ≤ SubgroupNormaliser M) {φ : MulAut F} {C U U' : Subgroup F}
    (h : T.AreEndsOfEdge M C U U') (h' : T.AreEndsOfEdge M (cA φ C) (cA φ U) (cA φ U')) {m : F} (hm : m ∈ A) (e1 : cA φ C = cj m C)
    (e2 : cA φ U = cj m U) : edgeStepMovedByConj T M A φ U U' := by
  refine ⟨C, h, m, hm, e1, e2, ?_⟩
  have h2 := edge_ends_conj a (hA hm) h
  rw [e1] at h'
  rcases edge_ends_eq_or_swap a h2 h' with e | e
  · exact e.2
  · exact absurd (e2.symm.trans e.1) h2.2.2.2.1

end
end AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
