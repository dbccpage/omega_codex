import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions.Jumps
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical
open Matrix Module Finset Topology
namespace ArtinAllFields.Cx.EndAndLeviPositions
open Ch
variable {p N N₁ N₂ n i : ℕ} {K : Type} [Field K] [NumberField K] (X : Side p K) {S : Set (Pl K)} {I I' I'' : Pos K} {T T' : Finset ℕ} {𝓘 : Types}

section
variable (F : CoordSubspace K N) (a : GA K N) (v : Pl K)
theorem loc_eq : X.loc F v = bc _ (if v ∈ X.P then ann F else F) := by
  rw [Side.loc, bc]; congr 2; split_ifs
  exacts [Set.ext fun _ => mem_ann.symm, rfl]

def localSubspaceInFrame : CoordSubspace (v.adicCompletion K) N := (X.loc F v).comap (a.val.map (ev v)).mulVecLin
theorem mem_localSubspaceInFrame {x} : x ∈ localSubspaceInFrame X F a v ↔ a.val.map (ev v) *ᵥ x ∈ X.loc F v := .rfl
theorem mem_pos : i ∈ X.pos F a v ↔ ∃ h, Jump (localSubspaceInFrame X F a v) ⟨i, h⟩ ↔ v ∉ X.P := by
  simp only [Side.pos, mem_map, mem_filter, mem_univ, true_and]
  exact ⟨by rintro ⟨j, h, rfl⟩; exact ⟨j.2, h⟩, fun ⟨_, h⟩ => ⟨_, h, rfl⟩⟩
theorem pos_subset : X.pos F a v ⊆ range N := fun _ h => mem_range.2 ((mem_pos ..).1 h).1
theorem pos_eq : X.pos F a v = if v ∈ X.P then range N \ jumps (localSubspaceInFrame X F a v) else jumps (localSubspaceInFrame X F a v) := by
  ext i; by_cases h : v ∈ X.P <;> by_cases l : i < N <;> simp [mem_pos, mem_jumps, h, l]
theorem card_pos : #(X.pos F a v) = finrank K F := by
  have e := (card_jumps (localSubspaceInFrame X F a v)).trans (finrank_pre _ (GeneralLinearGroup.map (ev v) a))
  rw [loc_eq, finrank_baseChange₂] at e
  rw [pos_eq]
  split_ifs with h
  · rw [card_sdiff_of_subset (jumps_subset _), e, if_pos h, card_range]; have := finrank_ann F; omega
  · rw [e, if_neg h]
end

variable {v : Pl K} {F F' : CoordSubspace K N} {a : GA K N} {F₁ : CoordSubspace K N₁} {F₂ : CoordSubspace K N₂} {a₁ : GA K N₁} {a₂ : GA K N₂}

theorem pos_mono (h : F ≤ F') (a v) : X.pos F a v ⊆ X.pos F' a v := fun i => by
  have key {G G' : CoordSubspace K N} (l : X.loc G v ≤ X.loc G' v) (j) : Jump (localSubspaceInFrame X G a v) j → Jump (localSubspaceInFrame X G' a v) j :=
    Exists.imp fun _ q => ⟨l q.1, q.2⟩
  simp only [mem_pos]
  refine Exists.imp fun l => ?_
  by_cases m : v ∈ X.P <;> simp only [m, not_true, not_false_iff, iff_true, iff_false]
  · exact mt (key (Submodule.span_mono (Set.image_mono (by simp only [if_pos m]; exact fun _ q x w => q x (h w)))) _)
  · exact key (Submodule.span_mono (Set.image_mono (by simp only [if_neg m]; exact h))) _

def sl (v : Pl K) (T : Finset ℕ) (i : ℕ) : ℤ := if v ∈ X.P then -lo T i else lo T i

variable (S) in
def Dom (n : ℕ) (I I' : Pos K) : Prop := ∀ v ∈ S, ∀ i ≤ n, sl X v (I v) i ≤ sl X v (I' v) i

variable {X}
theorem sl_inj : sl X v T i = sl X v T' i ↔ lo T i = lo T' i := by unfold sl; split_ifs <;> omega

theorem spec_iff : X.Spec S I I' ↔ ∀ v ∈ S, #(I v) = #(I' v) ∧ ∀ i, sl X v (I v) i ≤ sl X v (I' v) i := by
  have e (v T i) : X.cnt v T i = sl X v T i + if v ∈ X.P then (#T : ℤ) else 0 := by
    have a : lo T i = #{j ∈ T | j < i} := by rw [lo]; congr 1; ext; simp
    have := card_filter_add_card_filter_not (s := T) (· < i)
    by_cases h : v ∈ X.P <;> simp only [Side.cnt, sl, h, not_true, not_false_iff, iff_true, iff_false, if_true, if_false] <;> omega
  refine forall₂_congr fun v _ => and_congr_right fun c => forall_congr' fun i => ?_
  rw [← Int.ofNat_le, e, e, c, add_le_add_iff_right]

theorem spec_trans (h : X.Spec S I I') (h' : X.Spec S I' I'') : X.Spec S I I'' := fun v m =>
  ⟨(h v m).1.trans (h' v m).1, fun i => ((h v m).2 i).trans ((h' v m).2 i)⟩
theorem std_type (s : IsStd S I T) : X.HasType S I T := fun v m => by simp [s v m]
theorem std_of_spec (t : X.HasType S I T) (h : X.Spec S I I') (s : IsStd S I' T) : IsStd S I T := fun v m =>
  lo_ext fun i => sl_inj.1 (le_antisymm (s v m ▸ (spec_iff.1 h v m).2 i) ((spec_iff.1 t v m).2 i))

theorem eventually_spec (fin : S.Finite) (F : CoordSubspace K N) (a) : ∀ᶠ a' in 𝓝 a, X.Spec S (X.pos F a') (X.pos F a) := by
  simp only [spec_iff, card_pos, true_and]
  refine fin.eventually_all.2 fun v _ => ?_
  have c : Continuous fun a : GA K N => a.val.map (ev v) := Units.continuous_val.matrix_map (ArtinSoluble.Z.K.Ad.continuous_ev v)
  filter_upwards [(range N).eventually_all.2 fun i _ => (c.tendsto a).eventually (eventually_le (X.loc F v) (stp N _ i) _)] with a' h i
  rcases le_or_gt N i with l | l
  · exact (sl_inj.2 (by simp only [lo_of_subset (pos_subset ..) l, card_pos])).le
  have : lo (jumps (localSubspaceInFrame X F a' v)) i ≤ lo (jumps (localSubspaceInFrame X F a v)) i := by simp only [lo_jumps]; exact h i (mem_range.2 l)
  have := lo_compl (jumps_subset (localSubspaceInFrame X F a v)) i
  have := lo_compl (jumps_subset (localSubspaceInFrame X F a' v)) i
  simp only [sl, pos_eq]; split_ifs <;> omega

theorem subset_of_jump (l₁ : n ≤ N₁) (l₂ : n ≤ N₂)
    (H : ∀ i < n, ∀ h₁ h₂, Jump (localSubspaceInFrame X F₁ a₁ v) ⟨i, h₁⟩ → Jump (localSubspaceInFrame X F₂ a₂ v) ⟨i, h₂⟩) :
    if v ∈ X.P then X.pos F₂ a₂ v ∩ range n ⊆ X.pos F₁ a₁ v ∩ range n else X.pos F₁ a₁ v ∩ range n ⊆ X.pos F₂ a₂ v ∩ range n := by
  split_ifs with m <;> intro i <;> simp only [mem_inter, mem_range, mem_pos, m, not_true, not_false_iff, iff_true, iff_false] <;>
    rintro ⟨⟨_, j⟩, l⟩
  exacts [⟨⟨by omega, mt (H i l _ _) j⟩, l⟩, ⟨⟨by omega, H i l _ _ j⟩, l⟩]

theorem dom_of_jump (l₁ : n ≤ N₁) (l₂ : n ≤ N₂)
    (H : ∀ v ∈ S, ∀ i < n, ∀ h₁ h₂, Jump (localSubspaceInFrame X F₁ a₁ v) ⟨i, h₁⟩ → Jump (localSubspaceInFrame X F₂ a₂ v) ⟨i, h₂⟩) :
    Dom X S n (X.pos F₁ a₁) (X.pos F₂ a₂) := fun v m i l => by
  have := subset_of_jump (l.trans l₁) (l.trans l₂) fun j q => H v m j (q.trans_le l)
  unfold sl lo
  split_ifs at this ⊢ <;> have := card_le_card this <;> omega

theorem eq_of_jump {a'} (e : finrank K F = finrank K F') (H : ∀ i, Jump (localSubspaceInFrame X F a v) i → Jump (localSubspaceInFrame X F' a' v) i) :
    X.pos F a v = X.pos F' a' v := by
  have := subset_of_jump le_rfl le_rfl fun i h _ _ => H ⟨i, h⟩
  simp only [inter_eq_left.2 (pos_subset ..)] at this
  split_ifs at this <;> rw [eq_of_subset_of_card_le this (by simp [card_pos, e])]

theorem end_all (b E) : endType n b ∈ (step n 𝓘 E).all := by cases b <;> simp [step, endType]
theorem mem_endType {b} : n ∈ endType n b ↔ b = false := by cases b <;> simp [endType]
theorem end_std (pr : IsProper n 𝓘) {b E} : endType n b ∈ (step n 𝓘 E).std ↔ b ∈ E := by
  refine ⟨?_, fun m => .inr ⟨b, m, rfl⟩⟩
  rintro (m | ⟨c, m, e⟩)
  · cases b <;> simp [endType, pr.1, pr.2] at m
  · have := congrArg (n ∈ ·) e
    cases b <;> cases c <;> simp [mem_endType] at this <;> exact m

theorem eq_or_insert (s : T ⊆ range (n + 1)) : T = T ∩ range n ∨ T = insert n (T ∩ range n) := by
  rw [← inter_eq_left, range_add_one] at s
  by_cases m : n ∈ T
  · exact .inr (s.symm.trans (inter_insert_of_mem m))
  · exact .inl (s.symm.trans (inter_insert_of_notMem m))

def IsAllowedType (N : ℕ) (𝓘 : Types) (T : Finset ℕ) (s : Prop) : Prop := T = ∅ ∨ T = range N ∨ T ∈ 𝓘.all ∧ (s → T ∈ 𝓘.std)

variable {s s' : Prop}
theorem IsAllowedType.mono (h : IsAllowedType N 𝓘 T s) (i : s' → s) : IsAllowedType N 𝓘 T s' := by unfold IsAllowedType at *; tauto
theorem IsAllowedType.down {E} (h : IsAllowedType (n + 1) (step n 𝓘 E) T s) : IsAllowedType n 𝓘 (T ∩ range n) s := by
  rcases h with rfl | rfl | ⟨h | h | h, i⟩
  · simp [IsAllowedType]
  · simp [IsAllowedType]
  · by_cases m : T ∈ endType n '' E
    · obtain ⟨b, -, rfl⟩ := m; cases b <;> simp [IsAllowedType, endType]
    · exact .inr (.inr ⟨h, fun q => (i q).resolve_right m⟩)
  · exact .inl h
  · exact .inr (.inl h)
theorem IsAllowedType.up (h : IsAllowedType n 𝓘 (T ∩ range n) s) (l : T ⊆ range (n + 1)) : IsAllowedType (n + 1) (step n 𝓘 .univ) T s := by
  have e (b) : IsAllowedType (n + 1) (step n 𝓘 .univ) (endType n b) s := .inr (.inr ⟨end_all .., fun _ => .inr ⟨b, trivial, rfl⟩⟩)
  have c := eq_or_insert l
  rcases h with h | h | h
  · rw [h] at c; rcases c with rfl | rfl; exacts [.inl rfl, e false]
  · rw [h] at c; rcases c with rfl | rfl; exacts [e true, .inr (.inl range_add_one.symm)]
  · exact .inr (.inr ⟨.inl h.1, fun q => .inl (h.2 q)⟩)

variable [Fact p.Prime] (h : IsLev p S)
include h

variable (X) in
theorem sides : ∃ u ∈ S, ∃ w ∈ S, u ∈ X.P ∧ w ∉ X.P := by
  obtain ⟨⟨u, a⟩, l⟩ := X.nonempty
  obtain ⟨w, m, c⟩ := Set.exists_of_ssubset l
  exact ⟨u, h.wild (l.1 a), w, h.wild m, a, c⟩

theorem squeeze (H : ∀ v ∈ S, sl X v (I v) i ≤ sl X v (I' v) i) :
    (∃ u ∈ S, u ∈ X.P ∧ lo (I' u) i ≤ lo (I u) i) ∧ ∃ w ∈ S, w ∉ X.P ∧ lo (I w) i ≤ lo (I' w) i :=
  let ⟨u, a, w, c, x, y⟩ := sides X h
  ⟨⟨u, a, x, by simpa [sl, x] using H u a⟩, w, c, y, by simpa [sl, y] using H w c⟩

theorem type_unique (s : IsStd S I T) (t : X.HasType S I T') : T' = T := lo_ext fun i => by
  obtain ⟨⟨u, a, -, x⟩, w, c, -, y⟩ := squeeze h fun v m => (spec_iff.1 t v m).2 i
  rw [s u a] at x; rw [s w c] at y; exact y.antisymm x

theorem type_subset (t : X.HasType S (X.pos F a) T) : T ⊆ range N ∧ #T = finrank K F := by
  obtain ⟨⟨u, m, -, x⟩, -⟩ := squeeze h fun v m => (spec_iff.1 t v m).2 N
  rw [lo_of_subset (pos_subset ..) le_rfl, ← (t u m).1] at x
  exact ⟨inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left x), (t u m).1.trans (card_pos ..)⟩

theorem allows_iff : X.Allows (X.allow S 𝓘) F a ↔ ∃ T, X.HasType S (X.pos F a) T ∧ IsAllowedType N 𝓘 T (IsStd S (X.pos F a) T) := by
  constructor
  · rintro (rfl | rfl | ⟨⟨T, m, t⟩, i⟩)
    · exact ⟨_, std_type fun v _ => card_eq_zero.1 (by rw [card_pos, finrank_bot]), .inl rfl⟩
    · exact ⟨_, std_type fun v _ => eq_of_subset_of_card_le (pos_subset ..) (by simp [card_pos]), .inr (.inl rfl)⟩
    · exact ⟨T, t, .inr (.inr ⟨m, i T⟩)⟩
  · rintro ⟨T, t, rfl | rfl | ⟨m, i⟩⟩
    · exact .inl (Submodule.finrank_eq_zero.1 (type_subset h t).2.symm)
    · exact .inr (.inl (Submodule.eq_top_of_finrank_eq (by simp [← (type_subset h t).2])))
    · exact .inr (.inr ⟨⟨T, m, t⟩, fun T' s => by obtain rfl := type_unique h s t; exact i s⟩)

theorem Dom.type (d : Dom X S n (X.pos F₁ a₁) (X.pos F₂ a₂)) (l₁ : N₁ ≤ n + 1) (l₂ : N₂ ≤ n + 1) (t : X.HasType S (X.pos F₁ a₁) T) :
    ∃ T', X.HasType S (X.pos F₂ a₂) T' ∧ T' ∩ range n = T ∩ range n ∧ (IsStd S (X.pos F₂ a₂) T' → IsStd S (X.pos F₁ a₁) T) := by
  have t' (v) (m : v ∈ S) := (spec_iff.1 t v m).2
  obtain ⟨T', sub, c, e⟩ : ∃ T' ⊆ range (n + 1), #T' = finrank K F₂ ∧ T' ∩ range n = T ∩ range n := by
    obtain ⟨⟨u, -, -, x⟩, w, -, -, y⟩ := squeeze h fun v m => (t' v m n).trans (d v m n le_rfl)
    have x' := lo_succ (X.pos F₂ a₂ u) n
    have y' := lo_succ (X.pos F₂ a₂ w) n
    rw [lo_of_subset (pos_subset ..) l₂, card_pos] at x' y'
    obtain q | q : lo T n = finrank K F₂ ∨ lo T n + 1 = finrank K F₂ := by split_ifs at x' <;> omega
    · exact ⟨T ∩ range n, inter_subset_right.trans (by simp), q, by simp⟩
    · exact ⟨insert n (T ∩ range n), insert_subset (by simp) (inter_subset_right.trans (by simp)), by simpa [lo] using q, by simp⟩
  refine ⟨T', spec_iff.2 fun v m => ⟨by rw [c, card_pos], fun i => ?_⟩, e, fun s v m => lo_ext fun i => ?_⟩ <;>
    rcases le_or_gt i n with l | l
  · exact (sl_inj.2 (lo_congr e l)).trans_le ((t' v m i).trans (d v m i l))
  · exact (sl_inj.2 (by rw [lo_of_subset sub l, lo_of_subset (pos_subset ..) (l₂.trans l), c, card_pos])).le
  · exact sl_inj.1 (le_antisymm ((d v m i l).trans_eq (sl_inj.2 (s v m ▸ lo_congr e l))) (t' v m i))
  · rw [lo_of_subset (pos_subset ..) (l₁.trans l), lo_of_subset (type_subset h t).1 (l₁.trans l), ← (t v m).1]

theorem Dom.allows {𝓙} (d : Dom X S n (X.pos F₁ a₁) (X.pos F₂ a₂)) (l₁ : N₁ ≤ n + 1) (l₂ : N₂ ≤ n + 1)
    (H : ∀ T ⊆ range N₁, ∀ T' ⊆ range N₂, T' ∩ range n = T ∩ range n → ∀ s, IsAllowedType N₁ 𝓘 T s → IsAllowedType N₂ 𝓙 T' s)
    (al : X.Allows (X.allow S 𝓘) F₁ a₁) : X.Allows (X.allow S 𝓙) F₂ a₂ :=
  let ⟨T, t, a⟩ := (allows_iff h).1 al
  let ⟨T', t', e, i⟩ := d.type h l₁ l₂ t
  (allows_iff h).2 ⟨T', t', H T (type_subset h t).1 T' (type_subset h t').1 e _ (a.mono i)⟩

variable {G : CoordSubspace K (N + 1)} {g : GA K (N + 1)}
theorem Dom.down {E} (d : Dom X S N (X.pos G g) (X.pos F a)) : X.Allows (X.allow S (step N 𝓘 E)) G g → X.Allows (X.allow S 𝓘) F a :=
  d.allows h le_rfl N.le_succ fun _ _ _ l e _ a => by rw [← inter_eq_left.2 l, e]; exact a.down
theorem Dom.up (d : Dom X S N (X.pos F a) (X.pos G g)) : X.Allows (X.allow S 𝓘) F a → X.Allows (X.allow S (step N 𝓘 .univ)) G g :=
  d.allows h N.le_succ le_rfl fun _ l _ l' e _ a => .up (by rwa [e, inter_eq_left.2 l]) l'

end ArtinAllFields.Cx.EndAndLeviPositions
