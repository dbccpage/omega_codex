import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.Cut
variable {K : Type} [Field K] {N m i j k : ℕ} {F E : CoordSubspace K N} {v : FibreVertex₂ K N} {s t : List (FibreVertex₂ K N)}

def mid (m : ℕ) (F : CoordSubspace K N) (i : ℕ) (E : CoordSubspace K N) : Fib (par F) (FibreVertex₂ K N) :=
  ⟨fun γ v => γ.1 • v, (cut m F i).ok, fun s => ∃ x, Shares s x ∧ (x.2 = 0 ∨ x.2 = i ∨ x.2 = m) ∧ x ≠ (⊥, 0) ∧ x ≠ (F, i) ∧ x ≠ (⊤, m) ∧ x ≠ (E, i)⟩

def wall (m : ℕ) (F : CoordSubspace K N) (i : ℕ) (E : CoordSubspace K N) : Fib (par F) (FibreVertex₂ K N) :=
  ⟨fun γ v => γ.1 • v, fun s => (cut m F i).ok s ∧ Shares s (E, i), (mid m F i E).bd⟩

theorem valid_mid (e : E = ⊥ ∨ E = ⊤) : (mid m F i E).Valid where
  __ := valid_cut (m := m) (F := F) (i := i)
  bd_anti _ _ l := Exists.imp fun _ => And.imp_left (shares_anti l)
  bd_act γ s := by
    rintro ⟨⟨E', j⟩, h, k⟩; obtain ⟨E', rfl⟩ := (pre γ.1).surjective E'
    exact ⟨_, shares_smul.2 h, by rcases e with rfl | rfl <;> simpa [pre_eq] using k⟩

theorem valid_wall (e : E = ⊥ ∨ E = ⊤) : (wall m F i E).Valid where
  __ := valid_mid (m := m) (F := F) (i := i) e
  admissibleAnti₂ _ _ l := And.imp (valid_cut.admissibleAnti₂ l) (shares_anti l)
  admissibleAct γ s h := ⟨valid_cut.admissibleAct γ s h.1, shares_smul.2 (by rcases e with rfl | rfl <;> simpa using h.2)⟩

theorem triple (e : (E, i) ≠ (⊥, 0) ∧ (E, i) ≠ (F, i) ∧ (E, i) ≠ (⊤, m)) {f} (a : Relation.ReflTransGen (Near (mid m F i E)) id f)
    (b : ∀ s, Shares s (F, i) → (mid m F i E).bd (s.map f)) : Triple (wall m F i E) (mid m F i E) (cut m F i) where
  sub := ⟨fun _ _ => rfl, fun s _ o => by simpa only [List.map_id] using! o.1, fun s _ _ b => by rwa [List.map_id]⟩
  quo := ⟨fun _ _ => rfl, fun s _ o => by rwa [List.map_id], fun s _ _ b => by rw [List.map_id]; exact b.imp (by tauto)⟩
  inj _ := id
  surj _ := id
  zero _ o := ⟨_, o.2, by simp, e⟩
  ker s o := fun ⟨x, h, k⟩ => (ne_or_eq x (E, i)).imp (fun _ => ⟨x, h, by tauto⟩) (by rintro rfl; exact ⟨o, h⟩)
  acyclic := ⟨f, a, fun s o => b s o.2⟩

theorem cmp {i' j' : ℕ} (a : (F, i) ∈ v.fl) (b : (E, j) ∈ v.fl)
    (h : rk F ≤ rk E ∧ i ≤ j ∨ rk E ≤ rk F ∧ j ≤ i → rk F ≤ rk E ∧ i' ≤ j' ∨ rk E ≤ rk F ∧ j' ≤ i') : (F, i') ≤ (E, j') ∨ (E, j') ≤ (F, i') := by
  have t := v.chain.total a b
  have k {F E : CoordSubspace K N} (t : F ≤ E ∨ E ≤ F) : rk F ≤ rk E ↔ F ≤ E :=
    ⟨fun l => t.elim id fun t => (Submodule.eq_of_le_of_finrank_le t l).ge, Submodule.finrank_mono⟩
  have t' : F ≤ E ∨ E ≤ F := t.imp (·.1) (·.1)
  rw [k t', k t'.symm] at h; exact h t

theorem shares_le (n : s ≠ []) (a : Shares s (F, i)) (b : Shares s (E, j)) (l : i < j) : F ≤ E := by
  obtain ⟨v, m⟩ := List.exists_mem_of_ne_nil s n
  exact ((v.chain.total (a v m) (b v m)).resolve_right fun k => l.not_ge k.2).1

theorem sh₁ {G L L' : Type} [Preorder L] [Preorder L'] {s : List (Vx G L)} {x} (h : Shares s x) {y} {f : Vx G L → Vx G L'}
    (k : ∀ v, x ∈ v.fl → y ∈ (f v).fl) : Shares (s.map f) y := List.forall_mem_map.2 fun v m => k v (h v m)

theorem sh₂ {G L : Type} [Preorder L] {s : List (Vx G L)} {x} (h : Shares s x) {y} {f g : Vx G L → Vx G L}
    (k : ∀ v, x ∈ v.fl → y ∈ (f v).fl ∧ y ∈ (g v).fl) : Shares (s.map f ++ s.map g) y :=
  shares_append.2 ⟨sh₁ h fun v m => (k v m).1, sh₁ h fun v m => (k v m).2⟩

theorem ok₂ (h : (cut m F i).ok s) {f g : FibreVertex₂ K N → FibreVertex₂ K N}
    (k : ∀ E j, 0 < j ∧ j < m ∧ j ≠ i ∨ E = F ∧ j = i → ∀ v, (E, j) ∈ v.fl → (E, j) ∈ (f v).fl ∧ (E, j) ∈ (g v).fl) :
    (cut m F i).ok (s.map f ++ s.map g) := by
  have a := sh₂ h.2 (k F i (by simp))
  refine ⟨fun j lo hi => ?_, a⟩
  obtain rfl | e := eq_or_ne j i
  exacts [⟨F, a⟩, (h.1 j lo hi).imp fun E h => sh₂ h (k E j (.inl ⟨lo, hi, e⟩))]

def down (k : ℕ) (v : FibreVertex₂ K N) : FibreVertex₂ K N := ⟨v.g, {x | x ∈ v.fl ∧ (x.2 = 1 → k ≤ rk x.1) ∨ (x.1, 1) ∈ v.fl ∧ x.2 = 0 ∧ rk x.1 ≤ k}, by
  rintro ⟨F, i⟩ (⟨a, p⟩ | ⟨a, p⟩) ⟨E, j⟩ (⟨b, q⟩ | ⟨b, q⟩) - <;> exact cmp a b (by dsimp only at *; omega)⟩

def up (m k : ℕ) (v : FibreVertex₂ K N) : FibreVertex₂ K N := ⟨v.g, {x | x ∈ v.fl ∧ (x.2 = m → rk x.1 ≤ k) ∨ (x.1, m) ∈ v.fl ∧ x.2 = m + 1 ∧ k ≤ rk x.1}, by
  rintro ⟨F, i⟩ (⟨a, p⟩ | ⟨a, p⟩) ⟨E, j⟩ (⟨b, q⟩ | ⟨b, q⟩) - <;> exact cmp a b (by dsimp only at *; omega)⟩

def drop (v : FibreVertex₂ K N) : FibreVertex₂ K N := ⟨v.g, {x | (x.1, x.2 + 1) ∈ v.fl}, fun _ a _ b _ => cmp a b (by omega)⟩

def raise (v : FibreVertex₂ K N) : FibreVertex₂ K N := ⟨v.g, insert (⊥, 1) {x | (x.1, x.2 - 1) ∈ v.fl ∧ 1 ≤ x.2},
  .insert (fun _ ⟨a, _⟩ _ ⟨b, _⟩ _ => cmp a b (by omega)) fun _ a _ => .inl ⟨bot_le, a.2⟩⟩

def roof (m : ℕ) (v : FibreVertex₂ K N) : FibreVertex₂ K N := ⟨v.g, insert (⊤, m) {x | x ∈ v.fl ∧ x.2 ≤ m},
  .insert (v.chain.mono fun _ => And.left) fun _ a _ => .inr ⟨le_top, a.2⟩⟩

def floor (v : FibreVertex₂ K N) : FibreVertex₂ K N := ⟨v.g, insert (⊥, 0) v.fl, v.chain.insert fun _ _ _ => .inl ⟨bot_le, Nat.zero_le _⟩⟩

def toB (v : FibreVertex₂ K N) : SubspaceFlagVertex K N := ⟨v.g, {F | (F, 0) ∈ v.fl}, fun _ a _ b _ => (v.chain.total a b).imp (·.1) (·.1)⟩

def ofB (v : SubspaceFlagVertex K N) : FibreVertex₂ K N := floor <| roof 0 ⟨v.g, {x | x.1 ∈ v.fl ∧ x.2 = 0},
  fun _ ⟨a, _⟩ _ ⟨b, _⟩ _ => (v.chain.total a b).imp (⟨·, by omega⟩) (⟨·, by omega⟩)⟩

local macro "equivariant" : tactic => `(tactic| (intro γ v; refine Vx.ext rfl (Set.ext ?_); simp [mid, wall, cut, tits, fib, down, up, drop, raise, roof, floor, toB, ofB, mem_smul, mem_smul']))
local macro "labels" : tactic => `(tactic| (simp only [down, up, drop, raise, roof, floor, toB, ofB, id, comp, Set.mem_setOf_eq, Set.mem_insert_iff, Prod.mk.injEq] <;> grind))

theorem triple_lo (m0 : m ≠ 0) (hF : F ≠ ⊥) : Triple (wall (m + 1) F 1 ⊥) (mid (m + 1) F 1 ⊥) (cut (m + 1) F 1) := by
  have e (k) : ∀ (γ : par F) (v : FibreVertex₂ K N), down k (γ.1 • v) = γ.1 • down k v := by equivariant
  have a (k) (l : k ≤ rk F) : Relation.ReflTransGen (Near (mid (m + 1) F 1 ⊥)) id (down k) := by
    induction k with
    | zero => exact .single ⟨fun _ _ => rfl, e _, fun s _ o => ok₂ o (by labels), fun s _ _ ⟨x, h, p⟩ => ⟨x, sh₂ h (by labels), p⟩⟩
    | succ k ih =>
      refine (ih (by omega)).tail ⟨e _, e _, fun s _ o => ok₂ o (by labels), fun s _ _ ⟨(E, j), h, p⟩ => ?_⟩
      by_cases c : j = 1 ∧ rk E ≤ k
      exacts [⟨(E, 0), sh₂ h (by labels), by grind⟩, ⟨_, sh₂ h (by labels), p⟩]
  exact triple (by grind) (a _ le_rfl) fun s h => ⟨(F, 0), sh₁ h (by labels), by grind⟩

theorem triple_hi (hF : F ≠ ⊤) : Triple (wall (m + 1) F m ⊤) (mid (m + 1) F m ⊤) (cut (m + 1) F m) := by
  have e (k) : ∀ (γ : par F) (v : FibreVertex₂ K N), up m k (γ.1 • v) = γ.1 • up m k v := by equivariant
  have le := rk_le (K := K) (N := N)
  have a (k) (u : k ≤ N) (l : rk F ≤ k) : Relation.ReflTransGen (Near (mid (m + 1) F m ⊤)) id (up m k) := by
    induction u using Nat.decreasingInduction with
    | self => exact .single ⟨fun _ _ => rfl, e _, fun s _ o => ok₂ o (by labels), fun s _ _ ⟨x, h, p⟩ => ⟨x, sh₂ h (by labels), p⟩⟩
    | of_succ k _ ih =>
      refine (ih (by omega)).tail ⟨e _, e _, fun s _ o => ok₂ o (by labels), fun s _ _ ⟨(E, j), h, p⟩ => ?_⟩
      by_cases c : j = m ∧ k < rk E
      exacts [⟨(E, m + 1), sh₂ h (by labels), by grind⟩, ⟨_, sh₂ h (by labels), p⟩]
  exact triple (by grind [top_le_iff, bot_le (a := F)]) (a _ (le F) le_rfl) fun s h => ⟨(F, m + 1), sh₁ h (by labels), by grind⟩

theorem wall_bd (lo : 0 < i) (hi : i < m) (t) : (fib K N m).bd t → (wall m F i E).bd t := by
  rintro ⟨E, ⟨a, h⟩ | ⟨a, h⟩⟩ <;> exact ⟨_, h, by grind⟩

theorem wall_side (lo : 0 < i) (hi : i < m) (ne : F ≠ E) (t) (o : (fib K N m).ok t) (b : ¬ (wall m F i E).bd t) :
    (cut m F i).ok t ∧ ¬ (cut m F i).bd t ↔ ¬ Shares t (E, i) := by
  rw [and_iff_right_of_imp (cut_admissible_of_not_boundary lo hi t o)]
  exact ⟨fun k h => k ⟨_, h, by grind⟩, fun k ⟨x, h, p⟩ => b ⟨x, h, by grind⟩⟩

theorem shares_drop : Shares (s.map drop) (E, j) ↔ Shares s (E, j + 1) := List.forall_mem_map

theorem collar_lo (m0 : m ≠ 0) (hF : F ≠ ⊥) : Collar (fib K N m) (fib K N (m + 1)) (cut m F 0) (wall (m + 1) F 1 ⊥) (mid (m + 1) F 1 ⊥) (cut (m + 1) F 1)
    (Shares · (⊥, 1)) drop := by
  have ok (s) (o : (fib K N (m + 1)).ok s) : (fib K N m).ok (s.map drop) := fun j _ _ => (o _ (by omega) (by omega)).imp fun _ => shares_drop.2
  have bd (s) (n : s ≠ []) (o : Shares s (⊥, 1)) (b : (wall (m + 1) F 1 ⊥).bd s) : ∃ E j, Shares s (E, j + 1) ∧ (j = 0 ∧ E ≠ ⊥ ∧ E ≠ F ∨ j = m ∧ E ≠ ⊤) := by
    obtain ⟨⟨E, _ | j⟩, h, p⟩ := b
    · simp [le_bot_iff.1 (shares_le n h o one_pos)] at p
    · exact ⟨E, j, h, by grind⟩
  refine ⟨triple_lo m0 hF, valid_mid (.inl rfl), valid_cut, ⟨valid_wall (.inl rfl), valid_cut,
    ⟨by equivariant, fun s _ o => ⟨ok s o.1.1, shares_drop.2 o.1.2⟩, fun s n o b => ?_⟩, raise,
    ⟨by equivariant, fun s _ o => ⟨⟨fun j _ _ => ?_, sh₁ o.2 (by labels)⟩, sh₁ o.2 (by labels)⟩,
      fun s _ _ ⟨(E, j), h, p⟩ => ⟨(E, j + 1), sh₁ h (by labels), by grind⟩⟩,
    ⟨fun _ _ => rfl, by equivariant, fun s _ o => ⟨ok₂ o.1 (by labels), sh₂ o.2 (by labels)⟩, fun s n o b => ?_⟩,
    ⟨fun _ _ => rfl, by equivariant, fun s _ o => ok₂ o (by labels), fun s _ _ ⟨(E, j), h, p⟩ => ⟨_, sh₂ h (by labels), p⟩⟩⟩,
    ⟨by unfold ab; equivariant, fun s _ => ok s, fun _ _ _ => id⟩, fun γ t => shares_smul.trans (by simp), fun _ _ l => shares_anti l, fun t o b => ?_,
    fun t _ o e k => ⟨⟨o, shares_drop.1 k.2⟩, e⟩, wall_bd one_pos (by omega), wall_side one_pos (by omega) hF⟩
  · obtain ⟨E, j, h, p⟩ := bd s n o.2 b; exact ⟨_, shares_drop.2 h, by grind⟩
  · by_cases e : j = 1
    exacts [⟨⊥, sh₁ o.2 (by labels)⟩, (o.1 (j - 1) (by omega) (by omega)).imp fun E h => sh₁ h (by labels)]
  · obtain ⟨E, j, h, p⟩ := bd s n o.2 b; exact ⟨(E, j + 1), sh₂ h (by labels), by grind⟩
  · obtain ⟨E, h⟩ := o 1 one_pos (by omega)
    obtain rfl : E = ⊥ := by_contra fun k => b ⟨E, .inl ⟨k, shares_drop.2 h⟩⟩
    have n : t ≠ [] := by rintro rfl; exact b ⟨F, .inl ⟨hF, nofun⟩⟩
    refine ⟨h, ?_⟩; rintro ⟨E, ⟨a, k⟩ | ⟨a, k⟩⟩
    exacts [a (le_bot_iff.1 (shares_le n k h one_pos)), b ⟨E, .inr ⟨a, shares_drop.2 k⟩⟩]

theorem collar_hi (m0 : m ≠ 0) (hF : F ≠ ⊤) : Collar (fib K N m) (fib K N (m + 1)) (cut m F m) (wall (m + 1) F m ⊤) (mid (m + 1) F m ⊤) (cut (m + 1) F m)
    (Shares · (⊤, m)) id := by
  have ok (s) (o : (fib K N (m + 1)).ok s) : (fib K N m).ok (s.map id) := fun j a _ => by simpa using o j a (by omega)
  have bd (s) (n : s ≠ []) (o : Shares s (⊤, m)) (b : (wall (m + 1) F m ⊤).bd s) : (cut m F m).bd s := by
    obtain ⟨⟨E, j⟩, h, p⟩ := b
    have := fun l => top_le_iff.1 (shares_le n o h l)
    exact ⟨_, h, by grind⟩
  refine ⟨triple_hi hF, valid_mid (.inr rfl), valid_cut, ⟨valid_wall (.inr rfl), valid_cut,
    ⟨fun _ _ => rfl, fun s _ o => ⟨ok s o.1.1, sh₁ o.1.2 fun _ => id⟩, fun s n o b => by simpa using bd s n o.2 b⟩, roof m,
    ⟨by equivariant, fun s _ o => ⟨⟨fun j a _ => ?_, sh₁ o.2 (by labels)⟩, sh₁ o.2 (by labels)⟩,
      fun s _ _ ⟨(E, j), h, p⟩ => ⟨(E, j), sh₁ h (by labels), by grind⟩⟩,
    ⟨fun _ _ => rfl, by equivariant, fun s _ o => ⟨ok₂ o.1 (by labels), sh₂ o.2 (by labels)⟩, fun s n o b => ?_⟩,
    ⟨fun _ _ => rfl, by equivariant, fun s _ o => ok₂ o (by labels), fun s _ _ ⟨(E, j), h, p⟩ => ⟨_, sh₂ h (by labels), p⟩⟩⟩,
    ⟨fun _ _ => rfl, fun s _ => ok s, fun _ _ _ => id⟩, fun γ t => shares_smul.trans (by simp), fun _ _ l => shares_anti l, fun t o b => ?_,
    fun t _ o e k => ⟨⟨o, by simpa using k.2⟩, e⟩, wall_bd (by omega) (by omega), wall_side (by omega) (by omega) hF⟩
  · by_cases e : j = m
    exacts [⟨⊤, sh₁ o.2 (by labels)⟩, (o.1 j a (by omega)).imp fun E h => sh₁ h (by labels)]
  · obtain ⟨⟨E, j⟩, h, p⟩ := bd s n o.2 b; exact ⟨(E, j), sh₂ h (by labels), by grind⟩
  · rw [List.map_id] at b
    obtain ⟨E, h⟩ := o m (by omega) (by omega)
    obtain rfl : E = ⊤ := by_contra fun k => b ⟨E, .inr ⟨k, h⟩⟩
    have n : t ≠ [] := by rintro rfl; exact b ⟨F, .inr ⟨hF, nofun⟩⟩
    refine ⟨h, ?_⟩; rintro ⟨E, k | ⟨a, k⟩⟩
    exacts [b ⟨E, .inl k⟩, a (top_le_iff.1 (shares_le n h k (by omega)))]

theorem face_cut (m0 : m ≠ 0) (e : i = 0 ∧ F ≠ ⊥ ∨ i = m ∧ F ≠ ⊤) : Face (fib K N m) (cut m F i) := by
  refine ⟨piece_cut, fun t b => and_congr_right' ⟨fun h => ⟨F, by grind⟩, ?_⟩, ?_⟩
  · rintro ⟨E, ⟨a, h⟩ | ⟨a, h⟩⟩ <;> exact by_contra fun k => b ⟨_, h, by grind⟩
  · rcases e with ⟨e, h⟩ | ⟨e, h⟩ <;> have := nontrivial_of_ne _ _ h <;> have := bot_ne_top (α := CoordSubspace K N)
    exacts [⟨(⊥, m), nofun, by grind⟩, ⟨(⊤, 0), nofun, by grind⟩]

@[simps] def parEquiv (e : F = ⊥ ∨ F = ⊤) : par F ≃* GeneralLinearOver K N :=
  ⟨⟨(·.1), fun γ => ⟨γ, mem_par.2 (by rcases e with rfl | rfl <;> simp)⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

theorem fibre_one_admissible : (fib K N 1).ok s := fun _ _ _ => by omega

theorem equi_cut_one_top_tits : IsPairHomotopyEquiv (cut 1 (⊤ : CoordSubspace K N) 0) (tits K N) toB (parEquiv (.inr rfl)) := by
  have bd (s) (n : s ≠ []) (o : Shares s (⊤, 0)) (b : (cut 1 (⊤ : CoordSubspace K N) 0).bd s) : ∃ E, E ≠ ⊥ ∧ E ≠ ⊤ ∧ Shares s (E, 0) := by
    obtain ⟨⟨E, j⟩, h, p⟩ := b
    have := fun l => top_le_iff.1 (shares_le n o h l)
    exact ⟨E, by grind⟩
  exact ⟨valid_cut, valid_tits, ⟨by equivariant, fun _ _ _ => trivial, fun s n o b => (bd s n o.2 b).imp fun E ⟨a, b, h⟩ => ⟨a, b, sh₁ h fun _ => id⟩⟩, ofB,
    ⟨by equivariant, fun s _ _ => ⟨fibre_one_admissible, List.forall_mem_map.2 (by labels)⟩, fun s _ _ ⟨E, a, b, h⟩ => ⟨(E, 0), sh₁ h (by labels), by grind⟩⟩,
    ⟨fun _ _ => rfl, by equivariant, fun s _ o => ok₂ o (by labels),
      fun s n o b => (bd s n o.2 b).elim fun E ⟨a, b, h⟩ => ⟨(E, 0), sh₂ h (by labels), by grind⟩⟩,
    ⟨fun _ _ => rfl, by equivariant, fun _ _ => id, fun s _ _ ⟨E, a, b, h⟩ => ⟨E, a, b, sh₂ h (by labels)⟩⟩⟩

end ArtinAllFields.Ch.Cut
