import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.FrameRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Sites

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Words
open Line (IsGeneric)
open scoped Pointwise ENNReal NNReal

variable {K Φ R N : Type} [OpField K] [OpField Φ] [Consts K Φ] [Ring R] [AddCommGroup N] [Module R N] {Λ : Degrees K Φ} {A A' B B' : Subring Φ} {S S' : Set Site} {Ξ Ξ' : Set Φ}

section
variable {G : Gauge R} {φ : Φ →+* Module.End R N} {Y Z : Submodule R N}

theorem word_central {x} (c : ∀ a, Commute a x) (l : Z ≤ Y.comap (φ x)) : word G φ A Z ≤ (word G φ A Y).comap (φ x) :=
  closure_le_comap (G.eq_zero (Submodule.map_le_iff_le_comap.2 (times_le.2 fun a m v i => Submodule.mem_comap.2 <|
    mem_of_eq_of_mem congr($(((c a).map φ).eq.symm) v) (mem_times m (l i)))))

theorem word_eq (le : B ≤ B') (ge : B' ≤ B ⊔ .closure Ξ) (c : ∀ x ∈ Ξ, (∀ a, Commute a x) ∧ x ∈ subspaceStabilizer₂ φ Z) : word G φ B' Z = word G φ B Z :=
  (word_le (G.closed_closure _) le_word fun _ m => sup_le (c := subspaceStabilizer₂ φ (word G φ B Z)) (fun _ m _ => mem_word m)
    (Subring.closure_le.2 fun x m => word_central (c x m).1 (c x m).2) (ge m)).antisymm (word_mono le le_rfl)

theorem word_le_times (l : (B : Set Φ) ⊆ AddSubgroup.closure ((A : Set Φ) * Ξ)) : word G φ B Z ≤ word G φ A (times φ Ξ Z) := G.closure_mono <| times_le.2 fun _ m v i => by
  replace m := l m
  induction m using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨x, a, y, b, rfl⟩ := m; rw [map_mul]; exact mem_times a (mem_times b i)
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | neg _ _ a => simpa using a

variable [Serves K Φ]

theorem word_sup_le (h : Λ.IsRing S B) (k : Λ.IsRing S' B') (d : Disjoint S S') (full : IsFull K φ ∅ Z) (fin : G (word G φ (B ⊔ B') Z) ⊥ ≠ ∞) :
    word G φ (B ⊔ B') Z ≤ word G φ B' (word G φ B Z) := by
  have first := ne_top_of_le_ne_top fin (G.mono_left (word_mono le_sup_left le_rfl))
  refine word_le (G.closed_closure _) (le_word.trans le_word) fun _ m => sup_le (c := subspaceStabilizer₂ φ (word G φ B' (word G φ B Z))) (fun x m => ?_) (fun _ m _ => mem_word m) m
  refine k.natural_off ((h.lies m).mono (union_subset d.subset_compl_right (disjoint_halves.mono_right k.subset).subset_compl_right)) h.countable h.subset (fun a l => ?_)
    (ne_top_of_le_ne_top fin (G.mono_left (word_le (G.closed_closure _) (word_mono le_sup_left le_rfl) fun _ m _ => mem_word (le_sup_right (a := B) m)))) fun _ => mem_word m
  exact h.natural_off (lies_emb l) countable_empty (empty_subset _) full first (full a (by simpa using Nominal.lies a))

theorem word_rings_le {S : ℕ → Set Site} {A B : ℕ → Subring Φ} (h : ∀ s : Finset ℕ, Λ.IsRing (s.sup S) (s.sup B)) (d : Pairwise (Function.onFun Disjoint S))
    (l : ∀ m, (B m : Set Φ) ⊆ AddSubgroup.closure ((A m : Set Φ) * Ξ)) (c : ∀ x ∈ Ξ, ∀ a, Commute a x) (full : IsFull K φ ∅ Z) (fin : ∀ s : Finset ℕ, G (word G φ (s.sup B) Z) ⊥ ≠ ∞)
    (s : Finset ℕ) : word G φ (s.sup B) Z ≤ word G φ (s.sup A) (times φ (Ξ ^ s.card) Z) := by
  induction s using Finset.cons_induction with
  | empty => exact word_mono le_rfl (le_times rfl)
  | cons m s new ih =>
  have fin := fin (.cons m s new)
  rw [Finset.sup_cons, sup_comm] at fin ⊢
  refine (word_sup_le (h s) (S' := S m) (by simpa using h {m}) (Finset.disjoint_sup_left.2 fun _ i => d (ne_of_mem_of_not_mem i new)) full fin).trans ((word_le_times (l m)).trans ?_)
  rw [Finset.sup_cons, Finset.card_cons, pow_succ']
  exact word_le (G.closed_closure _) (times_le.2 fun x i => (ih.trans (word_mono le_sup_right le_rfl)).trans
    (word_central (c x i) (times_le.1 (times_times fun _ a _ b => mul_mem_mul a b) x i))) fun _ i _ => mem_word (le_sup_left (a := A m) i)

end

variable {P : Lat Λ} {η δ : ℝ≥0} {Z : Submodule P.V.R P.N}

variable (P B η) in
structure Fills : Prop where
  row ⦃Z : Submodule P.V.R P.N⦄ : P.Between Z → length P.V (P.span B (P.row 0 ⊓ Z)) (P.row 0 ⊓ Z) ≤ η
  pure : length P.V (P.hi ⊓ P.span B P.lo) P.lo ≤ η

theorem Fills.mono (h : Fills B P η) (l : A ≤ B) (k : η ≤ δ) : Fills A P δ :=
  ⟨fun _ z => (Gauge.mono_left _ (word_mono l le_rfl)).trans ((h.row z).trans (mod_cast k)),
    (Gauge.mono_left _ (inf_le_inf_left _ (word_mono l le_rfl))).trans (h.pure.trans (mod_cast k))⟩

theorem Fills.tight (h : Fills B P η) (same : ∀ ⦃Z⦄, P.Between Z → P.span B' Z = P.span B Z) : P.Tight B' η := by
  refine ⟨η.2, by simpa [same P.between_lo] using h.pure, fun Z z => le_trans ?_ ((h.row z).trans_eq (by simp))⟩
  have zero := P.span_sup B (P.row 0 ⊓ Z) P.lo
  rw [← P.span_eq_of_null (sup_le inf_le_right z.lo) z.null] at zero
  grw [same z, same P.between_lo, Gauge.triangle _ _ (P.span B (P.row 0 ⊓ Z) ⊔ P.span B P.lo), zero, zero_add, Gauge.sup_sup, Gauge.self, add_zero]
  exact Gauge.anti_right _ inf_le_right

theorem Fills.generic [Serves K Φ] (h : Fills B P η) (same : ∀ ⦃Z⦄, P.Between Z → P.span B' Z = P.span B Z) (le : B ≤ B') (t : Λ.IsTame B') {x} (m : x ∈ B) :
    IsGeneric P.φ (P.pair t) P.base.space.len (3 * η) x := by
  have full : IsFull K P.φ ∅ (P.row 0) := fun a _ _ => P.keeps (Λ.const 0 a)
  have a := h.row P.between_hi
  rw [inf_eq_left.2 (P.row_le 0)] at a
  let Y := P.span B (P.row 0); let L := P.span B P.lo
  have := full.abs_rank_le (Y := Y) (Y' := Y ⊓ L) (x := x) (P.finite 0) (P.between_lo.isFull 0) inf_le_left le_word (inf_le_inf le_word le_word) inf_le_left
    (ne_top_of_le_ne_top (P.span_ne t le_rfl) (Gauge.mono_left _ (word_mono le le_rfl))) (fun _ => mem_word m) fun _ k => ⟨mem_word m k.1, mem_word m k.2⟩
  refine le_of_eq_of_le ?_ (this.trans ((add_le_add (ENNReal.toReal_le_coe_of_le_coe a) (ENNReal.toReal_le_coe_of_le_coe (b := η + η) ?_)).trans_eq (by push_cast; ring)))
  · have eq : length _ ((P.span B P.hi).map (P.φ x)) L = length _ (Y.map (P.φ x)) (Y ⊓ L) := by
      have y : Y.map (P.φ x) ≤ Y := Submodule.map_le_iff_le_comap.2 fun _ => mem_word m
      rw [Gauge.inf_right, Gauge.eq_zero _ y, inf_eq_left.2 y, zero_add, Gauge.map_left, Gauge.map_left]
      refine le_antisymm ?_ (Gauge.mono_left _ (word_mono le_rfl (P.row_le 0)))
      grw [Gauge.triangle _ _ (Y ⊔ L), P.span_hi, P.span_sup, zero_add, Gauge.sup_le_add, Gauge.eq_zero (X := L) _ fun _ => mem_word m, add_zero]
    have len : length _ P.hi P.lo = length _ (P.row 0) (P.row 0 ⊓ P.lo) := by rw [P.length_hi le_rfl, Gauge.self_inf]
    rw [(Line.sends_pair t P (le m)).rank_eq, Pair.len_eq]
    simp only [Gauge.real, ← eq, ← len, Lat.pair, same P.between_hi, same P.between_lo]; rfl
  rw [ENNReal.coe_add]
  refine (Gauge.triangle _ _ (P.row 0 ⊓ L) _).trans (add_le_add ((Gauge.inf_inf ..).trans (by simpa using a)) ((Gauge.inf_le_add ..).trans ?_))
  rw [Gauge.eq_zero _ inf_le_left, zero_add]; exact (Gauge.mono_left _ (inf_le_inf_right _ (P.row_le 0))).trans h.pure

theorem length_unit (s : Φˣ) (Z) : length P.V (Submodule.map (P.φ s) Z) ⊥ = length P.V Z ⊥ := by
  rw [← Gauge.map_eq _ (f := P.φ s) ((Module.End.isUnit_iff _).1 (s.isUnit.map P.φ)).1 Z ⊥, Submodule.map_bot]

theorem length_row_inf (c) (Z : Submodule P.V.R P.N) : length P.V (P.row c ⊓ Z) ⊥ ≤ length P.V (P.row c) (P.row 0) + length P.V (P.row 0 ⊓ Z) ⊥ :=
  (Gauge.triangle _ _ (P.row 0 ⊓ Z) _).trans (add_le_add_left ((Gauge.inf_inf ..).trans (by simp)) _)

theorem fills_of {L : Set Φ} {e m ν : ℝ≥0} {c : ℕ} {s : Φˣ} (le : ∀ ⦃Z⦄ (n), P.Between Z → P.span B (P.row n ⊓ Z) ≤ P.span A (times P.φ Ξ (P.row n ⊓ Z)))
    (tame : ∀ Z, length P.V (times P.φ A Z) ⊥ ≤ (1 + e) * length P.V (times P.φ L Z) ⊥) (one : 1 ∈ L) (unit : 1 ∈ Ξ) (comm : ∀ a, Commute a s.1) (mem : ∀ x ∈ L, ∀ y ∈ Ξ, s * (x * y) ∈ Λ.sec c)
    (size : length P.V (P.row 0) ⊥ ≤ m) (narrow : length P.V (P.row c) (P.row 0) ≤ ν) (pure : length P.V (P.hi ⊓ P.span A P.lo) P.lo ≤ δ) :
    Fills B P (e * m + (1 + e) * ν + δ) := by
  have fin Z : length P.V (P.row 0 ⊓ Z) ⊥ ≠ ∞ := ne_top_of_le_ne_top (P.finite 0) (Gauge.mono_left _ inf_le_left)
  refine ⟨fun Z z => ENNReal.le_of_add_le_add_right (fin Z) ?_, ?_⟩
  · have into : (times P.φ L (times P.φ Ξ (P.row 0 ⊓ Z))).map (P.φ s) ≤ P.row c ⊓ Z :=
      Submodule.map_le_iff_le_comap.2 ((times_times fun _ a _ b => mul_mem_mul a b).trans (times_le.2 fun _ ⟨x, a, y, b, e⟩ v i => by simpa [← e] using z.sub.keeps (n := 0) (mem x a y b) i))
    push_cast
    grw [Gauge.add_of_le _ le_word bot_le, Gauge.mono_left _ (le 0 z), Lat.span, word, Gauge.closure_left, tame, ← length_unit s, Gauge.mono_left _ into, length_row_inf, narrow,
      ← size, ← Gauge.mono_left _ (inf_le_left (a := P.row 0) (b := Z)), ← le_self_add (b := (δ : ℝ≥0∞))]
    exact le_of_eq (by ring)
  have into : P.span B P.lo ≤ (P.span A P.lo).comap (P.φ s) := by
    refine (closure_le_comap (Y := P.span A P.lo) (Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (times_le.2 fun x a v i => ?_)))).trans
      (Submodule.comap_mono (Gauge.closed_closure _ _ (Gauge.closure_self _ _)))
    obtain ⟨n, k⟩ := (Submodule.mem_iSup_of_directed _ P.mono.directed_le).1 (P.le i)
    exact word_central comm (times_le.2 fun y b v i => by simpa using P.stable (mem 1 one y b) v i.2) (le n P.between_lo (mem_word a (le_word ⟨k, i⟩)))
  have part : length P.V (P.row 0 ⊓ P.span B P.lo) (P.row 0 ⊓ P.lo) ≤ ν + δ := ENNReal.le_of_add_le_add_right (fin P.lo) <| by
    have into : (P.row 0 ⊓ P.span B P.lo).map (P.φ s) ≤ P.row c ⊓ P.span A P.lo :=
      Submodule.map_le_iff_le_comap.2 fun v i => ⟨by simpa using P.keeps (mem 1 one 1 unit) i.1, into i.2⟩
    have rest : length P.V (P.row 0 ⊓ P.span A P.lo) (P.row 0 ⊓ P.lo) ≤ δ := (Gauge.inf_le_add ..).trans <| by
      rw [Gauge.eq_zero _ inf_le_left, zero_add]; exact (Gauge.mono_left _ (inf_le_inf_right _ (P.row_le 0))).trans pure
    grw [Gauge.add_of_le _ (inf_le_inf_left _ le_word) bot_le, ← length_unit s, Gauge.mono_left _ into, length_row_inf, narrow, Gauge.triangle _ (P.row 0 ⊓ P.span A P.lo) (P.row 0 ⊓ P.lo), rest, add_assoc]
  have null : length P.V (P.hi ⊓ P.span B P.lo) (P.row 0 ⊓ P.span B P.lo ⊔ P.lo) = 0 := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ le_word, sup_comm]; exact nonpos_iff_eq_zero.1 ((Gauge.inf_inf ..).trans (by simp [P.hi_null]))
  grw [Gauge.triangle _ _ (P.row 0 ⊓ P.span B P.lo ⊔ P.lo), null, zero_add, Gauge.sup_self, Gauge.anti_right _ (inf_le_right (a := P.row 0)), part]
  exact_mod_cast add_le_add_left (le_add_left (le_mul_of_one_le_left' le_self_add)) δ

end FormsAsCovers.Summit.Far.Wide
