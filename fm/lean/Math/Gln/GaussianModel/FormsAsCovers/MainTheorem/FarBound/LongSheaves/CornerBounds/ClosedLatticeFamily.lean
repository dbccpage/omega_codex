import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.ContractedLetters
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Lattice.BlockInjection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Words Wide
open Ser (C)
open Cone (var)
open scoped Pointwise ENNReal NNReal FormsAsCovers.Summit.Far.Cone

variable {K Φ : Type} [OpField K] [OpField Φ] [Consts K Φ] {Λ : Degrees K Φ} {A A' B 𝔠 : Subring Φ} {Ξ : Set Φ} {η δ m : ℝ≥0}

section
variable {P : Lat Λ}

theorem ker_le {f : Module.End P.V.R P.N} {Z} (low : P.lo ≤ Z) (keeps : Z ≤ Z.comap f) :
    length P.V (P.row 0 ⊓ Z.comap f) ⊥ ≤ length P.V P.hi (P.hi.map f ⊔ P.lo) + length P.V (P.row 0 ⊓ Z) ⊥ := by
  refine (Gauge.triangle _ _ (P.row 0 ⊓ Z) _).trans (add_le_add ((Gauge.anti_right _ (inf_le_inf_right _ inf_le_left)).trans ((Gauge.self_inf ..).trans_le
    ((Gauge.mono_left _ (inf_le_inf_right _ (P.row_le 0))).trans (ENNReal.le_of_add_le_add_right (a := length P.V P.hi (Z.comap f)) ?_ ?_)))) le_rfl)
  · exact ne_top_of_le_ne_top (P.finite 0) ((P.length_hi (low.trans keeps)).trans_le (Gauge.anti_right _ bot_le))
  rw [← Long.gauge_split _ P.hi keeps, ← Gauge.map_left]
  exact (Gauge.triangle ..).trans (add_le_add le_rfl (Long.gauge_trans _ (sup_le_sup_left low _)))

theorem fills_of_near {L : Set Φ} {e : ℝ≥0} {c : ℕ} {s : Φ} (le : ∀ ⦃Z⦄ (n), P.Between Z → P.span B (P.row n ⊓ Z) ≤ P.span A (times P.φ Ξ (P.row n ⊓ Z)))
    (tame : ∀ Z, length P.V (times P.φ A Z) ⊥ ≤ (1 + e) * length P.V (times P.φ L Z) ⊥) (one : 1 ∈ L) (unit : 1 ∈ Ξ) (comm : ∀ a, Commute a s) (mem : ∀ x ∈ L, ∀ y ∈ Ξ, s * (x * y) ∈ Λ.sec c)
    (size : length P.V (P.row 0) ⊥ ≤ m) (narrow : length P.V (times P.φ (L * Ξ) (P.row 0)) (P.row 0) ≤ η) (shift : length P.V P.hi (P.hi.map (P.φ s) ⊔ P.lo) ≤ η)
    (pure : length P.V (P.hi ⊓ P.span A P.lo) P.lo ≤ η) : Fills B P (e * m + (1 + e) * (η + η)) := by
  have fin Z : length P.V (P.row 0 ⊓ Z) ⊥ ≠ ∞ := P.small 0 Z
  have own : s ∈ Λ.sec c := by simpa using mem 1 one 1 unit
  refine ⟨fun Z z => ENNReal.le_of_add_le_add_right (fin Z) ?_, ?_⟩
  · have into : times P.φ L (times P.φ Ξ (P.row 0 ⊓ Z)) ≤ times P.φ (L * Ξ) (P.row 0) ⊓ Z.comap (P.φ s) := (times_times fun _ a _ b => mul_mem_mul a b).trans
      (times_le.2 fun _ k v i => ⟨mem_times k i.1, let ⟨x, a, y, b, e⟩ := k; by simpa [← e] using z.stable (mem x a y b) _ i.2⟩)
    replace into := (Gauge.mono_left (length P.V) into).trans ((Gauge.triangle ..).trans (add_le_add (b := (η : ℝ≥0∞)) ((Gauge.inf_inf ..).trans (by simpa)) (ker_le z.lo (z.stable own))))
    push_cast
    grw [Gauge.add_of_le _ le_word bot_le, Gauge.mono_left _ (le 0 z), Lat.span, word, Gauge.closure_left, tame, into, shift, ← size, ← Gauge.mono_left _ (inf_le_left (a := P.row 0) (b := Z))]
    exact le_of_eq (by ring)
  have into : P.span B P.lo ≤ (P.span A P.lo).comap (P.φ s) := by
    refine (closure_le_comap (Y := P.span A P.lo) (Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (times_le.2 fun x a v i => ?_)))).trans
      (Submodule.comap_mono (Gauge.closed_closure _ _ (Gauge.closure_self _ _)))
    obtain ⟨n, k⟩ := (Submodule.mem_iSup_of_directed _ P.mono.directed_le).1 (P.le i)
    exact word_central comm (times_le.2 fun y b v i => by simpa using P.stable (mem 1 one y b) v i.2) (le n P.between_lo (mem_word a (le_word ⟨k, i⟩)))
  have part : length P.V (P.row 0 ⊓ P.span B P.lo) (P.row 0 ⊓ P.lo) ≤ η + η := ENNReal.le_of_add_le_add_right (fin P.lo) <| by
    have rest : length P.V (P.row 0 ⊓ P.span A P.lo) (P.row 0 ⊓ P.lo) ≤ η := (Gauge.inf_le_add ..).trans <| by
      rw [Gauge.eq_zero _ inf_le_left, zero_add]; exact (Gauge.mono_left _ (inf_le_inf_right _ (P.row_le 0))).trans pure
    grw [Gauge.add_of_le _ (inf_le_inf_left _ le_word) bot_le, Gauge.mono_left _ (inf_le_inf_left _ into), ker_le (Z := P.span A P.lo) le_word (word_central comm (P.stable own)), shift,
      Gauge.triangle _ (P.row 0 ⊓ P.span A P.lo) (P.row 0 ⊓ P.lo), rest, add_assoc]
  grw [Long.gauge_inf _ (P.row 0) le_word, P.hi_null, zero_add, Gauge.anti_right _ (inf_le_right (a := P.row 0)), part]
  exact_mod_cast le_add_left (le_mul_of_one_le_left' le_self_add)

theorem fills_quot (h : Fills B P η) {Z} (z : P.Between Z) : Fills B z.quot (η + η) := by
  refine ⟨fun Y y => (h.row ⟨z.lo.trans y.lo, y.hi, y.stable⟩).trans (by simp), ?_⟩
  change length P.V (P.hi ⊓ P.span B Z) Z ≤ _
  rw [inf_comm, ENNReal.coe_add]
  exact (Long.gauge_inf _ (P.span B P.lo) z.hi).trans (add_le_add ((Gauge.anti_right _ (sup_comm ..).le).trans (((h.tight fun _ _ => rfl).coker z).trans_eq ENNReal.ofReal_coe_nnreal))
    ((Gauge.mono _ (inf_comm ..).le z.lo).trans h.pure))

def quotients (S : Set (Lat Λ)) : Set (Lat Λ) := {Q | ∃ P ∈ S, ∃ (Z : _) (z : P.Between Z), z.quot = Q}

theorem closed_quotients {S : Set (Lat Λ)} (move : ∀ P ∈ S, ∀ J, P.move J ∈ S) (ext : ∀ P ∈ S, ∀ E : Ext P.N P.V, E.lat ∈ S) : Lat.Closed (.principal (quotients S)) := by
  refine ⟨fun J => Filter.tendsto_principal_principal.2 ?_, fun p => ?_, fun p => ?_⟩ <;> rintro _ ⟨P, m, Z, z, rfl⟩
  · exact ⟨_, move P m J, Z, ⟨z.lo, z.hi, fun m => z.stable (Λ.copy _ m)⟩, rfl⟩
  · exact fun Y y => p ⟨P, m, Y, ⟨z.lo.trans y.lo, y.hi, y.stable⟩, rfl⟩
  exact fun E => p ⟨_, ext P m E, _, ⟨iSup_mono fun n => E.mono (P.small n Z) (inf_le_inf_left _ z.lo), (E.lat (P := z.quot)).le, (E.lat (P := z.quot)).stable⟩, rfl⟩

end

variable [Serves K Φ] [Algebra ℚ Φ] {Q : Set Site} (b : Blocks Q) {k u v w c : ℕ}

theorem exists_narrow (h : Cone.Extends Λ A A' 𝔠 v) : ∃ B ≤ A', A' ≤ B ⊔ .closure (𝔠 ∩ Submonoid.center Φ) ∧ ∀ o ∈ (Finset.range k).powerset.insertNone,
    ∀ ⦃V N⦄ [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R V) N] ⦃φ : Φ →+* Module.End V.R N⦄ ⦃Z⦄, IsFull K φ ∅ Z → (∀ o, length V (word (length V) φ (rings b A' o) Z) ⊥ ≠ ∞) →
      word (length V) φ (rings b B o) Z ≤ word (length V) φ (rings b A o) (times φ (Λ.sec ((k + 1) * v)) Z) := by
  obtain ⟨B, _, _, ring, const, le, ge, sub⟩ := h
  have mono {i j} (l : i ≤ j) : Λ.sec i ⊆ Λ.sec j := fun x m => by simpa [l] using Λ.mul m (Λ.const (j - i) 1)
  refine ⟨B, le, ge, fun o mem V N _ _ φ Z full fin => ?_⟩
  obtain _ | s := o
  · exact (word_le_times sub).trans (word_mono le_rfl (times_mono (inter_subset_left.trans (mono (Nat.le_mul_of_pos_left _ k.succ_pos))) le_rfl))
  obtain ⟨_, apart, each⟩ := exists_sites b ring const
  have pow (i) : (Λ.sec v ∩ Submonoid.center Φ) ^ i ⊆ Λ.sec (i * v) := by
    induction i with
    | zero => exact singleton_subset_iff.2 (by simpa using Λ.const _ 1)
    | succ i ih => rw [pow_succ, Nat.succ_mul]; exact mul_subset_iff.2 fun _ a _ b => Λ.mul (ih a) b.1
  refine (word_rings_le (A := copies b A) (Ξ := Λ.sec v ∩ Submonoid.center Φ) each apart (fun i => ?_) (fun _ m => Submonoid.mem_center_iff.1 m.2) full
    (fun u => ne_top_of_le_ne_top (fin u) (Gauge.mono_left _ (word_mono (rings_mono b le (some u)) le_rfl))) s).trans
    (word_mono le_rfl (times_mono ((pow _).trans (mono (Nat.mul_le_mul_right _ ((Finset.card_le_card (t := .range k) (by simpa using mem)).trans (by simp))))) le_rfl))
  rintro _ ⟨x, m, rfl⟩
  exact (AddSubgroup.closure_le (.comap (moveHom (Letters.onOdd b i)).toAddMonoidHom (.closure ((copies b A i : Set Φ) * (Λ.sec v ∩ Submonoid.center Φ))))).2
    (mul_subset_iff.2 fun x a y c => AddSubgroup.subset_closure ⟨_, ⟨x, a, rfl⟩, y, c, ((map_mul (moveHom _) x y).trans (congrArg _ (move_central c.2 _))).symm⟩) (sub m)

variable {Θ : Degrees K Φ} {𝓓 : Set Φ} {P : Lat (Cone.degrees (Cone.coarse Λ w) Θ)}

variable (A k u m η P) in
structure IsSlim : Prop where
  size : length P.V (P.row 0) ⊥ ≤ m
  narrow : length P.V (times P.φ (C '' Λ.sec u) (P.row 0)) (P.row 0) ≤ η
  shift : length P.V P.hi (P.hi.map (P.φ (var Φ)) ⊔ P.lo) ≤ η
  pure (J : Site ↪ Site) : ∀ o ∈ (Finset.range k).powerset.insertNone, length P.V (P.hi ⊓ (P.move J).span ((rings b A o).map C.toRingHom) P.lo) P.lo ≤ η

variable {b}

namespace IsSlim
variable (h : IsSlim A η m b k u P)
include h

omit [Serves K Φ] [Algebra ℚ Φ] in
theorem move (J) : IsSlim A η m b k u (P.move J) := by
  refine ⟨h.size, (Gauge.mono_left _ (times_le.2 ?_)).trans h.narrow,
    (congrArg (fun x => length P.V P.hi (P.hi.map (P.φ x) ⊔ P.lo)) (move_central (Submonoid.mem_center_iff.2 (Cone.var_comm · |>.symm)) J)).trans_le h.shift, fun I o m => le_of_eq_of_le ?_ (h.pure (I.trans J) o m)⟩
  · rintro _ ⟨x, m, rfl⟩ _ i
    exact mem_times (φ := P.φ) (L := C '' Λ.sec u) ⟨QuaternionForms.move J x, Λ.copy _ m, (Cone.moveHom_C J x).symm⟩ i
  exact congrArg (fun φ => length P.V (P.hi ⊓ word (length P.V) φ _ P.lo) P.lo) (RingHom.ext fun _ => congrArg P.φ (move_move ..))

omit [Serves K Φ] [Algebra ℚ Φ] in
theorem ext (E : Ext P.N P.V) : IsSlim A η m b k u E.lat := by
  have fin : Words.Small (times P.φ (C '' Λ.sec u) (P.row 0)) :=
    ne_top_of_le_ne_top (b := η + m) (by simp) ((Gauge.triangle ..).trans (add_le_add h.narrow h.size))
  refine ⟨(E.len (P.finite 0)).trans_le h.size, (Gauge.mono_left _ (times_le.2 fun _ m _ => E.mem (P.finite 0) fin fun _ => mem_times m)).trans
    ((E.length_sub fin (P.finite 0)).trans_le h.narrow), le_trans ?_ h.shift, fun J o m => le_of_eq_of_le ?_ (h.pure J o m)⟩
  · have small n := Words.Small.map (P.finite n) (P.φ (var Φ))
    rw [E.lat.length_hi le_sup_right, P.length_hi le_sup_right]
    refine le_of_eq (Eq.trans ?_ ((E.length_iSup (P.finite 0) fun n => (small n).sup (P.small n P.lo)).trans ?_))
    · simp only [E.sup (small _) (P.small _ _), E.map _ (P.finite _), iSup_sup_eq, ← Submodule.map_iSup]; rfl
    rw [iSup_sup_eq, ← Submodule.map_iSup, P.between_lo.iSup_eq]; rfl
  exact ((E.lat (P := P.move J)).loss_eq _).trans ((congrArg₂ _ (E.length_big (P := P.move J) (P.finite 0) (P.move J).between_lo)
    (E.length_span (P := P.move J) (P.finite 0) (P.move J).between_lo _)).trans ((P.move J).loss_eq _).symm)

variable {o : Option (Finset ℕ)} (mem : o ∈ (Finset.range k).powerset.insertNone) (twists : Cone.AreTwists Λ Θ 𝔠 w) {e : ℝ≥0} (spans : Lat.Spans Λ (rings b A o) e c) (small : e ≤ 1 ∧ e * m ≤ η)
include mem twists spans small

omit [Serves K Φ] [Algebra ℚ Φ] in
theorem fills_of (le : c + v ≤ u ∧ u ≤ w) (wide : ∀ ⦃Z⦄ (n), P.Between Z → letI φ := P.φ.comp C.toRingHom
    word (length P.V) φ B (P.row n ⊓ Z) ≤ word (length P.V) φ (rings b A o) (times φ (Λ.sec v) (P.row n ⊓ Z))) : Fills (B.map C.toRingHom) P (5 * η) := by
  have mono {i j} (l : i ≤ j) : Λ.sec i ⊆ Λ.sec j := fun x m => by simpa [l] using Λ.mul m (Λ.const (j - i) 1)
  have image (L : Set Φ) Z : times P.φ (C '' L) Z = times (P.φ.comp C.toRingHom) L Z := iSup_image
  refine (fills_of_near (P := P) (A := (rings b A o).map C.toRingHom) (L := C '' Λ.sec c) (Ξ := C '' Λ.sec v) (e := e) (s := (var Φ).1) (c := 1) (fun Z i z => ?_)
    (fun Z => by simpa only [← image] using! spans (length P.V) (P.φ.comp C.toRingHom) Z) ⟨_, Λ.const c 1, by simp⟩ ⟨_, Λ.const v 1, by simp⟩ (Cone.var_comm · |>.symm)
    (forall_mem_image.2 fun x a => forall_mem_image.2 fun y b => have m := mono (j := 1 * w) (by omega) (Λ.mul a b); ⟨1, le_rfl, x * y, ⟨m, twists.step 1 m⟩, by rw [pow_one, map_mul]⟩) h.size
    ((Gauge.mono_left _ (times_mono ((image_mul C).ge.trans (image_mono (mul_subset_iff.2 fun _ a _ b => mono le.1 (Λ.mul a b)))) le_rfl)).trans h.narrow) h.shift
    (le_of_eq_of_le ?_ (h.pure (.refl _) o mem))).mono le_rfl (by grw [small.2, small.1]; exact le_of_eq (by ring))
  · rw [Lat.span, Lat.span, word_map, word_map, image]; exact wide i z
  exact congrArg (fun φ => length P.V (P.hi ⊓ word (length P.V) φ _ P.lo) P.lo) (RingHom.ext fun _ => congrArg P.φ (by simp))

omit [Serves K Φ] [Algebra ℚ Φ] in
theorem fills (le : c ≤ u ∧ u ≤ w) {Z} (z : P.Between Z) : Fills ((rings b A o).map C.toRingHom) z.quot (5 * η + 5 * η) :=
  fills_quot (h.fills_of (v := 0) mem twists spans small le fun _ _ _ => word_mono le_rfl (le_times (by simpa using Λ.const 0 1))) z

theorem tight (le : c + (k + 1) * v ≤ u ∧ u ≤ w) (wide : Cone.Extends Λ A A' 𝔠 v) (tame : ∀ o, (Cone.degrees (Cone.coarse Λ w) Θ).IsTame ((rings b A' o).map C.toRingHom)) {Z}
    (z : P.Between Z) : z.quot.Tight ((rings b A' o).map C.toRingHom) ↑(5 * η + 5 * η) := by
  obtain ⟨B, low, high, narrow⟩ := exists_narrow (k := k) b wide
  refine (fills_quot (h.fills_of (B := rings b B o) mem twists spans small le fun Z n z => narrow o mem (fun a _ _ => z.sub.keeps (c := 0) (n := n) (Degrees.const _ 0 a))
    fun o => by rw [← word_map]; exact P.span_ne (tame o) inf_le_left) z).tight fun Y y => ?_
  rw [Lat.span, Lat.span, word_map, word_map]
  exact word_eq (rings_mono b low _) (rings_le_sup b high inter_subset_right _) fun x m => ⟨Submonoid.mem_center_iff.1 m.2, (twists.mem _ ⟨x, m.1, rfl⟩).elim fun _ => y.stable⟩

end IsSlim

def likes (P : Lat (Cone.degrees (Cone.coarse Λ w) Θ)) : Set (Lat (Cone.degrees (Cone.coarse Λ w) Θ)) :=
  {Y | (∀ ⦃Q⦄ ⦃b : Blocks Q⦄ ⦃A η m k u⦄, IsSlim A η m b k u P → IsSlim A η m b k u Y) ∧ length Y.V Y.hi Y.lo = length P.V P.hi P.lo ∧
    ∀ x ∈ Submonoid.center (Ser Φ), (∃ c, x ∈ (Cone.degrees (Cone.coarse Λ w) Θ).sec c) →
    P.hi ≤ P.lo.comap (P.φ x) → Y.hi ≤ Y.lo.comap (Y.φ x)}

omit [Serves K Φ] [Algebra ℚ Φ]

theorem mem_likes : P ∈ quotients (likes P) := ⟨P, ⟨fun _ _ _ _ _ _ _ => id, rfl, fun _ _ _ => id⟩, _, P.between_lo, rfl⟩

theorem len_likes {Y} : Y ∈ quotients (likes P) → Y.base.space.len ≤ P.base.space.len := by
  rintro ⟨Y, like, _, z, rfl⟩
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (P.finite 0) ((P.length_hi le_rfl).trans_le (Gauge.anti_right _ bot_le))) ((Gauge.anti_right _ z.lo).trans_eq like.2.1)

theorem closed_likes : Lat.Closed (.principal (quotients (likes P))) := closed_quotients
  (fun Y m J => ⟨fun _ _ _ _ _ _ _ h => (m.1 h).move J, m.2.1, fun x c s k => (m.2.2 x c s k).trans_eq (congrArg (Y.lo.comap <| Y.φ ·) (move_central c J).symm)⟩)
  fun Y m E => ⟨fun _ _ _ _ _ _ _ h => (m.1 h).ext E,
    by rw [E.lat.length_hi le_rfl, ← m.2.1, Y.length_hi le_rfl]; exact E.length_big (Y.finite 0) Y.between_lo, fun x c ⟨i, s⟩ k => iSup_le fun n _ mem =>
    Submodule.mem_iSup_of_mem _ (E.mem (Y.finite n) (Y.small (n + i) Y.lo) (fun _ j => ⟨Y.keeps s j, m.2.2 x c ⟨i, s⟩ k (Y.row_le n j)⟩) mem)⟩

end FormsAsCovers.Summit.Far.End
