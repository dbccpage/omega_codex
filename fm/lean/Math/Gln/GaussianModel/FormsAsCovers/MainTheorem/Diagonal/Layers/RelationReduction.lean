import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.BoundedHeightFlag

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open Grand hiding twist_eq twist_twist
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Set FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Diagonal.Square
open QuaternionForms hiding red ulim len
open Grand.Variety (late ev od tens)
open Submodule (span subset_span span_le span_mono)
open scoped Pointwise ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n)

def rowSpace (X : Set S.R) (D : ℝ × ℝ) : Submodule S.Λ S.Amb := ⨆ f ∈ X, S.im f D

def Lowers (A : Set (Label n)) (t δ r : ℝ) (X Z : Set S.R) : Prop := 0 ≤ r ∧ ∃ N Y : Set S.R, N.Finite ∧ Y.Finite ∧ Faint S A (1 / 2) δ N ∧ Y ⊆ span S.poly.op N ∧
  ∀ᶠ b in atTop, S.G (rowSpace S X (t, b)) (rowSpace S Z (t, b) ⊔ rowSpace S Y (t, b)) ≤ .ofReal r * .ofReal (b ^ S.d)

variable {S} {W : Measured S} {A : Set (Label n)} {t δ δ' r r' : ℝ} {X X' Y Z Z' : Set S.R} {D : ℝ × ℝ} {f g : S.R}

theorem rowSpace_union : rowSpace S (X ∪ Y) D = rowSpace S X D ⊔ rowSpace S Y D := iSup_union

theorem map_rowSpace : (rowSpace S X D).map (S.act f) = rowSpace S ((f * ·) '' X) D := by simp only [rowSpace, Submodule.map_iSup, iSup_image, im_mul]

namespace Lowers

theorem of_rank (p : 0 ≤ r) (h : ∀ᶠ b in atTop, S.G (rowSpace S X (t, b)) (rowSpace S Z (t, b)) ≤ .ofReal r * .ofReal (b ^ S.d)) : Lowers S A t 0 r X Z :=
  ⟨p, ∅, ∅, by simp, by simp, ⟨by simp, fun _ m l => .of_forall fun _ => (Low.of_norm (zero_mem _) norm_zero.le).mono le_rfl l.le (range_subset_iff.2 (m · |>.elim))⟩,
    by simp, h.mono fun _ => (S.G.anti_right le_sup_left).trans⟩

theorem of_le (h : ∀ D, rowSpace S X D ≤ rowSpace S Z D) : Lowers S A t 0 0 X Z := of_rank le_rfl (.of_forall fun _ => (S.G.eq_zero (h _)).trans_le bot_le)

theorem mono (a : δ ≤ δ') (b : r ≤ r') (x : X' ⊆ X) (z : Z ⊆ Z') : Lowers S A t δ r X Z → Lowers S A t δ' r' X' Z'
  | ⟨p, N, Y, i, j, f, s, h⟩ => ⟨p.trans b, N, Y, i, j, f.mono le_rfl a le_rfl, s,
    h.mono fun _ h => (S.G.mono (biSup_mono x) (sup_le_sup_right (biSup_mono z) _)).trans (h.trans (by gcongr))⟩

theorem trans : Lowers S A t δ r X Y → Lowers S A t δ' r' Y Z → Lowers S A t (δ + δ') (r + r') X Z
  | ⟨p, _, _, i, j, f, s, h⟩, ⟨q, _, _, i', j', f', s', k⟩ => ⟨add_nonneg p q, _, _, i.union i', j.union j', f.union f',
    union_subset (s.trans (span_mono subset_union_left)) (s'.trans (span_mono subset_union_right)), (h.and k).mono fun _ h => by
      rw [ENNReal.ofReal_add p q, add_mul, union_comm, rowSpace_union, ← sup_assoc]
      exact (S.G.triangle ..).trans (add_le_add h.1 ((S.G.sup_sup ..).trans (by simpa using h.2)))⟩

theorem both (Y) : Lowers S A t δ r X Z → Lowers S A t δ r (X ∪ Y) (Z ∪ Y)
  | ⟨p, N, _, i, j, f, s, h⟩ => ⟨p, N, _, i, j, f, s, h.mono fun _ h => by rw [rowSpace_union, rowSpace_union, sup_right_comm]; exact (S.G.sup_sup ..).trans (by simpa)⟩

theorem union (h : Lowers S A t δ r X Z) (k : Lowers S A t δ' r' Y Z) : Lowers S A t (δ + δ') (r + r') (X ∪ Y) Z :=
  (h.both Y).trans (by simpa [union_comm] using k.both Z)

end Lowers

variable (S A t) in
def Inside (X Z : Set S.R) : Prop := ∀ δ > 0, Lowers S A t δ δ X Z

namespace Inside

theorem of_le (h : ∀ D, rowSpace S X D ≤ rowSpace S Z D) : Inside S A t X Z := fun _ p => (Lowers.of_le h).mono p.le p.le le_rfl le_rfl

theorem of_subset (h : X ⊆ Z) : Inside S A t X Z := of_le fun _ => biSup_mono h

theorem trans (h : Inside S A t X Y) (k : Inside S A t Y Z) : Inside S A t X Z := fun δ p => add_halves δ ▸ (h _ (half_pos p)).trans (k _ (half_pos p))

theorem union (h : Inside S A t X Z) (k : Inside S A t Y Z) : Inside S A t (X ∪ Y) Z := fun δ p => add_halves δ ▸ (h _ (half_pos p)).union (k _ (half_pos p))

theorem of_finite (fin : X.Finite) (h : ∀ f ∈ X, Inside S A t {f} Z) : Inside S A t X Z :=
  fin.induction_on_subset (motive := fun X _ => Inside S A t X Z) _ (of_subset (by simp)) fun m _ _ => (h _ m).union

theorem add (h : Inside S A t {f} Z) (k : Inside S A t {g} Z) : Inside S A t {f + g} Z := (of_le fun D => by
  simp only [rowSpace, iSup_union, iSup_singleton]
  rintro _ ⟨ξ, m, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨ξ, m, rfl⟩, _, ⟨ξ, m, rfl⟩, (add_smul ..).symm⟩).trans (h.union k)

end Inside

theorem Measured.eventually_rows (W : Measured S) {E E'} (i : X.Finite) (j : Z.Finite) (x : X ⊆ W.room.sec E) (z : Z ⊆ W.room.sec E')
    (l : W.room.G (W.room.mul X t) (W.room.mul Z t) < .ofReal r) : ∀ᶠ b in atTop, S.G (rowSpace S X (t, b)) (rowSpace S Z (t, b)) ≤ .ofReal r * .ofReal (b ^ S.d) := by
  replace x := x.trans (W.room.sec.mono (le_max_left E E'))
  replace z := z.trans (W.room.sec.mono (le_max_right E E'))
  obtain ⟨T, sub⟩ := (W.eventually_subset (i.union j) (union_subset x z)).exists
  rw [W.room.gap_eq x z, ENNReal.ofReal_lt_ofReal_iff'] at l
  filter_upwards [((W.tendsto_size sub t).sub (W.tendsto_size (subset_union_right.trans sub) t)).eventually_le_const l.1, eventually_gt_atTop 0] with b le p
  have top : S.G (rowSpace S (X ∪ Z) (t, b)) ⊥ ≠ ∞ := by
    rw [← len_theta (max E E', T), map_rowSpace]
    exact ne_top (iSup₂_le (forall_mem_image.2 fun _ m => im_le ((mem_affine W.roots).1 (sub m)) _))
  rw [← sub_div, div_le_iff₀ (by positivity)] at le
  change (S.G (rowSpace S (X ∪ Z) _) ⊥).toReal - (S.G (rowSpace S Z _) ⊥).toReal ≤ _ at le
  rw [rowSpace_union, sup_comm, S.G.sup_left, sup_bot_eq] at top le
  rw [ENNReal.add_ne_top] at top
  rwa [← ENNReal.ofReal_mul l.2.le, ENNReal.le_ofReal_iff_toReal_le top.2 (mul_nonneg l.2.le (by positivity)), ← add_sub_cancel_left _ (ENNReal.toReal _),
    ← ENNReal.toReal_add top.1 top.2]

namespace Heights

variable {T : Heights W}

theorem mul_mem_span {N : Set S.R} (poly : f ∈ S.poly) (c : ∀ z ∈ N, Commute f z) (m : g ∈ W.room.span N) : f * g ∈ span S.poly.op N := by
  obtain ⟨_, a, v, e⟩ := Submodule.mem_span_set'.1 m
  obtain rfl : ∑ i, (v i).1 * (a i).1.unop = g := e
  rw [Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  have k : f * (a i).1.unop ∈ S.poly := S.poly.mul_mem poly (W.fractions_le (a i).2)
  rw [(c _ (v i).2).left_comm]; exact Submodule.smul_mem _ (⟨.op _, k⟩ : S.poly.op) (subset_span (v i).2)

theorem inside_of_le {u w σ E E' E₀} (pt : 0 < t) (poly : f ∈ S.poly) (x : u ∈ W.room.sec E) (y : w ∈ W.room.sec E')
    (spans : ∀ δ > 0, ∃ H N, (T.contacts A).Rel H (1 - δ) δ N ∧ ∀ γ : 𝔖, W.room.G (W.room.Γ E₀) (W.room.Γ t ⊔ W.room.ideal ((γ • ·) '' N)) ≤ .ofReal δ)
    (k : ∀ N, (∀ z ∈ N, Commute σ z) → W.room.G (W.room.mul {u} t) (W.room.mul {w} t ⊔ W.room.ideal N) ≤ W.room.G (W.room.Γ E₀) (W.room.Γ t ⊔ W.room.ideal N)) :
    Inside S A t {f * u} {f * w} := fun δ p => by
  obtain ⟨η, q, l⟩ := exists_between (lt_min p one_half_pos)
  rw [lt_min_iff] at l
  obtain ⟨H, N, rel, small⟩ := spans η q
  have := rel.1.to_subtype
  obtain ⟨γ, -, fresh⟩ := (Apart.of_fixed (x := (1 : S.R)) (z := (σ, f)) smul_one).exists_copy fun z : N => z.1
  replace fresh : ∀ z ∈ (γ • ·) '' N, z ⫫ σ ∧ z ⫫ f := forall_mem_image.2 fun z m => apart_prod.1 (fresh.apply ⟨z, m⟩)
  replace rel := rel.moved γ
  simp only [move_perm] at rel
  replace small := ((k _ fun z m => (fresh z m).1.symm.commute).trans (small γ)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff p).2 l.1)
  obtain ⟨D, Y, fin, z, sub, small⟩ := W.rules.exists_row' pt (W.room.mul_le (singleton_subset_iff.2 x) t) small
  rw [← W.room.mul_union] at small
  have rows := W.eventually_rows (E' := max E' D) (finite_singleton u) ((finite_singleton w).union fin) (singleton_subset_iff.2 x)
    (union_subset (singleton_subset_iff.2 (W.room.sec.mono le_sup_left y)) (z.trans (W.room.sec.mono le_sup_right))) small
  refine ⟨p.le, _, (f * ·) '' Y, rel.1, fin.image _, Faint.mono rel.3 (by linarith) l.1.le le_rfl, ?_, rows.mono fun b => le_trans ?_⟩
  · rintro _ ⟨g, m, rfl⟩; exact mul_mem_span poly (fun z m => (fresh z m).2.symm.commute) (sub m)
  · simpa only [rowSpace_union, Submodule.map_sup, map_rowSpace, image_singleton] using S.G.map_le (S.act f) (rowSpace S {u} (t, b)) (rowSpace S ({w} ∪ Y) (t, b))

theorem eventually_inside (h : (T.contacts A).MonomialsGenerate) : ∀ᶠ t in atTop, ∀ p ∈ W.fractions, ∀ f ∈ S.poly, Inside S A t {f * p} {f} := by
  filter_upwards [h.spans W.rules, eventually_gt_atTop 0] with t spans pt
  have main {σ f E} (m : σ ∈ W.room.sec E) (poly : f ∈ S.poly) : Inside S A t {f * σ} {f * 1} ∧ (W.room.IsDen σ → Inside S A t {f * 1} {f * σ}) := by
    have le := W.room.mul_le (singleton_subset_iff.2 m) t
    refine ⟨inside_of_le (σ := σ) pt poly m (W.room.sec.one le_rfl) (spans (E + t)) fun N _ => W.room.G.mono le (sup_le_sup_right W.room.mul_one.ge _),
      fun den => inside_of_le (σ := σ) pt poly (W.room.sec.one le_rfl) m (spans (E + t)) fun N c => ?_⟩
    rw [singleton_one, W.room.mul_one]
    refine (ENNReal.le_of_add_le_add_left (W.room.ne_top (W := W.room.ideal N) le) ?_).trans (W.room.G.mono_left le)
    rw [← W.room.G.sup_left, sup_comm, W.room.G.sup_left]
    exact add_le_add (W.rules.cancel m den c pt) le_rfl
  intro p m
  induction m using Subring.closure_induction with
  | mem p m =>
    obtain ⟨D, σ, m, poly, e⟩ := m
    replace m := W.subset_sec (D := D) le_rfl m
    obtain rfl | e := e <;> intro f k
    · simpa using (main m k).1
    · simpa [mul_assoc, e] using (main m (mul_mem k poly)).2 (W.isDen m poly e)
  | zero => exact fun _ _ => .of_le fun _ => iSup_singleton.trans_le (by rintro _ ⟨_, -, rfl⟩; simp)
  | one => exact fun _ _ => .of_subset (by simp)
  | add _ _ _ _ a b => exact fun f k => mul_add f .. ▸ (a f k).add (b f k)
  | neg _ _ a => exact fun f k => (Inside.of_le fun _ => by simp only [rowSpace, iSup_singleton]; rintro _ ⟨ξ, m, rfl⟩; exact ⟨-ξ, neg_mem m, by simp⟩).trans (a f k)
  | mul p q m _ a b => exact fun f k => mul_assoc f p q ▸ (b _ (mul_mem k (W.fractions_le m))).trans (a f k)

theorem eventually_span (h : (T.contacts A).MonomialsGenerate) : ∀ᶠ t in atTop, ∀ ⦃X Z : Set S.R⦄, X.Finite → Z ⊆ S.poly → X ⊆ W.room.span Z → Inside S A t X Z :=
  (eventually_inside h).mono fun t h X Z fin poly sub => .of_finite fin fun f m => by
    obtain ⟨_, c, v, rfl⟩ := Submodule.mem_span_set'.1 (sub m)
    exact Finset.sum_induction _ (Inside S A t {·} Z) (fun _ _ => .add) (.of_le fun _ => iSup_singleton.trans_le (by rintro _ ⟨_, -, rfl⟩; simp)) fun i _ =>
      (h _ (c i).2 _ (poly (v i).2)).trans (.of_subset (by simp))

theorem eventually_flag (h : (T.contacts A).MonomialsGenerate) : ∀ᶠ t in atTop, ∀ ⦃ε H s k h⦄, T.HasFlag A ε H s k h → 0 < ε → ∀ δ > 0,
    ∃ (g : ℕ → Set S.R) (q : ℕ → s → S.R) (r : ℕ → ℝ), g 0 = 1 ∧ Faint S A 1 δ (g k) ∧ ∑ i ∈ .range k, r i ≤ 2 * ε ∧
      Lowers S A t δ (W.room.len t + 1) (od '' ⋃ j ≤ k, g j) ∅ ∧ ∀ i, (g i).Finite ∧ g i ⊆ T.tot H ∧ (∀ a, ‖UltraPower.diag late (letter S.toPair (h i) a.1) - q i a‖ ≤ δ) ∧
        (∀ E ⊆ (W.fractions : Set S.R), E.Finite → Inside S A t (tens E (g i)) (od '' g i)) ∧ Lowers S A t δ (r i) (tens (range (q i)) (g i)) (od '' ⋃ j ∈ Ioc i k, g j) := by
  filter_upwards [eventually_span h, eventually_gt_atTop 0] with t span pt ε H s k h flag pos δ pδ
  obtain ⟨g, q, first, flag, H', σ, ⟨τ, poly, inv⟩, near⟩ := flag t pt δ pδ
  have sub (i) := (T.tot.tens (range_subset_iff.2 (near i · |>.1)) (flag.2 i)).trans (T.le _).choose_spec
  have odd {N : Set S.R} (h : N ⊆ T.tot H) : od '' N ⊆ W.fractions := image_subset_iff.2 fun _ m => (T.contacts A).tot_poly (T.tot.moved _ (h m))
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (half_pos pos) k
  let c (i) := W.room.G (W.room.mul (tens (range (q i)) (g i)) t) (W.room.ideal (od '' ⋃ j ∈ Ioc i k, g j))
  have top (i) : c i ≠ ∞ := W.room.ne_top (W.room.mul_le (sub i) t)
  refine ⟨g, (q · · * τ), fun i => (c i).toReal + η + η, first, flag.3, ?_, ?_, fun i => ⟨flag.1 i, flag.2 i, fun a => ?_,
    fun E e f => span (Variety.finite_tens f (flag.1 i)) ((odd (flag.2 i)).trans W.fractions_le) (Variety.tens_subset.2 fun a k z m => ?_), ?_⟩⟩
  · have := (ENNReal.toReal_sum fun i _ => top i).ge.trans (ENNReal.toReal_le_of_le_ofReal pos.le flag.4)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
  · have all := span (Z := 1) (((finite_le_nat k).biUnion fun j _ => flag.1 j).image od) (by simp) fun z m =>
      one_mul z ▸ W.room.mul_mem (subset_span rfl) (odd (iUnion₂_subset fun j _ => flag.2 j) m)
    have := S.vol_pos
    refine ((all _ (lt_min pδ one_pos)).trans (.of_rank (r := W.room.len t) (Z := ∅) (by positivity) ((eventually_gt_atTop 0).mono fun b p => ?_))).mono (by simp)
      (by linarith [min_le_right δ 1]) le_rfl le_rfl
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← mul_pow, ← S.len_eq pt p]
    exact S.G.mono (iSup_singleton.trans_le (im_one _).le) bot_le
  · simpa [sub_mul, mul_assoc, mul_eq_one_comm.1 inv] using (rank_mul_le_left _ τ).trans (near i a).2
  · rw [(Variety.commute_evenEmbedding_oddEmbedding _ z).eq]
    exact W.room.mul_mem (subset_span (mem_image_of_mem od m)) (W.room.copy_poly _ (e k))
  obtain ⟨_, Z, fin, z, le, l⟩ := W.rules.exists_row pt (W.room.mul_le (sub i) t) ((ENNReal.lt_ofReal_iff_toReal_lt (top i)).2 (lt_add_of_pos_right _ pη))
  have middle := Lowers.of_rank (A := A) (by positivity) (W.eventually_rows (Variety.finite_tens (finite_range _) (flag.1 i)) fin (sub i) z l)
  have p := half_pos (lt_min pδ pη)
  refine (((span (Variety.finite_tens (finite_range (q i · * τ)) (flag.1 i)) (fun _ m => W.fractions_le (W.room.poly_mem (sub i m))) ?_ _ p).trans middle).trans
    (span fin ((odd (iUnion₂_subset fun j _ => flag.2 j)).trans W.fractions_le) le _ p)).mono (by linarith [min_le_left δ η]) (by linarith [min_le_right δ η]) le_rfl le_rfl
  refine Variety.tens_subset.2 (forall_mem_range.2 fun a z m => ?_)
  rw [map_mul, (Variety.commute_evenEmbedding_oddEmbedding τ z).right_comm]
  exact W.room.mul_mem (subset_span (Variety.mul_mem_tens (mem_range_self a) m)) (W.room.copy_poly _ poly)

end Heights

end FormsAsCovers.Summit.Diagonal.Layers
