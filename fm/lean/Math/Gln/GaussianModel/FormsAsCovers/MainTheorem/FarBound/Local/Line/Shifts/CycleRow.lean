import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.LineCoordinate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.StableRankResolution

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound Transport GenericFibreTheory.Rational Set
open Grand.Limit (Divisors)

variable {P ι R : Type} [Divisors P] [Fintype ι] [DecidableEq ι] [Ring R] [BigLength R] {d T n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {W : WideMod Y H R} {Z : Shifts Y.C (ι → ℚ)} {U V δ g D : Deg H} {A : (ι → ℚ) → Subring.center Y.Fn} {u : AddChar ℚ (Subring.center Y.Fn)} {i : ι} {t : ℚ}
  {lo hi η ε : ℝ} {Δ : Set (Deg H)} {O : Spaces R}

variable (T W U V δ D u i t lo hi η Δ) in
structure IsTurn (x : ZMod n → ℚ) (F G : ZMod n → Piece H Z) (C : Piece H Z) : Prop where
  coord : IsCoord Z U V u
  straight : Straight W U η Δ (scalar Z u)
  row {a : Deg H} (x y : ℝ) : |x| ≤ T → |y| ≤ T → a = δ + (y • U - x • V) → a ∈ Δ
  pos : 0 < t
  even : Even n
  period : n * t = T
  ends : t ≤ hi - lo ∧ 2 * (hi - lo) ≤ T
  zero : x 0 = 0
  turn (j) (z : ℤ) : ∃ k : ℤ, x (j + z) = x j + z * t + k * T
  first (j) : (F j).deg D = δ ∧ (F j).set D = periodicSlab T i (lo + x j) (hi + x j) ∩ C.set D
  second (j) : (G j).deg D = δ - (t : ℝ) • U ∧ (G j).set D = periodicSlab T i (lo + x j + t) (hi + x j) ∩ C.set D
  third : C.deg D = δ + (hi • U - lo • V)
  other (v w : ι → ℚ) : (∀ j ≠ i, v j = w j) → (v ∈ C.set D ↔ w ∈ C.set D)

theorem rank_indicator (E : Set (ι → ℚ)) (a b : Deg H) :
    rank (by' W a a (weights Z (E.indicator 1)) ≫ by' W a b 1) = ‖weights Z (E.indicator 1)‖ * rank (by' W a b 1) := by
  obtain ⟨c, e⟩ := indicator_const Z E
  obtain ⟨g, rfl⟩ : ∃ g, a + g = b := ⟨_, add_sub_cancel ..⟩
  have key {W' : WideMod Y H R} (φ : W ⟶ W') : rank (by' W a a (weights Z (E.indicator 1)) ≫ φ.app a) = ‖weights Z (E.indicator 1)‖ * rank (φ.app a) := by
    rw [show ‖weights Z (E.indicator 1)‖ = ‖c‖ from e ▸ GaussianFoundations.Laurent.OpHom.rank_map .., ← rank_const, e, by', sub_self, φ.comm]
  rw [show by' W a (a + g) 1 = W.act a (a + g) (Y.wide.of g 1) by rw [by', add_sub_cancel_left]]
  exact key ((Axes.toTwistF _ _ (Y.wide.cen g 1) g).app W)

namespace IsTurn
variable [NeZero n] {x : ZMod n → ℚ} {F G : ZMod n → Piece H Z} {C : Piece H Z} (h : IsTurn T W U V δ D u i t lo hi η Δ x F G C)
include h

theorem row' {a} (y : ℚ) (l : -T ≤ y ∧ y ≤ T) (e : a = δ + (y : ℝ) • U := by push_cast; module) : a ∈ Δ := h.row 0 y (by simp) (mod_cast abs_le.2 l) (by simp [e])

theorem ker (g : ∀ j, O ⟶ ((G j).mod W).obj D)
    (e : ∀ j, g j ≫ (G j).incl W D ≫ by' W _ ((F (j + 1)).deg D) (scalar Z u t) = g (j + 1) ≫ (G _).incl W D ≫ by' W _ _ (scalar Z u 0)) (j) : rank (g j) ≤ η := by
  obtain ⟨m, half⟩ := h.even
  have p := h.pos
  have period : 2 * (m * t) = T := by rw [← h.period, half]; push_cast; ring
  have m1 : (1 : ℚ) ≤ m := mod_cast (by have := NeZero.ne n; omega)
  obtain ⟨b, eq⟩ : ∃ b, b = δ + ((m - 1) * t : ℝ) • U := ⟨_, rfl⟩
  have mem j q l : scalar Z u q ∈ Y.wideSec ↑(b - (G j).deg D) := h.coord.mem q (m * t) l (by rw [eq, (h.second j).1]; push_cast; module)
  have chain (k : ℕ) (l : k ≤ m) j : g j ≫ (G j).incl W D ≫ by' W _ b (scalar Z u (k * t)) = g (j + k) ≫ (G _).incl W D ≫ by' W _ b (scalar Z u 0) := by
    induction k generalizing j with
    | zero => rw [Nat.cast_zero, Nat.cast_zero, add_zero, zero_mul]
    | succ k ih =>
      have a j' q l : scalar Z u q ∈ Y.wideSec ↑((F (j + 1)).deg D - (G j').deg D) := h.coord.mem q t l (by rw [(h.first _).1, (h.second _).1]; module)
      have c : scalar Z u (k * t) ∈ Y.wideSec ↑(b - (F (j + 1)).deg D) := h.coord.mem _ ((m - 1) * t) ⟨by positivity, by gcongr; exact le_sub_iff_add_le.2 (mod_cast l)⟩
        (by rw [eq, (h.first _).1]; push_cast; module)
      have := e j =≫ by' W _ b (scalar Z u (k * t))
      simp only [Category.assoc] at this
      rw [by_by W (a _ _ ⟨p.le, le_rfl⟩) c, by_by W (a _ _ ⟨le_rfl, p.le⟩) c, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_zero, ih (by omega)] at this
      rwa [show j + (k + 1 : ℕ) = j + 1 + k by push_cast; ring, Nat.cast_succ, add_one_mul]
  have top := mem j (m * t) ⟨by positivity, le_rfl⟩; have bot j := mem j 0 ⟨le_rfl, by positivity⟩
  have zero j : g j ≫ (G j).incl W D ≫ by' W _ b (scalar Z u (m * t)) = 0 := by
    have top := mem j (m * t) ⟨by positivity, le_rfl⟩
    have o := indicator_mem Z ((G j).set D) b
    have := chain m le_rfl j =≫ by' W b b (weights Z (((G j).set D).indicator 1))
    have a := Y.wide.mul_mem_sub top o; have c := Y.wide.mul_mem_sub (bot (j + m)) o
    simp only [Category.assoc, by_by W top o, by_by W (bot _) o] at this
    simp only [scalar_eq, ← map_mul] at this a c
    rwa [Piece.incl_congr W (B := fun _ => u (m * t)) a top (by simp +contextual), Piece.incl_congr W (B := 0) c (by simp), map_zero, by_zero, comp_zero, comp_zero] at this
    intro v o
    obtain ⟨k, e⟩ := h.turn j m
    rw [(h.second _).2, ← Int.cast_natCast, e] at o
    obtain ⟨⟨z, a, b⟩, -⟩ := o
    rify at period p; push_cast at a b
    suffices v ∉ (G j).set D by simp [this]
    exact (h.second j).2 ▸ fun o => disjoint_left.1 (disjoint_band_of_le (l' := lo + x j + m * t) (h' := hi + x j + m * t) (by linarith [h.ends]) (by linarith [h.ends])) o.1
      ⟨z - k, by push_cast; constructor <;> linarith⟩
  have other := (chain m le_rfl (j - m)).symm.trans (zero _)
  rw [sub_add_cancel, AddChar.map_zero_eq_one] at other
  exact (rank_comp_mono _ ((G j).incl W D)).ge.trans (h.straight.ker (b := b) (t := m * t) _ (by positivity)
    (h.row' (-t) (by constructor <;> nlinarith) (by rw [(h.second j).1]; push_cast; module)) (h.row' ((m - 1) * t) (by constructor <;> nlinarith) (by simp [eq]))
    (by rw [eq, (h.second j).1]; push_cast; module) ((Category.assoc ..).trans other) ((Category.assoc ..).trans (zero j)))

theorem spans (k : ℕ) (l : k ≤ n) {b} (e : b = δ + (k * t : ℝ) • U) (q : W.obj b ⟶ O) (z : ∀ j ≤ k, by' W δ b (scalar Z u (j * t)) ≫ q = 0) : rank q + η ≤ 2 ^ k * η := by
  induction k generalizing b with
  | zero => obtain rfl : b = δ := by simpa using e
            obtain rfl : q = 0 := by simpa using z
            simp
  | succ k ih =>
    have p := h.pos
    have row (k : ℕ) (l : k ≤ n) : δ + (k * t : ℝ) • U ∈ Δ := h.row' (k * t) ⟨le_trans (b := 0) (by simp) (by positivity), by rw [← h.period]; gcongr⟩
    have this (s : ℕ) (o : s ≤ 1) := ih (by omega) rfl (by' W _ b (scalar Z u (s * t)) ≫ q) fun j m => by
      rw [by_by_assoc W (h.coord.mem _ (k * t) ⟨by positivity, by gcongr⟩) (h.coord.mem _ t ⟨by positivity, by grw [o]; simp⟩ (by rw [e]; push_cast; module)),
        ← AddChar.map_add_eq_mul, ← add_mul, ← Nat.cast_add]; exact z _ (by omega)
    have a := this 0 (by simp); have c := this 1 le_rfl
    simp only [Nat.cast_zero, zero_mul, AddChar.map_zero_eq_one, Nat.cast_one, one_mul] at a c
    rw [pow_succ]; linarith [h.straight.coker q p (row k (by omega)) (e ▸ row _ l) (by rw [e]; push_cast; module)]

theorem exists_steps : ∃ k : ℕ, k < n ∧ (k + 1) * t ≤ hi - lo ∧ hi - lo ≤ (k + 2) * t := by
  have p := h.pos; have e := h.period; rify at p e
  have a := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 h.ends.1) p.le))
  exact ⟨⌊(hi - lo - t) / t⌋₊, Nat.cast_lt.1 (lt_of_mul_lt_mul_right (by linarith [h.ends]) p.le), by linarith,
    by linarith [(div_lt_iff₀ p).1 (Nat.lt_floor_add_one ((hi - lo - t) / t))]⟩

theorem exists_strip : ∃ s : (ι → ℚ) → ℤ, ∀ v, (v i - s v * t : ℝ) ∈ Ico lo (lo + t) :=
  Classical.skolem.1 fun v : ι → ℚ => show ∃ s : ℤ, (v i - s * t : ℝ) ∈ Ico lo (lo + t) by simpa using (existsUnique_sub_zsmul_mem_Ico (Rat.cast_pos.2 h.pos) (v i : ℝ) lo).exists

theorem fills {k : ℕ} {b} {s : _ → ℤ} (lt : k < n) (a : (k + 1) * t ≤ hi - lo) (strip : ∀ v : ι → ℚ, (v i - s v * t : ℝ) ∈ Ico lo (lo + t)) (out : ∀ v ∉ C.set D, A v = 0)
    (mem : ∀ j, weights Z (A * markAt T u i lo hi (x j)) ∈ Y.wideSec ↑(b - (F j).deg D))
    (up : weights Z (A * fun v => u (v i - s v * t)) ∈ Y.wideSec ↑(b - (δ + (k * t : ℝ) • U))) (q : W.obj b ⟶ O)
    (z : ∀ j, (F j).incl W D ≫ by' W _ b (weights Z (A * markAt T u i lo hi (x j))) ≫ q = 0) :
    rank (by' W (δ + (k * t : ℝ) • U) b (weights Z (A * fun v => u (v i - s v * t))) ≫ q) ≤ 2 ^ n * η := by
  classical
  have p : (0 : ℝ) < t := mod_cast h.pos
  have ends := h.ends; have η0 := h.straight.nonneg
  have level j (E : Set _) : weights Z (E.indicator 1) ∈ Y.wideSec ↑((F j).deg D - δ) := (h.first j).1.symm ▸ indicator_mem Z E δ
  replace z j (E : Set _) (l : E ⊆ (F j).set D) : by' W δ _ (weights Z (A * markAt T u i lo hi (x j) * E.indicator 1)) ≫ q = 0 := by
    have := (by' W δ _ (weights Z (E.indicator 1)) ≫ (F j).proj W D) ≫= z j
    simp only [Category.assoc, Piece.proj_incl_assoc, comp_zero] at this
    rwa [by_by_assoc W (level ..) (indicator_mem ..), ← map_mul, ← inter_indicator_one, inter_eq_right.2 l, by_by_assoc W (level ..) (mem j), ← map_mul] at this
  refine (le_of_add_le_of_nonneg_left (h.spans k lt.le rfl _ fun m l => ?_) η0).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two lt.le) η0)
  have o : scalar Z u (m * t) ∈ Y.wideSec ↑(δ + (k * t : ℝ) • U - δ) := h.coord.mem _ (k * t) (by have := h.pos; exact ⟨by positivity, by gcongr⟩)
  let E (j : ZMod n) := {v | ((s v - m : ℤ) : ZMod n) = j} ∩ (F j).set D
  have parts j : weights Z (A * markAt T u i lo hi (x j) * (E j).indicator 1) ∈ Y.wideSec ↑(b - δ) := by rw [map_mul]; exact Y.wide.mul_mem_sub (level j _) (mem j)
  rw [by_by_assoc W o up, scalar_eq, ← map_mul]
  suffices (A * fun v => u (v i - s v * t)) * (fun _ => u (m * t)) = ∑ j, A * markAt T u i lo hi (x j) * (E j).indicator 1 by
    rw [this, map_sum, by_sum W parts, Preadditive.sum_comp]; exact Finset.sum_eq_zero fun j _ => z j _ inter_subset_right
  funext v
  by_cases! o : v ∉ C.set D
  · simp [out v o]
  obtain ⟨c, e⟩ := h.turn 0 (s v - m)
  rw [zero_add, h.zero, zero_add] at e
  have inside : (v i + c * T : ℝ) ∈ Ico (lo + x (s v - m : ℤ)) (hi + x (s v - m : ℤ)) := by
    rw [e]; push_cast; constructor <;> linarith [(strip v).1, (strip v).2, mul_nonneg m.cast_nonneg p.le, mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) p.le]
  simp only [Finset.sum_apply, Pi.mul_apply]
  rw [Fintype.sum_eq_single ((s v - m : ℤ) : ZMod n) fun j n => mul_eq_zero_of_right _ (indicator_of_notMem (n ·.1.symm) _),
    indicator_of_mem (show v ∈ E _ from ⟨rfl, (h.first _).2 ▸ ⟨⟨c, inside⟩, o⟩⟩), markAt_eq (by linarith) c inside, e, Pi.one_apply, mul_one, mul_assoc, ← AddChar.map_add_eq_mul]
  exact congrArg (_ * u ·) (by push_cast; ring)

theorem coker {a : Deg H} (le : (a + (3 * t : ℝ) • (U + V)).1 ≤ C.deg D) (pos : 0 ≤ U.1 ∧ 0 ≤ V.1) (q : (C.mod W).obj D ⟶ O)
    (z : ∀ j, Piece.map W (F j) C D (weights Z (markAt T u i lo hi (x j))) ≫ q = 0) : rank (by' W a _ 1 ≫ C.proj W D ≫ q) ≤ 2 ^ n * η := by
  obtain ⟨⟨k, lt, α, β⟩, s, strip⟩ := And.intro h.exists_steps h.exists_strip
  have coord := h.coord
  have p : (0 : ℝ) < t := mod_cast h.pos
  have mem j : weights Z (markAt T u i lo hi (x j)) ∈ Y.wideSec ↑(C.deg D - (F j).deg D) := h.coord.markAt _ (by rw [h.third, (h.first j).1]; module)
  have up : weights Z (fun v => u (v i - s v * t)) ∈ Y.wideSec ↑(C.deg D - (δ + (k * t : ℝ) • U)) :=
    coord (x := lo) (y := hi - k * t) (fun v => .inr ⟨_, by push_cast; constructor <;> linarith [(strip v).1, (strip v).2], rfl⟩) (by rw [h.third]; module)
  have down : weights Z (fun v => u (-(v i - s v * t))) ∈ Y.wideSec ↑(δ + (k * t : ℝ) • U - a) := Summit.Model.Over.wideSec_mono (fun y => by
      replace le := (h.third ▸ le) y
      simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at le ⊢
      linarith only [le, mul_le_mul_of_nonneg_right β (pos.1 y), mul_nonneg p.le (pos.1 y), mul_nonneg p.le (pos.2 y)])
    (coord (x := -lo - t) (y := -lo) (fun v => .inr ⟨_, by push_cast; constructor <;> linarith [(strip v).1, (strip v).2], rfl⟩) rfl)
  have cut {c A} (m : weights Z A ∈ Y.wideSec ↑(C.deg D - c)) : by' W c _ (weights Z ((C.set D).indicator 1 * A)) ≫ C.proj W D ≫ q = by' W c _ (weights Z A) ≫ C.proj W D ≫ q := by
    rw [map_mul, ← by_by_assoc W m (indicator_mem ..), ← Piece.proj_incl_assoc, Piece.incl_proj_assoc]
  rw [show (1 : Y.flat.Fn) = weights Z (fun v => u (v i - s v * t)) * weights Z fun v => u (-(v i - s v * t)) by
    simp only [← map_mul, Pi.mul_def, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, ← Pi.one_def, map_one], ← by_by_assoc W down up, ← cut up]
  exact (rank_comp_le_right ..).trans (h.fills lt α strip (fun _ m => indicator_of_notMem m _) (fun j => map_mul (weights Z) .. ▸ Y.wide.mul_mem_sub (mem j) (indicator_mem ..))
    (map_mul (weights Z) .. ▸ Y.wide.mul_mem_sub up (indicator_mem ..)) _ fun j => by rw [cut (mem j)]; simpa only [Piece.map, Category.assoc] using z j)

theorem count {k : ℕ} (lt : k < n) (w : hi - lo = (k + 1) * t) :
    ∑ j, (len (((F j).mod W).obj D) - len (((G j).mod W).obj D)) ≤ ‖weights Z ((C.set D).indicator 1)‖ * len (W.obj (δ + (k * t : ℝ) • U)) + n ^ 2 * η := by
  have p := h.pos; have e := h.period; rify at p e
  obtain ⟨_, _⟩ := h.ends
  have η0 := h.straight.nonneg
  obtain ⟨ℓ, eq⟩ : ∃ ℓ : ℝ → ℝ, ∀ (y : ℝ) a, a = δ + (y * t) • U → len (W.obj a) = ℓ y := ⟨_, fun _ _ e => congrArg (len <| W.obj ·) e⟩
  have row (y : ℝ) (l : -1 ≤ y) (m : y ≤ n) : δ + (y * t) • U ∈ Δ := h.row 0 (y * t) (by simp) (by rw [abs_le]; constructor <;> nlinarith) (by simp)
  have lens (k : ℕ) (l : k ≤ n) : ℓ 0 - ℓ (-1) ≤ ℓ k - ℓ (k - 1) + k * η ∧ ℓ 0 + k * (ℓ 0 - ℓ (-1)) ≤ ℓ k + k ^ 2 * η := by
    induction k with
    | zero => simp
    | succ k ih =>
      specialize ih (by omega); rify at l
      have z := k.cast_nonneg (α := ℝ)
      have := h.straight.len h.pos (row (k - 1) (by linarith) (by linarith)) (row k (by linarith) (by linarith)) (row (k + 1) (by linarith) l) (by module) (by module)
      simp only [eq _ _ rfl] at this
      push_cast; rw [add_sub_cancel_right]; constructor <;> linarith [mul_nonneg z η0]
  have norm {l m} w := inter_comm .. ▸ (isMean_weights Z).measure_inter_periodicSlab (T := T) (l := l) (h := m) (Nat.cast_pos.1 (show (0 : ℝ) < T by linarith)) h.other w
  have each j : len (((F j).mod W).obj D) - len (((G j).mod W).obj D) = ‖weights Z ((C.set D).indicator 1)‖ * ((hi - lo) / T * ℓ 0 - (hi - lo - t) / T * ℓ (-1)) := by
    rw [Piece.len_mod, Piece.len_mod, (h.first j).2, (h.second j).2, norm ⟨by linarith, by linarith⟩, norm ⟨by linarith, by linarith⟩,
      eq 0 _ ((h.first j).1.trans (by simp)), eq (-1) _ ((h.second j).1.trans (by module))]; ring
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left (lens k lt.le).2 (norm_nonneg (weights Z ((C.set D).indicator 1)))).trans ?_)
  · have := NeZero.ne (n : ℝ)
    simp only [each, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← e, w]; field_simp; ring
  rw [eq _ _ rfl, mul_add]; exact add_le_add le_rfl ((mul_le_of_le_one_left (by positivity) (GaussianFoundations.Laurent.rank_le_one _)).trans (by gcongr))

set_option maxHeartbeats 800000 in
theorem middle {k : ℕ} {D' lo' hi' a O'} (w : hi - lo = (k + 1) * t) (le : lo + t ≤ lo' ∧ hi' + t ≤ hi) (deg : a = δ + (hi' • U - lo' • V))
    (first : ∀ j, (F j).deg D' = δ ∧ (F j).set D' ⊆ periodicSlab T i (lo' + x j) (hi' + x j)) {α : ∀ j, ((G j).mod W).obj D ⟶ _} {β : ∀ j, ((G j).mod W).obj D ⟶ _}
    (incl : ∀ j, α j ≫ (F j).incl W D = (G j).incl W D ≫ by' W _ _ (scalar Z u 0) ∧ β j ≫ (F (j + 1)).incl W D = (G j).incl W D ≫ by' W _ _ (scalar Z u t))
    {e : ∀ j, ((F j).mod W).obj D' ⟶ _} (later : ∀ j, e j ≫ (F j).incl W D = (F j).incl W D' ≫ by' W _ _ 1) (g : ∀ j, O' ⟶ ((F j).mod W).obj D') (q : ∀ j, ((F j).mod W).obj D ⟶ O)
    (z : ∑ j, g j ≫ (F j).incl W D' ≫ by' W _ a (weights Z (markAt T u i lo' hi' (x j))) = 0) (comm : ∀ j, α j ≫ q j = β j ≫ q _) :
    rank (∑ j, g j ≫ e j ≫ q j) ≤ n * η + n ^ 2 * η + 2 ^ n * η := by
  classical
  have p := h.pos; have period := h.period; rify at p period
  obtain ⟨⟨_, _⟩, s, strip⟩ := And.intro h.ends h.exists_strip
  have coord := h.coord
  have lt : k < n := Nat.cast_lt.1 (lt_of_mul_lt_mul_right (by linarith) p.le)
  have short : hi ≤ lo + T := by linarith
  obtain ⟨A, eq⟩ : ∃ A, A = (C.set D).indicator fun v => u (-(v i - s v * t)) := ⟨_, rfl⟩
  have out v (m : v ∉ C.set D) : A v = 0 := eq ▸ indicator_of_notMem m _
  have one : (A * fun v => u (v i - s v * t)) = (C.set D).indicator 1 := funext fun v => by by_cases m : v ∈ C.set D <;> simp [eq, m, ← AddChar.map_add_eq_mul]
  have mem j {c} (deg : c = δ) : weights Z (A * markAt T u i lo hi (x j)) ∈ Y.wideSec ↑(δ + (k * t : ℝ) • U - c) := by
    refine coord (x := 0) (y := k * t) (fun v => ?_) (by rw [deg]; module)
    by_cases! m : v ∉ C.set D
    · simp [out v m]
    by_cases! o : v ∉ periodicSlab T i (lo + x j) (hi + x j)
    · simp [markAt, mark_zero o]
    obtain ⟨⟨c, inside⟩, c', e⟩ := And.intro o (h.turn 0 j.val)
    simp only [zero_add, Int.cast_natCast, ZMod.natCast_zmod_val, h.zero] at e
    obtain ⟨y, sum⟩ : ∃ y : ℤ, -(v i - s v * t) + (v i + c * T - x j) = y * t := ⟨s v + (c - c') * n - j.val, by rw [e, ← h.period]; push_cast; ring⟩
    refine .inr ⟨y * t, ?_, by rw [Pi.mul_apply, eq, indicator_of_mem m, markAt_eq short c inside, ← AddChar.map_add_eq_mul, sum]⟩
    rify at sum; push_cast
    have low : -1 < y := mod_cast lt_of_mul_lt_mul_right (b := -1) (c := (y : ℝ)) (by linarith only [sum, inside.1, (strip v).2]) p.le
    have high : y < k + 1 := mod_cast lt_of_mul_lt_mul_right (b := (y : ℝ)) (c := k + 1) (by linarith only [sum, inside.2, (strip v).1, w]) p.le
    exact ⟨mul_nonneg (by norm_cast) p.le, mul_le_mul_of_nonneg_right (mod_cast Int.lt_add_one_iff.1 high) p.le⟩
  have down : weights Z A ∈ Y.wideSec ↑(δ + (k * t : ℝ) • U - a) := coord (x := -lo') (y := k * t - hi') (fun v => (em' (v ∈ C.set D)).imp (out v) fun m =>
    ⟨-(v i - s v * t), by push_cast; constructor <;> linarith only [(strip v).1, (strip v).2, le, w], eq ▸ indicator_of_mem m _⟩) (by rw [deg]; module)
  simp only [← Category.assoc (g _) (e _)]
  refine rank_middle (.addRight 1) α β (fun j => (F j).incl W D ≫ by' W _ (δ + (k * t : ℝ) • U) (weights Z (A * markAt T u i lo hi (x j)))) q (fun j => ⟨?_, comm j⟩)
    (fun g e => (Finset.sum_le_card_nsmul _ _ η fun j _ => h.ker g (fun j => ?_) j).trans (by simp)) (by' W _ _ (weights Z (A * fun v => u (v i - s v * t)))) ?_
    (fun q z => h.fills lt w.ge strip out (fun j => mem j (h.first j).1) (one ▸ indicator_mem ..) q fun j => (Category.assoc ..).symm.trans (z j)) _ ?_
  · have a j' q l : scalar Z u q ∈ Y.wideSec ↑((F j').deg D - (G j).deg D) := h.coord.mem q t l (by rw [(h.first _).1, (h.second _).1]; module)
    have a₀ := a j 0 ⟨le_rfl, h.pos.le⟩; have a₁ := a (j + 1) t ⟨h.pos.le, le_rfl⟩
    have m := Y.wide.mul_mem_sub a₀ (mem j (h.first j).1); have n := Y.wide.mul_mem_sub a₁ (mem (j + 1) (h.first _).1)
    refine ((reassoc_of% (incl j).1) _).trans (.trans ?_ ((reassoc_of% (incl j).2) _).symm)
    dsimp only [Equiv.coe_addRight]
    rw [by_by W a₀ (mem _ (h.first j).1), by_by W a₁ (mem _ (h.first _).1)]
    simp only [scalar_eq, ← map_mul] at m n ⊢
    refine Piece.incl_congr W m n fun v o => ?_
    obtain ⟨⟨⟨m, o⟩, -⟩, k, e⟩ := And.intro ((h.second j).2 ▸ o) (h.turn j 1)
    simp only [Pi.mul_apply, mul_assoc, Int.cast_one] at e ⊢
    rw [markAt_eq short m ⟨by linarith only [o.1, p], o.2⟩, e, markAt_eq short (m + k) (by push_cast; constructor <;> linarith only [o.1, o.2, p]), ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    exact congrArg (_ * u ·) (by push_cast; ring)
  · rw [← (incl _).1, ← (incl _).2]; exact (reassoc_of% e j) _
  · have := rank_indicator (W := W) (Z := Z) (C.set D) (δ + (k * t : ℝ) • U) (δ + (k * t : ℝ) • U)
    rw [by_one, Category.comp_id, rank_id] at this; rw [one, this]; exact h.count lt w
  refine .trans ?_ ((z =≫ by' W a _ (weights Z A)).trans zero_comp)
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have mark : weights Z (markAt T u i lo' hi' (x j)) ∈ Y.wideSec ↑(a - (F j).deg D') := h.coord.markAt _ (by rw [deg, (first j).1]; module)
  simp only [Category.assoc]
  rw [reassoc_of% later, by_by W (Y.wide.one (by rw [(h.first j).1, (first j).1, sub_self]; rfl)) (mem j (h.first j).1), by_by W mark down, mul_one, ← map_mul]
  refine _ ≫= Piece.incl_congr W (mem j (first j).1) (map_mul (weights Z) .. ▸ Y.wide.mul_mem_sub mark down) fun v o => ?_
  obtain ⟨m, o⟩ := (first j).2 o
  rw [Pi.mul_apply, Pi.mul_apply, markAt_eq (by linarith only [short, le, p]) m o, markAt_eq short m (by constructor <;> linarith only [o.1, o.2, le, p])]

end IsTurn
end FormsAsCovers.Summit.Far.Line
