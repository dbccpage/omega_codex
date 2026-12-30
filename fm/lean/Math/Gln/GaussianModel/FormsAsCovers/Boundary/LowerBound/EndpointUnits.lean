import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.BumpFunctions
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.MassComparison

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Function Filter Topology
variable {n k l : ℕ} (c : Chain n) {s a b ρ R S : ℝ} {φ ψ : Test (Fin n) ℝ} {i j : Fin n} {x u v : Fin n → 𝔸} {F : Fin n → 𝔸 → ℝ} {f f' g : ℝ → ℝ}

def Born (k : ℕ) (s : ℝ) : Prop := ∀ i : Fin n, i < k → ∃ t ∈ c.fwd.stab s, IsVec i t

def HasIntegerLeadingCoords (k : ℕ) (s : ℝ) : Prop := ∀ j : Fin n, k ≤ j → ∀ x ∈ c.fwd.stab s, Integral x → (∀ l > j, x l ∈ null) → ∃ m : ℤ, x j - m ∈ null

structure Standard : Prop where
  ball (s : ℝ) : IsBall c.fwd.1 s
  bar (k : Fin n) : ∃ s, Born c (k + 1) s ∧ HasIntegerLeadingCoords c k s

variable (n) in
def splitProductTest (k : ℕ) (f g : ℝ → ℝ) : Test (Fin n) ℝ := product fun i => if i < k then f else g

variable (n) in
def cube : Test (Fin n) ℝ := splitProductTest n n chi chi

def cubeUpto (s : ℝ) : ℝ := c.upto s (cube n)

def Bar (ρ : ℝ) : Prop := ∀ k : Fin n, ∃ a b, a ≤ b ∧ Born c (k + 1) a ∧ HasIntegerLeadingCoords c k b ∧ ρ ≤ cubeUpto c b - cubeUpto c a

def diff (i : Fin n) (φ : Test (Fin n) ℝ) : Test (Fin n) ℝ := φ - Test.translate (Pi.single i 1) φ

def slabDiff (i : Fin n) : Test (Fin n) ℝ := diff i (splitProductTest n i chi (narrow 1))

def slabWave (j : Fin n) : Test (Fin n) ℝ := realModulation j (splitProductTest n (j + 1) chi (narrow 1))

variable {c}

theorem Born.mono (h : Born c k a) (le : a ≤ b) (lk : l ≤ k := by omega) : Born c l b :=
  fun i m => (h i (m.trans_le lk)).imp fun _ => .imp_left (c.stab_mono le ·)

theorem HasIntegerLeadingCoords.mono (h : HasIntegerLeadingCoords c k b) (le : a ≤ b) (lk : k ≤ l := by omega) : HasIntegerLeadingCoords c l a := fun j m x s => h j (lk.trans m) x (c.stab_mono le s)

theorem hasIntegerLeadingCoords_of_le (h : n ≤ k) : HasIntegerLeadingCoords c k s := fun j _ => by omega

theorem Born.blindIndependentOfFirstFactors_green (h : Born c k a) (b) : BlindIndependentOfFirstFactors (c.fwd.green a b) k := Lower.blindIndependentOfFirstFactors_of_invariant fun i l => (h i l).imp fun _ t => ⟨t.2, t.1 a b le_rfl⟩

theorem upto_le (h : IsBall c.fwd.1 s) (z : φ 0 = ψ 0) (le : ∀ x ∈ c.fwd.stab s, φ x ≤ ψ x) : c.upto s φ ≤ c.upto s ψ := by
  rw [← sub_nonneg, ← map_sub]
  refine le_of_tendsto (c.tendsto_upto_atBot (φ := ψ - φ) (by simp [z])) ((eventually_le_atBot s).mono fun a l => sub_nonneg.1 ?_)
  rw [c.upto_sub l]
  exact integral_nonneg_of_ae ((h.1 a).mono fun x m => sub_nonneg.2 (le x m))

theorem upto_eq (h : IsBall c.fwd.1 s) (e : ∀ x ∈ c.fwd.stab s, φ x = ψ x) : c.upto s φ = c.upto s ψ :=
  (upto_le h (e 0 (zero_mem _)) (e · · |>.le)).antisymm (upto_le h (e 0 (zero_mem _)).symm (e · · |>.ge))

theorem upto_le_G (z : ∫ x, φ x = 0) (h : ∀ b, 0 ≤ ∫ x, φ x ∂c.fwd.green s b) : c.upto s φ ≤ c.G φ :=
  ge_of_tendsto (c.tendsto_upto_atTop z) ((eventually_ge_atTop s).mono fun b l => sub_nonneg.1 (c.upto_sub l φ ▸ h b))

theorem G_eq_upto (z : ∫ x, φ x = 0) (h : ∀ b, ∫ x, φ x ∂c.fwd.green s b = 0) : c.G φ = c.upto s φ :=
  le_antisymm (by simpa using upto_le_G (c := c) (s := s) (φ := -φ) (by simp [integral_neg, z]) (by simp [integral_neg, h])) (upto_le_G z (h · |>.ge))

theorem green_sub : ∫ x, (φ - ψ) x ∂c.fwd.green a b = (∫ x, φ x ∂c.fwd.green a b) - ∫ x, ψ x ∂c.fwd.green a b :=
  integral_sub (c.fwd.integrable ..) (c.fwd.integrable ..)

theorem integral_sub_translate (u) (φ : Test (Fin n) ℝ) : ∫ x, (φ - Test.translate u φ) x = 0 :=
  (integral_sub φ.integrable (Test.translate u φ).integrable).trans (sub_eq_zero.2 (integral_sub_right_eq_self φ u).symm)

theorem translate_le (e : ∀ x, φ (-x) = φ x) (d : ∀ ξ, 0 ≤ Test.mirror φ ξ) (u) : 0 ≤ ∫ x, (φ - Test.translate u φ) x ∂c.fwd.green a b :=
  (c.isTransform a b).nonneg fun ξ _ => by
    rw [map_sub, Test.sub_apply, Bars.mirror_translate_even e, sub_nonneg]
    exact mul_le_of_le_one_left (d ξ) ((Complex.re_le_norm _).trans (by simp))

theorem strictMono_upto (p : ∀ x, 0 ≤ φ x) (z : φ 0 = 1) : StrictMono (c.upto · φ) :=
  fun _ _ l => sub_pos.1 (c.upto_sub l.le φ ▸ Bars.integral_green_pos c l p (by simp [z]))

theorem test_integral_pos (p : ∀ x, 0 ≤ φ x) (z : φ 0 = 1) : 0 < ∫ x, φ x :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) φ.continuous φ.integrable p (by simp [z])

theorem surjective_upto (p : ∀ x, 0 ≤ φ x) (z : φ 0 = 1) : Surjective (c.upto · φ) :=
  (c.continuous_upto φ).surjective (c.tendsto_upto_atTop_atTop (test_integral_pos p z)) (c.tendsto_upto_atBot_atBot (by simp [z]))

theorem IsEvenBump.areEvenBumps_ite (p : IsEvenBump R f) (q : IsEvenBump S g) (k : ℕ) : AreEvenBumps fun i : Fin n => if i < k then f else g := fun i => by
  dsimp only; split_ifs; exacts [⟨_, p⟩, ⟨_, q⟩]

theorem splitProductTest_apply (p : IsEvenBump R f) (q : IsEvenBump S g) (x) : splitProductTest n k f g x = ∏ i : Fin n, lift (if i < k then f else g) (x i) := (p.areEvenBumps_ite q k).apply x

theorem tiled_lift_ite (p : Tile (lift f)) (q : IsEvenBump S g) (le : l ≤ k) : Tiled l fun i : Fin n => lift (if i < k then f else g) :=
  ⟨fun i => by split_ifs; exacts [p.nice, q.nice], fun a => by simpa [a.trans_le le]⟩

theorem cube_apply (x) : cube n x = ∏ i, lift chi (x i) := by simp [cube, splitProductTest_apply isEvenBump_chi isEvenBump_chi]

theorem cube_nonneg (x) : 0 ≤ cube n x := (isEvenBump_chi.areEvenBumps_ite isEvenBump_chi n).nonneg x

@[simp] theorem cube_zero : cube n 0 = 1 := by simp [cube_apply, lift]

theorem strictMono_cubeUpto : StrictMono (cubeUpto c) := strictMono_upto cube_nonneg cube_zero

variable (c) in
theorem surjective_cubeUpto : Surjective (cubeUpto c) := surjective_upto cube_nonneg cube_zero

theorem Born.congr {R'} (h : Born c k a) (p : IsEvenBump R f) (p' : IsEvenBump R' f') (q : IsEvenBump S g) (t : Tile (lift f)) (t' : Tile (lift f')) (iu : Integral u) (iv : Integral v)
    (e : ∀ j : Fin n, k ≤ j → v j - u j ∈ null) (b) :
    ∫ x, splitProductTest n k f g (x - u) ∂c.fwd.green a b = ∫ x, splitProductTest n k f' g (x - v) ∂c.fwd.green a b := by
  simp only [splitProductTest_apply p q, splitProductTest_apply p' q, sub_eq_neg_add]
  exact h.blindIndependentOfFirstFactors_green b ((tiled_lift_ite t q le_rfl).shift (s := -u) (neg_mem <| iu ·)) ((tiled_lift_ite t' q le_rfl).shift (s := -v) (neg_mem <| iv ·)) fun j l =>
    funext fun x => by simpa [l.not_gt] using q.nice.congr (by simpa [neg_add_eq_sub] using e j l)

theorem isVec_single (i : Fin n) : IsVec i (Pi.single i 1) :=
  ⟨fun j => by by_cases e : j = i <;> simp [e], by simp, fun j l => by simp [l.ne']⟩

theorem IsVec.sub_mem (a : IsVec i u) (b : IsVec i v) (l : i ≤ j) : u j - v j ∈ null := by
  obtain rfl | l := l.eq_or_lt
  exacts [by simpa using null.sub_mem a.one b.one, null.sub_mem (a.zero j l) (b.zero j l)]

theorem integral_zero' : Integral (0 : Fin n → 𝔸) := fun _ => zero_mem _

theorem Born.diff (h : Born c (i + 1) a) (p : IsEvenBump R f) (q : IsEvenBump S g) (t : Tile (lift f)) (b) : ∫ x, diff i (splitProductTest n i f g) x ∂c.fwd.green a b = 0 := by
  obtain ⟨u, m, v⟩ := h i (by simp)
  rw [Lower.diff, green_sub, sub_eq_zero, ← integral_translate_of_map (m a b le_rfl)]
  exact (h.mono (l := i) le_rfl).congr p p q t t v.int (isVec_single i).int (fun j l => (isVec_single i).sub_mem v l) b

def Interp (f : 𝔸 → ℝ) : Prop := ∀ m : ℤ, f m = if m = 0 then 1 else 0

theorem IsEvenBump.interp (p : IsEvenBump 1 f) (z : f 0 = 1) : Interp (lift f) := fun m => by
  rw [lift_of_int (by simp)]
  split_ifs with e
  · simpa [e]
  · exact by_contra fun a => e (Int.abs_lt_one_iff.1 (by have := p.lt a; simp at this; exact_mod_cast this))

theorem Interp.null {f : 𝔸 → ℝ} {x : 𝔸} (h : Interp f) (l : Level f) (z : f x ≠ 0) : (∃ m : ℤ, x - m ∈ null) → x ∈ null
  | ⟨m, e⟩ => by rw [l.congr e, h] at z; simp_all

theorem Interp.one {f : 𝔸 → ℝ} {x : 𝔸} (h : Interp f) (l : Level f) (m : x ∈ Lower.null) : f x = 1 := (l.congr (by simpa)).trans (h 0)

theorem integral_of_prod (l : ∀ i, Level (F i)) (z : ∏ i, F i (x i) ≠ 0) : Integral x :=
  fun i => by_contra fun m => z (Finset.prod_eq_zero (Finset.mem_univ i) ((l i).int m))

theorem HasIntegerLeadingCoords.high (h : HasIntegerLeadingCoords c k s) (m : x ∈ c.fwd.stab s) (l : ∀ i, Level (F i)) (p : ∀ i : Fin n, k ≤ i → Interp (F i)) (z : ∏ i, F i (x i) ≠ 0) (j : Fin n) :
    k ≤ j → x j ∈ null := by
  induction j using WellFoundedGT.induction with | _ j ih
  exact fun a => (p j a).null (l j) (Finset.prod_ne_zero_iff.1 z j (by simp)) (h j a x m (integral_of_prod l z) fun i b => ih i b (by omega))

theorem HasIntegerLeadingCoords.prod_eq {G : Fin n → 𝔸 → ℝ} (h : HasIntegerLeadingCoords c k s) (m : x ∈ c.fwd.stab s) (l : ∀ i, Level (F i)) (l' : ∀ i, Level (G i))
    (p : ∀ i : Fin n, k ≤ i → Interp (F i)) (q : ∀ i : Fin n, k ≤ i → Interp (G i)) (e : ∀ i : Fin n, i < k → F i = G i) : ∏ i, F i (x i) = ∏ i, G i (x i) := by
  by_cases z : ∀ j : Fin n, k ≤ j → x j ∈ null
  · exact Finset.prod_congr rfl fun i _ => (lt_or_ge i.1 k).elim (by simp [e i ·]) fun a => by rw [(p i a).one (l i) (z i a), (q i a).one (l' i) (z i a)]
  · rw [not_not.1 (mt (h.high m l p) z), not_not.1 (mt (h.high m l' q) z)]

theorem interp_chi : Interp (lift chi) := isEvenBump_chi.interp chi_zero

theorem interp_narrow : Interp (lift (narrow 1)) := (isEvenBump_narrow one_pos).interp (narrow_zero one_pos)

theorem HasIntegerLeadingCoords.integral_of_splitProductTest_ne_zero (h : HasIntegerLeadingCoords c k s) (m : x ∈ c.fwd.stab s) (p : IsEvenBump R f) (z : splitProductTest n k f (narrow 1) x ≠ 0) :
    Integral x ∧ ∀ j : Fin n, k ≤ j → x j ∈ null := by
  rw [splitProductTest_apply p (isEvenBump_narrow one_pos)] at z
  have l (i : Fin n) := (p.areEvenBumps_ite (isEvenBump_narrow one_pos) k i).choose_spec.nice.1
  exact ⟨integral_of_prod l z, h.high m l (fun i a => by simpa [a.not_gt] using interp_narrow) z⟩

theorem null_of_lt {y : 𝔸} (l : |y.1| < 1) : (∃ m : ℤ, y - m ∈ null) → y ∈ null := fun ⟨m, e⟩ => by
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by rw [sub_eq_zero.1 (mem_null.1 e).1] at l; simp at l; exact_mod_cast l)
  simpa using e

theorem HasIntegerLeadingCoords.small (h : HasIntegerLeadingCoords c k s) (m : x ∈ c.fwd.stab s) (int : Integral x) (near : ∀ j : Fin n, k ≤ j → |(x j).1| < 1) (j : Fin n) : k ≤ j → x j ∈ null := by
  induction j using WellFoundedGT.induction with | _ j ih
  exact fun l => null_of_lt (near j l) (h j l x m int fun k a => ih k a (by omega))

theorem HasIntegerLeadingCoords.isVec (h : HasIntegerLeadingCoords c i s) (m : x ∈ c.fwd.stab s) (int : Integral x) (near : ∀ j ≥ i, |((x - Pi.single i 1 : Fin n → 𝔸) j).1| < 1) : IsVec i x :=
  have z := (h.mono (l := i + 1) le_rfl).small m int fun j (l : i < j) => by simpa [l.ne'] using near j l.le
  have ⟨k, e⟩ := h i le_rfl x m int z
  ⟨int, null_of_lt (by simpa using near i le_rfl) ⟨k - 1, by simpa⟩, z⟩

namespace Standard
variable (h : Standard c)
include h

theorem total_eq (B : Born c k a) (A : HasIntegerLeadingCoords c k b) (t : Tiled k F) (p : ∀ i : Fin n, k ≤ i → Interp (F i)) :
    total (c.fwd.green a b) F = ∫ x, cube n x ∂c.fwd.green a b := by
  have t' : Tiled k fun i : Fin n => if i < k then lift chi else F i :=
    ⟨fun i => by split_ifs; exacts [tile_chi.nice, t.1 i], fun a => by simpa [a] using tile_chi⟩
  rw [B.blindIndependentOfFirstFactors_green b t t' (by simp +contextual [not_lt.2])]
  exact integral_congr_ae (((h.ball b).1 a).mono fun x m => .trans (A.prod_eq m (t'.1 · |>.1) (fun _ => tile_chi.nice.1)
    (fun i a => by simpa [a.not_gt] using p i a) (fun _ _ => interp_chi) (by simp +contextual)) (cube_apply x).symm)

theorem upto_eq (e : ∀ x, φ x = ∏ i, F i (x i)) (p : ∀ i, Interp (F i)) (t : Tiled k F) (A : HasIntegerLeadingCoords c k s) : c.upto s φ = cubeUpto c s := by
  induction k generalizing s with
  | zero =>
    refine Lower.upto_eq (h.ball s) fun x m => ?_
    rw [e, cube_apply]
    exact A.prod_eq m (t.1 · |>.1) (fun _ => tile_chi.nice.1) (fun i _ => p i) (fun _ _ => interp_chi) (by simp)
  | succ k ih =>
    replace ih {s} := @ih s (t.mono k.le_succ)
    obtain l | l := le_or_gt n k
    · exact ih (hasIntegerLeadingCoords_of_le l)
    obtain ⟨r, B, C⟩ := h.bar ⟨k, l⟩
    obtain l | l := le_total s r
    · exact ih (C.mono l le_rfl)
    have := h.total_eq B A t fun i _ => p i
    simp only [total, ← e, ← c.upto_sub l] at this
    have := ih C
    unfold cubeUpto at *; linarith

theorem upto_productBump_eq_cubeUpto (A : HasIntegerLeadingCoords c k s) : c.upto s (splitProductTest n k chi (narrow 1)) = cubeUpto c s :=
  h.upto_eq (splitProductTest_apply isEvenBump_chi (isEvenBump_narrow one_pos)) (fun i => by split_ifs; exacts [interp_chi, interp_narrow]) (tiled_lift_ite tile_chi (isEvenBump_narrow one_pos) le_rfl) A

omit h in
theorem _root_.FormsAsCovers.Boundary.Lower.translate_zero (p : IsEvenBump R f) (q : IsEvenBump S g) (l : S ≤ 1) : Test.translate (Pi.single i 1) (splitProductTest n i f g) 0 = 0 := by
  rw [Test.translate_apply, splitProductTest_apply p q]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by_contra fun z => by simpa using (q.lt (x := -1) (by simpa using (lift_ne_zero.1 z).2)).trans_le l)

theorem slabDiff_le (B : Born c (i + 1) s) : c.G (slabDiff i) ≤ cubeUpto c s := by
  wlog A : HasIntegerLeadingCoords c i s generalizing s
  · obtain ⟨r, a, b⟩ := h.bar i
    exact (this a b).trans (strictMono_cubeUpto.monotone (le_of_not_ge fun l => A (b.mono l)))
  have q := isEvenBump_narrow one_pos
  rw [G_eq_upto (φ := slabDiff i) (integral_sub_translate ..) (B.diff isEvenBump_chi q tile_chi), ← h.upto_productBump_eq_cubeUpto A]
  exact upto_le (h.ball s) (sub_eq_self.2 (translate_zero isEvenBump_chi q le_rfl)) fun x _ => sub_le_self _ ((isEvenBump_chi.areEvenBumps_ite q i).nonneg _)

theorem born_succ (B : Born c i s) (l : c.G (slabDiff i) < cubeUpto c s) : Born c (i + 1) s := by
  obtain ⟨r, a, b⟩ := h.bar i
  obtain le | le := le_total r s
  · exact a.mono le
  have A : HasIntegerLeadingCoords c i s := b.mono le
  have q := isEvenBump_narrow one_pos
  suffices ∃ t ∈ c.fwd.stab s, IsVec i t from fun j m => (Nat.lt_succ_iff_lt_or_eq.1 m).elim (B j) (Fin.ext · ▸ this)
  contrapose! l
  refine le_trans (le_of_eq ?_) (upto_le_G (s := s) (integral_sub_translate ..) fun b => ?_)
  · refine (h.upto_productBump_eq_cubeUpto A).symm.trans (Lower.upto_eq (h.ball s) fun x m => .symm (sub_eq_self.2 (by_contra fun z => l x m ?_)))
    simp only [Test.translate_apply, splitProductTest_apply isEvenBump_chi q, ← ne_eq, Finset.prod_ne_zero_iff, lift_ne_zero, Finset.mem_univ, true_imp_iff] at z
    exact A.isVec m (fun j => by simpa using add_mem (z j).1 ((isVec_single i).int j)) fun j a => q.lt (by simpa [a.not_gt] using (z j).2)
  have e {u} (m : Integral u) := B.congr isEvenBump_chi isEvenBump_two_wide q tile_chi tile_wide m m (by simp) b
  have w := isEvenBump_two_wide.areEvenBumps_ite (n := n) q i
  have := translate_le (c := c) (a := s) (b := b) (φ := splitProductTest n i wide (narrow 1)) w.even
    (w.definite fun i => by split_ifs; exacts [definite_wide, definite_narrow one_pos]) (Pi.single i 1)
  have e0 := e integral_zero'
  simp only [sub_zero] at e0
  rw [slabDiff, diff]
  rw [green_sub] at this ⊢
  simpa only [Test.translate_apply, e0, e (isVec_single i).int]

omit h in
theorem _root_.FormsAsCovers.Boundary.Lower.integral_modulation_productBump {μ} (p : IsEvenBump R f) (q : IsEvenBump S g) : ∫ x, realModulation j (splitProductTest n (j + 1) f g) x ∂μ =
    total μ (update (fun i : Fin n => lift (if i.1 < j + 1 then f else g)) j fun x => (char x).re * lift f x) := by
  congr with x
  rw [prod_update, realModulation_apply, splitProductTest_apply p q, Fintype.prod_eq_mul_prod_compl j]; simp [mul_assoc]

theorem le_slabWave (A : HasIntegerLeadingCoords c j s) : cubeUpto c s ≤ c.G (slabWave j) := by
  wlog B : Born c (j + 1) s generalizing s
  · obtain ⟨r, a, b⟩ := h.bar j
    exact (strictMono_cubeUpto.monotone (le_of_not_ge fun l => B (a.mono l))).trans (this b a)
  have q := isEvenBump_narrow one_pos
  have A' : HasIntegerLeadingCoords c (j + 1) s := A.mono le_rfl
  refine le_trans (le_of_eq ?_) (upto_le_G (s := s) (integral_realModulation level_product) fun b => ?_)
  · refine (h.upto_productBump_eq_cubeUpto A').symm.trans (Lower.upto_eq (h.ball s) fun x m => ?_)
    change _ = realModulation j (splitProductTest n _ _ _) x
    by_cases z : splitProductTest n (j + 1) chi (narrow 1) x = 0
    · simp [z]
    have ⟨i, e⟩ := A'.integral_of_splitProductTest_ne_zero m isEvenBump_chi z
    simp [(char_eq_one (i j)).2 (A j le_rfl x m i e)]
  have B' : Born c j s := B.mono le_rfl
  obtain ⟨t, m, v⟩ := B j (by simp)
  have l {x y} (h : x - y ∈ null) : (char x).re = (char y).re := by rw [char_congr h]
  refine ((c.isTransform s b).nonneg (φ := realModulation j (splitProductTest n (j + 1) wide (narrow 1))) fun ξ _ => mirror_modulation_nonneg
    ((isEvenBump_two_wide.areEvenBumps_ite q _).definite fun i => by split_ifs; exacts [definite_wide, definite_narrow one_pos]) ξ).trans_eq (.trans ?_ (integral_modulation_productBump isEvenBump_chi q).symm)
  have N := tile_chi.nice.mul (by fun_prop) l
  rw [integral_modulation_productBump isEvenBump_two_wide q, (B'.blindIndependentOfFirstFactors_green b).twisted (tiled_lift_ite tile_wide q (by simp)) (m s b le_rfl) v (by fun_prop) l
    (fun x => by rw [char_add, ← Int.cast_one, char_int, one_mul]) tile_wide tile_chi]
  refine B'.blindIndependentOfFirstFactors_green b ((tiled_lift_ite tile_wide q (by simp)).update N) ((tiled_lift_ite tile_chi q (by simp)).update N) fun i a => ?_
  by_cases e : i = j
  · simp [e]
  · simp only [update_of_ne e, show ¬i.1 < j + 1 by omega, ite_false]

theorem survives_of_survives_succ_of_cubeUpto_lt (A : HasIntegerLeadingCoords c (j + 1) s) (l : cubeUpto c s < c.G (slabWave j)) : HasIntegerLeadingCoords c j s := by
  obtain ⟨r, a, b⟩ := h.bar j
  obtain le | le := le_total s r
  · exact b.mono le
  intro i ij x m int z
  obtain e | ij := ij.eq_or_lt.symm
  · exact A i e x m int z
  obtain rfl := Fin.ext ij
  have q := isEvenBump_narrow one_pos
  refine (char_eq_one (int j)).1 (by_contra fun ne => l.not_ge ?_)
  obtain ⟨t, mt, v⟩ := a j (by simp)
  rw [G_eq_upto (φ := slabWave j) (s := s) (integral_realModulation level_product) fun b => (integral_modulation_productBump isEvenBump_chi q).trans
    (((a.mono (l := j) le).blindIndependentOfFirstFactors_green b).dead (tiled_lift_ite tile_chi q (by simp)) v (mt s b le) (m s b le_rfl) int z ne tile_chi), ← h.upto_productBump_eq_cubeUpto A]
  refine upto_le (h.ball s) (by simp [slabWave, char]) fun x _ => ?_
  rw [slabWave, realModulation_apply]
  exact mul_le_of_le_one_left ((isEvenBump_chi.areEvenBumps_ite q _).nonneg x) ((Complex.re_le_norm _).trans (by simp [char]))

theorem le_of_bar (b : Bar c ρ) (l : i ≤ j) : ρ ≤ c.G (slabWave j - slabDiff i) := by
  obtain ⟨a, b, -, B, A, le⟩ := b i
  linarith [map_sub c.G (slabWave j) (slabDiff i), h.slabDiff_le B, h.le_slabWave (j := j) (A.mono le_rfl)]

end Standard

variable (c) in
structure Paired (I J : Set (Fin n)) : Prop where
  born {i : Fin n} {s : ℝ} : i ∉ I → Born c i s → Born c (i + 1) s
  alive {j : Fin n} {s : ℝ} : j ∉ J → HasIntegerLeadingCoords c (j + 1) s → HasIntegerLeadingCoords c j s

theorem Standard.bar_of {I J} (h : Standard c) (p : Paired c I J) (z : 0 ≤ ρ) (l : ∀ i ∈ I, ∀ j ∈ J, i ≤ j → ρ < c.G (slabWave j - slabDiff i)) : Bar c ρ := fun k => by
  obtain ⟨t, lo, hi⟩ := Set.Finite.exists_between' (Set.toFinite ((fun i => c.G (slabDiff i)) '' {i ∈ I | i ≤ k})) (Set.toFinite ((fun j => c.G (slabWave j) - ρ) '' {j ∈ J | k ≤ j})) (by
    rintro _ ⟨i, a, rfl⟩ _ ⟨j, b, rfl⟩
    have := l i a.1 j b.1 (a.2.trans b.2)
    rw [map_sub] at this; linarith)
  obtain ⟨a, rfl⟩ := surjective_cubeUpto c t
  obtain ⟨b, e⟩ := surjective_cubeUpto c (cubeUpto c a + ρ)
  have B (m) (le : m ≤ k.1 + 1) : Born c m a := by
    induction m with
    | zero => simp [Born]
    | succ m ih =>
      by_cases i : ⟨m, by omega⟩ ∈ I
      exacts [h.born_succ (i := ⟨m, _⟩) (ih (by omega)) (lo _ ⟨_, ⟨i, Nat.le_of_succ_le_succ le⟩, rfl⟩), p.born i (ih (by omega))]
  have A (m) (le : m ≤ n) : k ≤ m → HasIntegerLeadingCoords c m b := by
    induction le using Nat.decreasingInduction with
    | self => exact fun _ => hasIntegerLeadingCoords_of_le le_rfl
    | of_succ m lt ih =>
      intro le
      by_cases j : ⟨m, lt⟩ ∈ J
      exacts [h.survives_of_survives_succ_of_cubeUpto_lt (j := ⟨m, lt⟩) (ih (by omega)) (by linarith [hi _ ⟨_, ⟨j, le⟩, rfl⟩]), p.alive j (ih (by omega))]
  exact ⟨a, b, strictMono_cubeUpto.le_iff_le.1 (by linarith), B _ le_rfl, A k k.2.le le_rfl, by linarith⟩

theorem Standard.period (h : Standard c) (s) : cubeUpto c (c.fwd.scale 2⁻¹ s) = cubeUpto c s + c.anomaly 2 := by
  have half (x : 𝔸) : ((2⁻¹ : ℚ) • x).2 ∈ Zhat ↔ x.2 ∈ multiples 2 := (mem_multiples_iff two_ne_zero).symm
  have odd (x : 𝔸) : x.2 ∈ Zhat → ((1 + x).2 ∈ multiples 2 ↔ x.2 ∉ multiples 2) := fun i => by
    obtain ⟨m, a⟩ := exists_int_sub_mem (mem_multiples_one.2 i) two_ne_zero
    have e (k : ℤ) : k + x.2 ∈ multiples 2 ↔ 2 ∣ k + m := by
      rw [← add_mem_cancel_right (neg_mem (show _ ∈ multiples 2 from by simpa using a : x.2 - m ∈ _)),
        show k + x.2 + -(x.2 - m) = algebraMap ℚ 𝔸f (k + m : ℤ) by simp, algebraMap_mem_multiples]
      exact exists_congr fun _ => by rw [eq_comm]; norm_cast
    have := e 0; have := e 1; simp_all; omega
  have lev {S} (c : Continuous S) : Level fun x : 𝔸 => lift S ((2⁻¹ : ℚ) • x) := by
    refine ⟨(level_lift c).1.comp (continuous_const_smul _), fun a => by_contra fun z => a (int_of_even ((half _).1 (lift_ne_zero.1 z).1)), fun {x y} a => ?_⟩
    classical exact if_congr (by simpa only [half, Prod.snd_sub, sub_add_cancel] using add_mem_cancel_left (y := y.2) (mem_null.1 a).2) (by simp [sub_eq_zero.1 (mem_null.1 a).1]) rfl
  have L := lev Real.smoothTransition.continuous
  have L' := L.shift (y := 1) (one_mem _)
  have T : Tile fun x => lift chi ((2⁻¹ : ℚ) • x) := by
    refine ⟨fun x => lift Real.smoothTransition ((2⁻¹ : ℚ) • x) + lift Real.smoothTransition ((2⁻¹ : ℚ) • (1 + x)),
      ⟨⟨L.1.add L'.1, fun a => by rw [L.int a, L'.int a, add_zero], fun a => by rw [L.congr a, L'.congr a]⟩, 2, fun x i => ?_⟩, funext fun x => ?_⟩
    · have a := half x; have b := (half _).trans (odd x i)
      by_cases e : x.2 ∈ multiples 2 <;> simp only [e, not_true, not_false_iff, iff_true, iff_false] at a b <;> simp only [lift, a, b, ↓reduceIte] <;>
        constructor <;> intro l <;> simp [Rat.smul_def, Real.smoothTransition.zero_iff_nonpos] <;> linarith
    dsimp only
    rw [show (2⁻¹ : ℚ) • (1 + (1 + x)) = 1 + (2⁻¹ : ℚ) • x by module, add_comm, add_sub_add_right_eq_sub]
    generalize (2⁻¹ : ℚ) • x = x
    by_cases i : x.2 ∈ Zhat <;> simp [lift, i, chi, add_mem_cancel_left (one_mem Zhat)]
  have := h.upto_eq (s := s) (k := n) (φ := shrink 2⁻¹ (cube n)) (F := fun _ x => lift chi ((2⁻¹ : ℚ) • x)) (fun x => by rw [shrink_apply (by simp), cube_apply]; rfl)
    (fun _ m => ?_) ⟨fun _ => T.nice, fun _ => T⟩ (hasIntegerLeadingCoords_of_le le_rfl)
  · rw [← this, c.upto_shrink (by simp), anomaly_inv]; simp [cubeUpto]
  split_ifs with e
  · simp [e, lift]
  by_contra z
  obtain ⟨a, b⟩ := lift_ne_zero.1 z
  obtain ⟨k, f⟩ := algebraMap_mem_multiples (r := m).1 (by simpa using (half _).1 a)
  obtain rfl : 2 * k = m := mod_cast f
  have := isEvenBump_chi.lt b
  simp [Rat.smul_def] at this
  exact e (by rw [Int.abs_lt_one_iff.1 (mod_cast this : |k| < 1)]; rfl)

end FormsAsCovers.Boundary.Lower
