import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.FlagCoordinates
import Gln.GaussianModel.AllRanks.Chain.Blocks.RationalSubspaces

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology
variable {n k N : ℕ} {ε R : ℝ} {x y : Fin n → 𝔸} {i j : Fin n} {t : Fin n → Fin n → 𝔸} {O : Set (Fin n → 𝔸)} {H H' : Submodule ℚ (Fin n → 𝔸)}

theorem Std.cube (h : Std ε N i x) (l : ε ≤ 1) : x ∈ cube n 2 := ⟨h.int, fun j => by have := h.low j; have := h.high j; grind⟩

theorem isClopen_multiples {q : ℚ} (z : q ≠ 0) : IsClopen (multiples q : Set 𝔸f) := ⟨isCompact_multiples.isClosed, isOpen_multiples z⟩

theorem continuous_real_apply (j : Fin n) : Continuous (Y := ℝ) fun x : Fin n → 𝔸 => real x j := (continuous_apply j).fst

theorem continuous_finite_apply (j : Fin n) : Continuous fun x : Fin n → 𝔸 => finite x j := (continuous_apply j).snd

theorem Std.eventually (h : Std ε N i x) (z : N ≠ 0) : ∀ᶠ y in 𝓝 x, Std ε N i y := by
  filter_upwards [isClopen_integralPoints.2.mem_nhds h.int,
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun l => (continuous_real_apply j).abs.continuousAt.eventually (gt_mem_nhds (h.low j l)),
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun l =>
      ((continuous_sub_right (G := ℝ) _).comp (continuous_real_apply j)).abs.continuousAt.eventually (gt_mem_nhds (h.high j l)),
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun l =>
      ((continuous_finite_apply j).sub continuous_const).continuousAt.eventually_mem ((isOpen_multiples (Nat.cast_ne_zero.2 z)).mem_nhds (h.residue j l))]
    with y a b c d using ⟨a, b, c, d⟩

theorem isOpen_triangularExceptionalSet : IsOpen (triangularExceptionalSet n k) := by
  simp only [triangularExceptionalSet, ofPred_and, ofPred_forall, ofPred_exists, ofPred_or]
  exact isClopen_integralPoints.2.inter ((isOpen_iInter_of_finite fun j => isOpen_lt (continuous_real_apply j).abs continuous_const).inter (isOpen_iUnion fun j =>
    isOpen_const.inter ((isOpen_lt continuous_const (continuous_real_apply j).abs).union ((isClopen_multiples two_ne_zero).compl.2.preimage (continuous_finite_apply j)))))

variable (n) in
def dirty (k : ℕ) : Set (Fin n → 𝔸) :=
  cube n (2 * n + 1) ∩ {x | (∀ j : Fin n, k ≤ j → |real x j| ≤ 3 / 4) ∧ ∃ j : Fin n, k ≤ j ∧ (4⁻¹ ≤ |real x j| ∨ finite x j ∉ multiples 2)}

theorem isCompact_dirty : IsCompact (dirty n k) := (isCompact_cube _).inter_right <| by
  simp only [ofPred_and, ofPred_forall, ofPred_exists, ofPred_or]
  exact (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (continuous_real_apply j).abs continuous_const).inter (isClosed_iUnion_of_finite fun j =>
    isClosed_const.inter ((isClosed_le continuous_const (continuous_real_apply j).abs).union ((isClopen_multiples two_ne_zero).compl.1.preimage (continuous_finite_apply j))))

theorem triangularExceptionalSet_subset : triangularExceptionalSet n k ⊆ dirty n k := fun x ⟨a, b, j, l, d⟩ =>
  ⟨⟨a, fun j => by have := b j; have := n.cast_nonneg (α := ℝ); split_ifs at * <;> linarith⟩, fun j l => by simpa [l.not_gt] using (b j).le, j, l, d.imp_left le_of_lt⟩

def Fine (O : Set (Fin n → 𝔸)) (k : ℕ) (H : Submodule ℚ (Fin n → 𝔸)) : Prop := Disjoint (H : Set _) (O \ {0}) ∨ ∀ m ≥ k, Disjoint (H : Set _) (triangularExceptionalSet n m)

theorem Fine.mono {m} (h : Fine O k H) (l : k ≤ m) (s : H' ≤ H) : Fine O m H' := h.imp (.mono_left s) fun h i k => (h i (l.trans k)).mono_left s

def Bounds (O : Set (Fin n → 𝔸)) (N : ℕ) : Prop :=
  ∀ ⦃H : Submodule ℚ (Fin n → 𝔸)⦄ ⦃I : Finset (Fin n)⦄ ⦃t : Fin n → Fin n → 𝔸⦄ ⦃a : Fin n → ℝ⦄ ⦃y⦄, Disjoint (H : Set _) (O \ {0}) →
    (∀ i ∈ I, t i ∈ H ∧ t i ∈ cube n 2) → y ∈ H → y ∈ integralVectors₃ n → real y = ∑ i ∈ I, a i • real (t i) → ∃ m : Fin n → ℤ, N • y = ∑ i ∈ I, m i • t i

theorem eventually_bounds (o : O ∈ 𝓝 0) : ∀ᶠ N in divisible, Bounds O N := by
  obtain ⟨W, w, half⟩ := exists_nhds_half_neg o
  obtain ⟨F, -, cover⟩ := (isCompact_cube (n := n) (2 * n)).elim_nhds_subcover (fun v => {x | x - v ∈ W}) fun v _ =>
    (continuous_sub_right v).tendsto' v 0 (sub_self v) w
  filter_upwards [divisible_dvd F.card.factorial_ne_zero] with N d H I t a y no mt my int e
  let f (m : ℕ) := m • y - ∑ i ∈ I, ⌊m * a i⌋ • t i
  have mem (m) : f m ∈ cube n (2 * n) := ⟨sub_mem (nsmul_mem int _) (sum_mem fun i h => zsmul_mem (mt i h).2.1 _), fun j => by
    have : real (f m) j = ∑ i ∈ I, Int.fract (m * a i) * real (t i) j := by
      simp only [f, map_sub, map_nsmul, map_sum, map_zsmul, e]
      simp [-real_apply, -Int.self_sub_floor, Int.fract, sub_mul, Finset.mul_sum, mul_assoc]
    grw [this, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ 2 fun i h => by grw [abs_mul, (mt i h).2.2, Int.abs_fract, Int.fract_lt_one, one_mul],
      nsmul_eq_mul, I.card_le_univ, Fintype.card_fin, mul_comm]⟩
  choose v mv near using fun m => mem_iUnion₂.1 (cover (mem m))
  obtain ⟨p, q, lt, le, eq⟩ : ∃ p q, p < q ∧ q ≤ F.card ∧ v p = v q := by
    obtain ⟨p, hp, q, hq, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .range (F.card + 1)) (t := F) (by simp) fun m _ => mv m
    rw [Finset.mem_range_succ_iff] at hp hq
    exact ne.lt_or_gt.elim (⟨p, q, ·, hq, eq⟩) (⟨q, p, ·, hp, eq.symm⟩)
  have mH (m) : f m ∈ H := sub_mem (nsmul_mem my _) (sum_mem fun i h => zsmul_mem (mt i h).1 _)
  have z : f q - f p = 0 := not_not.1 fun z => no.notMem_of_mem_left (sub_mem (mH q) (mH p)) ⟨by simpa [eq] using half _ (near q) _ (near p), z⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  obtain ⟨s, rfl⟩ := (Nat.dvd_factorial (m := r) (by omega) (by omega)).trans d
  refine ⟨fun i => s * (⌊(p + r : ℕ) * a i⌋ - ⌊p * a i⌋), ?_⟩
  simp only [mul_smul (s : ℤ), ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib]
  simp only [f] at z
  linear_combination (norm := module) (s : ℤ) • z

theorem Bounds.eq_sum (b : Bounds O N) (z : N ≠ 0) (no : Disjoint (H : Set _) (O \ {0})) {I : Finset (Fin n)} (mt : ∀ i ∈ I, t i ∈ H ∧ t i ∈ cube n 2)
    (o : Fin n → ℤ) (tri : ∀ i ∈ I, ∀ j, o i ≤ o j → (finite (t i) j - if j = i then 1 else 0) ∈ multiples N) (my : y ∈ H) (int : y ∈ integralVectors₃ n)
    {a : Fin n → ℝ} (e : real y = ∑ i ∈ I, a i • real (t i)) : ∃ m : Fin n → ℤ, y = ∑ i ∈ I, m i • t i := by
  obtain ⟨m, e⟩ := b no mt my int e
  have mul {x} (h : x ∈ multiples 1) : N • x ∈ multiples N := by simpa only [mul_one, Nat.cast_smul_eq_nsmul] using smul_mem_multiples N h
  suffices ∀ i ∈ I, (N : ℤ) ∣ m i from ⟨fun i => m i / N, smul_right_injective _ (Nat.cast_ne_zero.2 z : (N : ℚ) ≠ 0) <| by
    simp only [Nat.cast_smul_eq_nsmul, e, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i h => by rw [← natCast_zsmul, smul_smul, Int.mul_ediv_cancel' (this i h)]⟩
  by_contra! bad
  obtain ⟨j, mj, max⟩ := (I.filter fun i => ¬(N : ℤ) ∣ m i).exists_max_image o (Finset.filter_nonempty_iff.2 bad)
  rw [Finset.mem_filter] at mj
  have s : ∑ i ∈ I, m i • (finite (t i) j - if j = i then 1 else 0) ∈ multiples N := sum_mem fun i h => by
    by_cases d : (N : ℤ) ∣ m i
    · rw [← Int.mul_ediv_cancel' d, mul_smul, natCast_zsmul]
      exact mul (zsmul_mem (sub_mem (mem_lattice.1 (mt i h).2.1 j) (by split_ifs <;> simp)) _)
    · exact zsmul_mem (tri i h j (max i (Finset.mem_filter.2 ⟨h, d⟩))) _
  have e := congrArg (finite · j) e
  simp only [map_nsmul, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply] at e
  simp only [smul_sub, Finset.sum_sub_distrib, ← e] at s
  obtain ⟨q, e⟩ := (algebraMap_mem_multiples (q := N) (r := m j)).1 (by simpa [mj.1] using sub_mem (mul (mem_lattice.1 int j)) s)
  exact mj.2 ⟨q, mod_cast e.symm⟩

namespace Flag
variable (F : Flag n k)

theorem co_sum {I : Finset (Fin n)} {a : Fin n → ℝ} (e : real x = ∑ i ∈ I, a i • real (t i)) (j) : F.co x j = ∑ i ∈ I, a i * F.co (t i) j := by
  simp [co, e]

theorem real_sub_le' (h : ∀ j, |real x j| ≤ R) (l : k ≤ j) : |real x j - F.co x j| ≤ 0.06 * R := by
  have := (abs_nonneg _).trans (h j)
  have := slack_pos n
  grw [F.real_eq, F.sum_sub, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ (3 * (4 * (n + 1)) ^ n * R * (2 * slack n)) fun i _ => by
    grw [abs_mul, F.coef_le fun j => F.real_eq x j ▸ h j, F.mat_high (by omega)], Finset.card_fin, nsmul_eq_mul]
  nth_grw 1 [le_add_of_nonneg_right (a := (n : ℝ)) zero_le_one]
  linear_combination 6 * R * slack_mul n

end Flag

theorem Fine.exact (f : Fine O j H) (b : Bounds O N) (z : N ≠ 0) (two : 2 ∣ N) (std : ∀ i ≤ j, Std (slack n) N i (t i)) (mt : ∀ i ≤ j, t i ∈ H) (mx : x ∈ H)
    (int : x ∈ integralVectors₃ n) {a : Fin n → ℝ} (e : real x = ∑ i ∈ .Iic j, a i • real (t i)) : ∃ m : ℤ, m = a j := by
  have s := slack_le' n
  let F : Flag n j := .of fun i l => (std i (le_of_lt l)).mono le_rfl two
  have top {x} {a : Fin n → ℝ} (e : real x = ∑ i ∈ .Iic j, a i • real (t i)) {i} (l : j ≤ i) : F.co x i = a j * F.co (t j) i := by
    refine (F.co_sum e i).trans (Finset.sum_eq_single_of_mem j (by simp) fun m h ne => ?_)
    have lt := (Finset.mem_Iic.1 h).lt_of_ne ne
    rw [show F.co (t m) = _ from F.co_t lt]; simp [(lt.trans_le l).ne']
  have near {i} (l : j ≤ i) : |F.co (t j) i - if i = j then 1 else 0| ≤ 0.2 := by
    have := F.real_sub_le' ((std j le_rfl).cube (by linarith)).2 l; have := (std j le_rfl).high i l; grind
  have nz : F.co (t j) j ≠ 0 := by have := near le_rfl; grind
  obtain no | no := f
  · obtain ⟨m, rfl⟩ := b.eq_sum z no (fun i h => ⟨mt i (Finset.mem_Iic.1 h), (std i (Finset.mem_Iic.1 h)).cube (by linarith)⟩) (·.1)
      (fun i h j l => (std i (Finset.mem_Iic.1 h)).residue j (by omega)) mx int e
    exact ⟨m j, mul_right_cancel₀ nz ((top (a := (m ·)) (by simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]) le_rfl).symm.trans (top e le_rfl))⟩
  have eq {i} (l : j ≤ i) : F.co (x - round (a j) • t j) i = (a j - round (a j)) * F.co (t j) i := by
    rw [map_sub, map_zsmul, Pi.sub_apply, top e l]; simp [sub_mul]
  have := F.co_eq_zero (G := H.toAddSubgroup) (j := j) (fun i l => mt i (le_of_lt l)) (no j le_rfl)
    (x := x - round (a j) • t j) ⟨H.sub_mem mx (zsmul_mem (mt j le_rfl) _), (integralVectors₃ n).sub_mem int ((integralVectors₃ n).zsmul_mem (std j le_rfl).int _)⟩ (fun i l => by
      grw [eq l, abs_mul, abs_sub_round]; have := near l; grind) le_rfl
  rw [eq le_rfl, mul_eq_zero_iff_right nz, sub_eq_zero] at this
  exact ⟨_, this.symm⟩

theorem prim_of_fine (b : Bounds O N) (z : N ≠ 0) (two : 2 ∣ N) (std : ∀ i : Fin n, i < k → Std (slack n) N i (t i))
    (f : ∀ j : Fin n, j < k → ∃ H, Fine O j H ∧ ∀ i ≤ j, t i ∈ H) : Prim k t := fun a supp int => by
  classical
  by_contra! bad
  obtain ⟨j, mj, max⟩ := (Finset.univ.filter fun i => ∀ m : ℤ, m ≠ a i).exists_max_image id (bad.imp (by simp))
  simp only [Finset.mem_filter_univ, id] at mj max
  have l : j < k := not_le.1 fun l => mj 0 (by simp [supp j l])
  obtain ⟨H, f, mt⟩ := f j l
  rw [← Finset.sum_add_sum_compl (.Iic j), add_mem_cancel_right (sum_mem fun i h => ?_)] at int
  · obtain ⟨m, e⟩ := f.exact b z two (fun i h => std i (by omega)) mt (sum_mem fun i h => H.smul_mem _ (mt i (Finset.mem_Iic.1 h))) int (a := (a ·))
      (by simp only [map_sum, map_smul, Rat.cast_smul_eq_qsmul])
    exact mj m (mod_cast e)
  obtain l | l := lt_or_ge i.1 k
  · obtain ⟨m, e⟩ := not_forall_not.1 fun e => Finset.mem_compl.1 h (Finset.mem_Iic.2 (max i e))
    rw [← e, Int.cast_smul_eq_zsmul]; exact zsmul_mem (K := integralVectors₃ n) (std i l).int _
  · simp [supp i l]

theorem exists_dual (Q : Fin n → Prop) (int : ∀ i, Q i → t i ∈ integralVectors₃ n)
    (prim : ∀ a : Fin n → ℚ, (∀ i, ¬Q i → a i = 0) → ∑ i, a i • t i ∈ integralVectors₃ n → ∀ i, ∃ m : ℤ, m = a i) :
    ∃ s : Fin n → Fin n → 𝔸f, ∀ i, Q i → s i ∈ lattice (Fin n) 1 ∧ ∀ j, Q j → s i ⬝ᵥ finite (t j) = if i = j then 1 else 0 := by
  classical
  let e := Fintype.equivFin (Subtype Q)
  obtain ⟨s, inv⟩ := exists_left_inverse (ι := Fin n) (.of fun i j => ⟨finite (t (e.symm j)) i, mem_lattice_one.1 (int _ (e.symm j).2) i⟩) fun a m => by
    choose m eq using prim (fun i => if h : Q i then a (e ⟨i, h⟩) else 0) (by simp +contextual) <| by
      rw [← Fintype.sum_of_injective (fun j => (e.symm j).1) (Subtype.val_injective.comp e.symm.injective) (fun j => a j • t (e.symm j)) _
        (fun i no => by simp [show ¬Q i from fun h => no ⟨e ⟨i, h⟩, by simp⟩]) fun j => by simp [(e.symm j).2], mem_integers_iff₂]
      convert m using 1
      ext i; simp only [map_sum, map_smul]; simp [Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm]
    exact ⟨fun j => m (e.symm j), funext fun j => by simp [eq, (e.symm j).2]⟩
  refine ⟨fun i => if h : Q i then fun j => s (e ⟨i, h⟩) j else 0, fun i h => ⟨by simp [h, mem_lattice_one], fun j k => ?_⟩⟩
  simpa [h, Matrix.mul_apply, dotProduct, Matrix.one_apply, apply_ite Subtype.val] using congrArg (fun A => (A (e ⟨i, h⟩) (e ⟨j, k⟩)).1) inv

theorem eventually_low (n : ℕ) : ∀ᶠ ε in 𝓝[>] 0, ∀ {k N : ℕ} {t : Fin n → Fin n → 𝔸} {G : AddSubgroup (Fin n → 𝔸)},
    (∀ i : Fin n, i < k → Std ε N i (t i) ∧ t i ∈ G) → ∀ x, (∀ j : Fin n, j < k → |real x j| ≤ 2 * n) → ∃ y ∈ G, ∀ j : Fin n, j < k → |real (x + y) j| < 1 := by
  have key (k : ℕ) : ∀ R ≥ 0, ∃ C ≥ 0, ∀ {ε N} {t : Fin n → Fin n → 𝔸} {G : AddSubgroup (Fin n → 𝔸)}, ε ∈ Ioo 0 1 → (∀ i : Fin n, i < k → Std ε N i (t i) ∧ t i ∈ G) →
      ∀ x, (∀ j : Fin n, j < k → |real x j| ≤ R) → ∃ y ∈ G, ∀ j : Fin n, if j < k then |real x j + real y j| ≤ 2⁻¹ + C * ε else |real y j| ≤ C * ε := by
    induction k with
    | zero => exact fun _ _ => ⟨0, le_rfl, fun _ _ _ _ => ⟨0, by simp⟩⟩
    | succ k ih =>
    intro R R0
    by_cases! lt : n ≤ k
    · simpa only [fun j : Fin n => show j < k + 1 ↔ j < k by omega] using ih R R0
    obtain ⟨C, C0, h⟩ := ih (R + (R + 1) * 2) (by positivity)
    refine ⟨C + (R + 1), by positivity, fun {ε N t G} e std x b => ?_⟩
    obtain ⟨s, mt⟩ := std ⟨k, lt⟩ k.lt_succ_self
    have r := abs_sub_round (real x ⟨k, lt⟩)
    generalize round (real x ⟨k, lt⟩) = m at r
    have le : |(m : ℝ)| ≤ R + 1 := by have := b ⟨k, lt⟩ k.lt_succ_self; grind
    have val (x j) : real (x - m • t ⟨k, lt⟩) j = real x j - m * real (t ⟨k, lt⟩) j := by simp
    obtain ⟨y, my, h⟩ := h e (fun i l => std i (by omega)) (x - m • t ⟨k, lt⟩) fun j l => by grw [val, abs_sub, abs_mul, le, (s.cube e.2.le).2, b j (by omega)]
    refine ⟨y - m • t ⟨k, lt⟩, sub_mem my (zsmul_mem mt _), fun j => ?_⟩
    have h := h j
    have small (l : k ≤ j) : |m * (real (t ⟨k, lt⟩) j - if j = ⟨k, lt⟩ then 1 else 0)| ≤ (R + 1) * ε := by grw [abs_mul, le, s.high j l]
    have := mul_pos (show 0 < R + 1 by positivity) e.1
    simp only [val] at h ⊢
    obtain l | rfl | l := lt_trichotomy j.1 k
    · simp only [l, l.trans k.lt_succ_self, ↓reduceIte, abs_le] at h ⊢; constructor <;> linarith [h.1, h.2]
    · have small := small le_rfl
      simp only [lt_irrefl, Nat.lt_succ_self, Fin.eta, ↓reduceIte, abs_le] at h small r ⊢; constructor <;> linarith [h.1, h.2, small.1, small.2, r.1, r.2]
    · have small := small l.le
      simp only [l.not_gt, show ¬j < k + 1 by omega, show j ≠ ⟨k, lt⟩ from Fin.ne_of_gt l, ↓reduceIte, abs_le] at h small ⊢
      constructor <;> linarith [h.1, h.2, small.1, small.2]
  choose C _ h using fun k => key k (2 * n) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT one_pos, nhdsWithin_le_nhds ((Finset.Iic n).eventually_all.2 fun k _ =>
    ((continuous_const_mul (C k)).tendsto' 0 0 (mul_zero _)).eventually (gt_mem_nhds (inv_pos.2 two_pos)))] with ε e small k N t G std x b
  obtain ⟨y, m, h⟩ := h (min k n) e (fun i l => std i (by omega)) x fun j l => b j (by omega)
  refine ⟨y, m, fun j l => ?_⟩
  have h := h j
  rw [ite_eq_left (by omega)] at h
  exact h.trans_lt (by linarith [small (min k n) (by simp)])

end FormsAsCovers.Boundary.Bars
