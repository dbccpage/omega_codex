import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination.Chains
noncomputable section
open Filter Topology Set NumberField
namespace ArtinSoluble.L.Op.FiniteDomination
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

variable (K ι) in
def Herm : Submodule ℝ ((ι → K) → ℝ) where
  carrier := {Q | (∀ x y, Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y) ∧
    ∀ v, (fun a : K => Q (a • v)) ∈ Submodule.span ℝ (range fun (w : InfinitePlace K) a => w a ^ 2)}
  zero_mem' := ⟨by simp, fun _ => zero_mem _⟩
  add_mem' a b := ⟨fun x y => by dsimp; linarith [a.1 x y, b.1 x y], fun v => add_mem (a.2 v) (b.2 v)⟩
  smul_mem' c _ a := ⟨fun x y => by dsimp; linear_combination c * a.1 x y, fun v => Submodule.smul_mem _ c (a.2 v)⟩

def Pos (Q : (ι → K) → ℝ) : Prop := Q ∈ Herm K ι ∧ ∀ v, 0 ≤ Q v

def RyshkovPolyhedron (Λ : Submodule ℤ (ι → K)) : Set ((ι → K) → ℝ) := {Q | Pos Q ∧ ∀ v ∈ Λ, v ≠ 0 → 1 ≤ Q v}

structure Lat (Λ : Submodule ℤ (ι → K)) : Prop where
  lat : Λ.IsLattice ℚ
  smul : ∀ a : 𝓞 K, ∀ v ∈ Λ, a • v ∈ Λ
  full : ∀ v, ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ Λ
  den : ∃ m : K, m ≠ 0 ∧ ∀ v ∈ Λ, ∀ i, IsIntegral ℤ (m * v i)

variable {Q Q' : (ι → K) → ℝ} {Λ : Submodule ℤ (ι → K)} {B : ℝ} {x y : ι → K} {J : Type} [Fintype J]

theorem herm_rat (h : Q ∈ Herm K ι) (t : ℚ) (v) : Q (t • v) = t ^ 2 * Q v := by
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h.2 v)
  have a := congrFun e t
  have b := congrFun e 1
  rw [Rat.cast_smul_eq_qsmul] at a; rw [one_smul] at b
  simp [← a, ← b, InfinitePlace.map_ratCast, ← Rat.norm_cast_real, Finset.mul_sum, mul_comm (c _)]

theorem herm_int (h : Q ∈ Herm K ι) (t : ℤ) (v) : Q (t • v) = t ^ 2 * Q v := by
  rw [← Int.cast_smul_eq_zsmul ℚ, herm_rat h, Rat.cast_intCast]

theorem herm_zero (h : Q ∈ Herm K ι) : Q 0 = 0 := by simpa using herm_rat h 0 0

theorem pos_place (w : InfinitePlace K) (l : (ι → K) →ₗ[K] K) : Pos fun v => w (l v) ^ 2 := by
  refine ⟨⟨fun x y => ?_, fun v => ?_⟩, fun _ => sq_nonneg _⟩
  · simp only [← w.norm_embedding_eq, map_add, map_sub]
    linarith [parallelogram_law_with_norm ℂ (w.embedding (l x)) (w.embedding (l y))]
  · convert Submodule.smul_mem _ (w (l v) ^ 2) (Submodule.subset_span (mem_range_self (f := fun (w : InfinitePlace K) a => w a ^ 2) w)) using 1
    ext; simp [mul_pow, mul_comm]

namespace Pos
variable (h : Pos Q)
include h

theorem add_le (a : Q x ≤ B) (b : Q y ≤ B) : Q (x + y) ≤ 4 * B := by linarith [h.1.1 x y, h.2 (x - y)]
theorem sub_le (a : Q x ≤ B) (b : Q y ≤ B) : Q (x - y) ≤ 4 * B := by linarith [h.1.1 x y, h.2 (x + y)]

theorem sum_le (B0 : 0 ≤ B) {x : J → ι → K} (a : ∀ j, Q (x j) ≤ B) : Q (∑ j, x j) ≤ 4 ^ Fintype.card J * B := by
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => simpa [herm_zero h.1]
  | cons j s _ ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ', mul_assoc]
    exact h.add_le ((a j).trans (le_mul_of_one_le_left B0 (one_le_pow₀ (by simp)))) ih

theorem smul_le {a : K} (l : ∀ w : InfinitePlace K, w a ^ 2 ≤ B) (v) : Q (a • v) ≤ B * Q v := by
  classical
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h.1.2 v)
  have e (a : K) : Q (a • v) = ∑ w, c w * w a ^ 2 := by simpa using (congrFun e a).symm
  have c0 (w) : 0 ≤ c w := by
    have := (InfinitePlace.denseRange_algebraMap_pi K).induction_on (p := fun z => 0 ≤ ∑ w, c w * ‖z w‖ ^ 2) (Pi.single w 1)
      (isClosed_le continuous_const (by fun_prop)) fun a => (h.2 _).trans_eq (e a)
    rw [Fintype.sum_eq_single w fun u n => by simp [n]] at this; simpa using this
  rw [e, ← one_smul K v, e, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => by simpa [mul_comm] using mul_le_mul_of_nonneg_left (l w) (c0 w)

theorem round (B0 : 0 ≤ B) (b : Module.Basis J ℚ (ι → K)) (hb : ∀ j, b j ∈ Λ ∧ Q (b j) ≤ B) (v) :
    ∃ l ∈ Λ, Q (v - l) ≤ 4 ^ Fintype.card J * B := by
  refine ⟨∑ j, ⌊b.repr v j⌋ • b j, sum_mem fun j _ => Λ.smul_mem _ (hb j).1, ?_⟩
  have := h.sum_le B0 (x := fun j => Int.fract (b.repr v j) • b j) fun j => by
    rw [herm_rat h.1]
    exact (mul_le_of_le_one_left (h.2 _) (pow_le_one₀ (mod_cast Int.fract_nonneg _) (mod_cast (Int.fract_lt_one _).le))).trans (hb j).2
  simpa only [Int.fract, sub_smul, Finset.sum_sub_distrib, b.sum_repr, Int.cast_smul_eq_zsmul] using this

theorem move (g : GL ι K) : Pos fun v => Q (g • v) :=
  ⟨⟨fun x y => by simpa only [smul_add, smul_sub] using h.1.1 _ _, fun v => by simpa only [smul_comm g] using h.1.2 (g • v)⟩, fun _ => h.2 _⟩

end Pos

def tr (Q : (ι → K) → ℝ) : ℝ := ∑ i, Q (Pi.single i 1)

theorem Pos.tr_nonneg (h : Pos Q) : 0 ≤ tr Q := Finset.sum_nonneg fun _ _ => h.2 _

theorem le_tr (v : ι → K) : ∃ c > 0, ∀ Q, Pos Q → Q v ≤ c * tr Q := by
  obtain ⟨B, B0, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_all.2 fun w : InfinitePlace K =>
    eventually_ge_atTop (w (v i) ^ 2))).exists
  refine ⟨4 ^ Fintype.card ι * B, by positivity, fun Q h => ?_⟩
  rw [pi_eq_sum_univ' v, mul_assoc]
  exact h.sum_le (mul_nonneg B0.le h.tr_nonneg) fun i => (h.smul_le (l i) _).trans
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => Q (Pi.single i 1)) (fun _ _ => h.2 _) (Finset.mem_univ i)) B0.le)

theorem finite_short (b : Module.Basis J ℚ (ι → K)) (B : ℝ) : ∃ D : Set (ι → K), D.Finite ∧
    ∀ Λ, Lat Λ → ∀ Q ∈ RyshkovPolyhedron Λ, (∀ j, b j ∈ Λ ∧ Q (b j) ≤ B) → ∀ v ∈ Λ, Q v ≤ B → v ∈ D := by
  classical
  obtain ⟨c, c0, hc⟩ := ((eventually_gt_atTop 0).and (((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (4 * (4 ^ Fintype.card (Option J) * B)))).exists
  obtain ⟨T, hT⟩ := exists_gt (c ^ Fintype.card J)
  have T0 : 0 < T := Nat.zero_lt_of_lt hT
  let r (k : Option J → Fin T) := ∑ j, ((k (some j)).1 : ℚ) • b j
  refine ⟨_, finite_range fun k : (Option J → Fin T) × (Option J → Fin T) => ((k.1 none).1 - (k.2 none).1 : ℚ)⁻¹ • (r k.2 - r k.1),
    fun Λ L Q h hb v hv l => ?_⟩
  have := L.lat
  have B0 := (h.1.2 v).trans l
  have all (j : Option J) : j.elim v b ∈ Λ ∧ Q (j.elim v b) ≤ B := j.rec ⟨hv, l⟩ hb
  let x (k : Option J → Fin T) : Λ := ⟨∑ j, ((k j).1 : ℚ) • j.elim v b, sum_mem fun j _ => by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem (all j).1 _⟩
  have sh (k) : Q (x k) ≤ _ := h.1.sum_le (B := T ^ 2 * B) (by positivity) fun j => by
    rw [herm_rat h.1.1, Rat.cast_natCast]; gcongr; exacts [h.1.2 _, (k j).2.le, (all j).2]
  have e := Module.Free.chooseBasis ℤ Λ
  have e := (e.reindex ((e.extendOfIsLattice ℚ).indexEquiv b)).equivFun
  have : NeZero (c * T) := ⟨by positivity⟩
  obtain ⟨k, k', ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k j => (e (x k) j : ZMod (c * T))) (by
    simpa [mul_pow, pow_succ'] using Nat.mul_lt_mul_of_pos_right hT (pow_pos T0 (Fintype.card J)))
  choose d hd using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun eq j)
  obtain ⟨d, rfl⟩ := e.surjective d
  have hd : (x k').1 - x k = ((c * T : ℕ) : ℤ) • d.1 :=
    congrArg Subtype.val (e.injective (by rw [map_sub, map_smul]; exact funext hd) : x k' - x k = ((c * T : ℕ) : ℤ) • d)
  have d0 : d.1 = 0 := by_contra fun n => by
    have a := h.1.sub_le (sh k') (sh k)
    rw [hd, herm_int h.1.1] at a
    have a := (le_mul_of_one_le_right (sq_nonneg _) (h.2 _ d.2 n)).trans a
    have := mul_lt_mul_of_pos_right hc (by positivity : (0 : ℝ) < T ^ 2)
    dsimp only [Function.comp] at this; push_cast at a; linarith
  have key : ((k none).1 - (k' none).1 : ℚ) • v = r k' - r k := by
    simp only [x, d0, smul_zero, Fintype.sum_option, Option.elim] at hd
    rw [sub_smul]; linear_combination -hd
  refine ⟨(k, k'), (inv_smul_eq_iff₀ fun z => ne (funext fun j => ?_)).2 key.symm⟩
  rw [show ((k none).1 - (k' none).1 : ℚ) = 0 from z, zero_smul, eq_comm, sub_eq_zero] at key
  exact Fin.ext (Nat.cast_injective (R := ℚ) (j.rec (sub_eq_zero.1 z) (Fintype.linearIndependent_iffₛ.1 b.linearIndependent _ _ key.symm)))

def pr (Q : (ι → K) → ℝ) : ((ι → K) →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ Q

variable (K ι) in
def Def : Set ((ι → K) →₀ ℝ) := {P | ∀ v, ∃ c > 0, ∀ Q, Pos Q → c * Q v ≤ pr Q P}

def RyshkovMinimisers (Λ : Submodule ℤ (ι → K)) (P : (ι → K) →₀ ℝ) : Set ((ι → K) → ℝ) := {Q | Q ∈ RyshkovPolyhedron Λ ∧ ∀ Q' ∈ RyshkovPolyhedron Λ, pr Q P ≤ pr Q' P}

variable {P : (ι → K) →₀ ℝ}

theorem pr_smul_add_smul (a b : ℝ) : pr (a • Q + b • Q') P = a * pr Q P + b * pr Q' P := by
  simp [pr, Finsupp.linearCombination_apply, mul_add, Finsupp.mul_sum, mul_left_comm]

theorem isClosed_ryshkovPolyhedron : IsClosed (RyshkovPolyhedron Λ) := by
  have e (Q) : Q ∈ Herm K ι ↔ _ ∧ _ := .rfl
  simp only [RyshkovPolyhedron, Pos, e, setOf_and, setOf_forall]
  refine .inter (.inter (.inter ?_ ?_) ?_) ?_
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  · have := FiniteDimensional.span_of_finite ℝ (finite_range fun (w : InfinitePlace K) a => w a ^ 2)
    exact isClosed_iInter fun v => (Submodule.span ℝ (range fun (w : InfinitePlace K) a => w a ^ 2)).closed_of_finiteDimensional.preimage
      (f := fun (Q : (ι → K) → ℝ) (a : K) => Q (a • v)) (by fun_prop)
  · exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_biInter fun _ _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

theorem exists_minimiser_of_isClosed (hP : P ∈ Def K ι) {Z} (cl : IsClosed Z) (s : Z ⊆ RyshkovPolyhedron Λ) (ne : Z.Nonempty) : ∃ Q ∈ Z, ∀ Q' ∈ Z, pr Q P ≤ pr Q' P := by
  obtain ⟨Q₀, h₀⟩ := ne
  have ct : Continuous (pr · P) := by simp only [pr, Finsupp.linearCombination_apply, Finsupp.sum]; fun_prop
  choose c c0 l using hP
  refine ct.continuousOn.exists_isMinOn' cl h₀ (eventually_inf_principal.2 ?_)
  filter_upwards [(isCompact_Icc (a := 0) (b := fun v => pr Q₀ P / c v)).compl_mem_cocompact] with Q n h
  exact le_of_not_ge fun k => n ⟨(s h).1.2, fun v => (le_div_iff₀' (c0 v)).2 ((l v Q (s h).1).trans k)⟩

namespace Lat
variable (L : Lat Λ)
include L

theorem basis (Q : (ι → K) → ℝ) (B : ℝ) : ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ (ι → K)), ∃ B' ≥ B, ∀ j, b j ∈ Λ ∧ Q (b j) ≤ B' := by
  have e := Module.finBasis ℚ (ι → K)
  choose m m0 h using fun j => L.full (e j)
  let b := e.isUnitSMul (w := fun j => (m j : ℚ)) (by simpa)
  obtain ⟨B', a, c⟩ := ((eventually_ge_atTop B).and (eventually_all.2 fun j => eventually_ge_atTop (Q (b j)))).exists
  exact ⟨_, b, B', a, fun j => ⟨by rw [Module.Basis.isUnitSMul_apply, Nat.cast_smul_eq_nsmul]; exact h j, c j⟩⟩

theorem finite (h : Q ∈ RyshkovPolyhedron Λ) (B) : {v | v ∈ Λ ∧ Q v ≤ B}.Finite :=
  let ⟨_, b, B', l, hb⟩ := L.basis Q B; let ⟨_, f, k⟩ := finite_short b B'
  f.subset fun v m => k Λ L Q h hb v m.1 (m.2.trans l)

theorem dom (h : Q ∈ RyshkovPolyhedron Λ) (h' : Pos Q') : ∃ c, ∀ v ∈ Λ, v ≠ 0 → Q' v ≤ c * Q v := by
  obtain ⟨M, M0, hM⟩ : ∃ M ≥ 0, ∀ v, Q v ≤ 1 → Q' v ≤ M := by
    obtain ⟨n, b, B, B0, hb⟩ := L.basis (Q + Q') 0
    have rd := Pos.round ⟨add_mem h.1.1 h'.1, fun v => add_nonneg (h.1.2 v) (h'.2 v)⟩ B0 b hb
    generalize 4 ^ _ * B = R at rd
    obtain ⟨M, hM⟩ := ((L.finite h (4 * max 1 R)).image Q').bddAbove
    refine ⟨max 0 (4 * max M R), le_max_left _ _, fun v hv => le_max_of_le_right ?_⟩
    obtain ⟨l, hl, (r : Q _ + Q' _ ≤ R)⟩ := rd v
    have a := h.1.sub_le (le_max_of_le_left hv) (le_max_of_le_right ((le_add_of_nonneg_right (h'.2 _)).trans r))
    rw [sub_sub_cancel] at a
    simpa using h'.add_le (le_max_of_le_left (hM ⟨l, ⟨hl, a⟩, rfl⟩)) (le_max_of_le_right ((le_add_of_nonneg_left (h.1.2 _)).trans r))
  refine ⟨4 * M, fun v hv v0 => ?_⟩
  obtain ⟨j, a, b⟩ := exists_nat_pow_near (h.2 v hv v0) (y := 2 ^ 2) (by norm_num)
  have := hM ((2 ^ (j + 1) : ℚ)⁻¹ • v)
  rw [herm_rat h.1.1, herm_rat h'.1] at this; push_cast at this
  rw [inv_pow, pow_right_comm, inv_mul_le_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_one] at this
  have := this b.le
  rw [pow_succ _ j] at this; linarith [mul_le_mul_of_nonneg_left a M0]

theorem mem_ryshkovPolyhedron (h : Q ∈ Herm K ι) (l : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ Q v) : Q ∈ RyshkovPolyhedron Λ := by
  refine ⟨⟨h, fun v => ?_⟩, l⟩
  obtain rfl | v0 := eq_or_ne v 0
  · rw [herm_zero h]
  obtain ⟨m, m0, k⟩ := L.full v
  have := zero_le_one.trans (l _ k (smul_ne_zero m0 v0))
  rw [← natCast_zsmul, herm_int h] at this
  exact nonneg_of_mul_nonneg_right this (by positivity)

theorem exists_min (hP : P ∈ Def K ι) : (RyshkovMinimisers Λ P).Nonempty := by
  obtain ⟨m, m0, h⟩ := L.den
  refine exists_minimiser_of_isClosed hP isClosed_ryshkovPolyhedron le_rfl ⟨_, L.mem_ryshkovPolyhedron (sum_mem (t := .univ) fun (q : InfinitePlace K × ι) _ => (pos_place q.1 (m • .proj q.2)).1)
    fun v hv v0 => ?_⟩
  obtain ⟨i, n⟩ := Function.ne_iff.1 v0
  obtain ⟨w, l⟩ : ∃ w : InfinitePlace K, 1 ≤ w (m * v i) := by
    by_contra! c
    exact (c (Classical.arbitrary _)).not_ge (InfinitePlace.one_le_of_lt_one (a := ⟨_, h v hv i⟩)
      (fun z => mul_ne_zero m0 n (congrArg Subtype.val z)) fun w _ => c w)
  rw [Finset.sum_apply]
  exact (one_le_pow₀ l).trans (Finset.single_le_sum (f := fun q : InfinitePlace K × ι => q.1 (m * v q.2) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (w, i)))

theorem rounded (hP : P ∈ Def K ι) (h : Q ∈ RyshkovMinimisers Λ P) : Submodule.span K {v | v ∈ Λ ∧ Q v ≤ 1} = ⊤ := by
  by_contra ne
  obtain ⟨Q', h', pos, z⟩ : ∃ Q', Pos Q' ∧ 0 < pr Q' P ∧ ∀ v ∈ Λ, Q v ≤ 1 → Q' v = 0 := by
    obtain ⟨l, l0, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
    obtain ⟨v, n⟩ := DFunLike.ne_iff.1 l0
    obtain ⟨c, c0, le⟩ := hP v
    have w : InfinitePlace K := Classical.arbitrary _
    exact ⟨_, pos_place w l, (mul_pos c0 (pow_pos (w.pos_iff.2 n) 2)).trans_le (le _ (pos_place w l)), fun v a b => by
      simp [show l v = 0 from k (Submodule.subset_span ⟨a, b⟩)]⟩
  obtain ⟨c, hc⟩ := L.dom h.1 h'
  have sm (c) {d : ℝ} (h : 0 < d) : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * c ≤ d := ((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const h
  obtain ⟨ε, e0, e1, e2⟩ := ((sm c one_half_pos).and ((((L.finite h.1 2).inter_of_left {v | 1 < Q v}).eventually_all).2
    fun v m => sm (Q' v) (sub_pos.2 m.2))).exists_gt
  have := h.2 _ (L.mem_ryshkovPolyhedron (add_mem (Submodule.smul_mem _ (1 : ℝ) h.1.1.1) (Submodule.smul_mem _ (-ε) h'.1)) fun v hv v0 => by
    show 1 ≤ 1 * Q v + -ε * Q' v
    obtain a | a := le_or_gt (Q v) 1
    · simpa [z v hv a] using h.1.2 v hv v0
    obtain b | b := le_total (Q v) 2
    · linarith [e2 v ⟨⟨hv, b⟩, a⟩]
    · linarith [mul_le_mul_of_nonneg_left (hc v hv v0) e0.le, mul_le_mul_of_nonneg_left e1 (h.1.1.2 v)])
  rw [pr_smul_add_smul] at this; linarith [mul_pos e0 pos]

theorem frame (hP : P ∈ Def K ι) : ∃ g : GL ι K, ∀ i, g • Pi.single i 1 ∈ Λ ∧ ∀ Q ∈ RyshkovMinimisers Λ P, Q (g • Pi.single i 1) ≤ 1 := by
  obtain ⟨Q, h, mn⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ RyshkovMinimisers Λ P) (fun Q => {v | v ∈ Λ ∧ Q v ≤ 1}.ncard) (L.exists_min hP)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis ι K (ι → K), ∀ i, b i ∈ Λ ∧ Q (b i) ≤ 1 :=
    let e := Module.Basis.ofSpan (L.rounded hP h).ge
    ⟨e.reindex (e.indexEquiv (Pi.basisFun K ι)), fun i => Module.Basis.ofSpan_subset (L.rounded hP h).ge ⟨_, (e.reindex_apply _ i).symm⟩⟩
  have := (Pi.basisFun K ι).invertibleToMatrix b
  refine ⟨unitOfInvertible ((Pi.basisFun K ι).toMatrix b), fun i => ?_⟩
  rw [show unitOfInvertible ((Pi.basisFun K ι).toMatrix b) • Pi.single i 1 = b i by ext; simp [Units.smul_def, Module.Basis.toMatrix_apply]]
  refine ⟨(hb i).1, fun Q' h' => ?_⟩
  have sub : {v | v ∈ Λ ∧ 2⁻¹ * Q v + 2⁻¹ * Q' v ≤ 1} ⊆ {v | v ∈ Λ ∧ Q v ≤ 1} := fun v m => ⟨m.1, by
    obtain rfl | v0 := eq_or_ne v 0
    exacts [by simp [herm_zero h.1.1.1], by linarith [m.2, h'.1.2 v m.1 v0]]⟩
  have := mn (j := (2⁻¹ : ℝ) • Q + (2⁻¹ : ℝ) • Q') ⟨L.mem_ryshkovPolyhedron (add_mem (Submodule.smul_mem _ _ h.1.1.1) (Submodule.smul_mem _ _ h'.1.1.1))
    fun v a b => by dsimp; linarith [h.1.2 v a b, h'.1.2 v a b], fun R m => by rw [pr_smul_add_smul]; linarith [h.2 R m, h'.2 R m]⟩
    (ncard_le_ncard sub (L.finite h.1 1))
  linarith [((eq_of_subset_of_ncard_le sub this (L.finite h.1 1)).ge (hb i)).2, h.1.2 _ (hb i).1 (b.ne_zero i)]

theorem near (hP : P ∈ Def K ι) : ∃ g : GL ι K, ∃ δ > 0, ∀ P', (∀ Q, Pos Q → |pr Q P' - pr Q P| ≤ δ * pr Q P) →
    ∀ Q ∈ RyshkovMinimisers Λ P', ∀ i, g • Pi.single i 1 ∈ Λ ∧ Q (g • Pi.single i 1) ≤ 2 := by
  obtain ⟨g, hg⟩ := L.frame hP
  obtain ⟨Q₀, h₀⟩ := L.exists_min hP
  let Z := RyshkovPolyhedron Λ ∩ ⋃ i, {Q | 2 ≤ Q (g • Pi.single i 1)}
  obtain ⟨m, lt, hm⟩ : ∃ m > pr Q₀ P, ∀ Q ∈ Z, m ≤ pr Q P := by
    obtain e | ne := Z.eq_empty_or_nonempty
    · simpa [e] using exists_gt (pr Q₀ P)
    obtain ⟨Q, h, l⟩ := exists_minimiser_of_isClosed hP (isClosed_ryshkovPolyhedron.inter (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (continuous_apply _)))
      inter_subset_left ne
    obtain ⟨i, (hi : 2 ≤ Q _)⟩ := mem_iUnion.1 h.2
    exact ⟨_, not_le.1 fun le => by linarith [(hg i).2 Q ⟨h.1, fun R m => le.trans (h₀.2 R m)⟩], l⟩
  obtain ⟨δ, d0, d1, d2⟩ := ((eventually_le_nhds (zero_lt_one' ℝ)).and (ContinuousAt.eventually_lt (f := fun δ => (1 + δ) * pr Q₀ P)
    (g := fun δ => (1 - δ) * m) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  refine ⟨g, δ, d0, fun P' cl Q h i => ⟨(hg i).1, le_of_not_ge fun ge => ?_⟩⟩
  linarith [mul_le_mul_of_nonneg_left (hm Q ⟨h.1, mem_iUnion.2 ⟨i, ge⟩⟩) (sub_nonneg.2 d1), (abs_le.1 (cl Q h.1.1)).1,
    (abs_le.1 (cl Q₀ h₀.1.1)).2, h.2 Q₀ h₀.1]

end Lat

variable (K ι) in
theorem siegel : ∃ D : Set (ι → K), D.Finite ∧ ∀ Λ, Lat Λ → ∀ Q ∈ RyshkovPolyhedron Λ, (∀ i, Pi.single i 1 ∈ Λ ∧ Q (Pi.single i 1) ≤ 2) →
    Λ ≤ .span ℤ D ∧ ∀ v ∈ Λ, Q v ≤ 2 → v ∈ D := by
  obtain ⟨J, _, b, e⟩ : ∃ (J : Type) (_ : Fintype J) (b : Module.Basis J ℚ (ι → K)), ∀ j, ∃ (a : 𝓞 K) (i : ι), a • Pi.single i 1 = b j :=
    ⟨_, inferInstance, Pi.basis fun _ => integralBasis K, fun j => ⟨RingOfIntegers.basis K j.2, j.1, by
      rw [← Pi.single_smul']; simp [Algebra.smul_def]⟩⟩
  choose c c0 hc using fun j => le_tr (b j)
  obtain ⟨B, B2, hB⟩ := ((eventually_ge_atTop 2).and (eventually_all.2 fun j => eventually_ge_atTop (c j * ∑ _ : ι, 2))).exists
  have le : B ≤ 4 ^ Fintype.card J * B := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by simp))
  refine (finite_short b (4 ^ Fintype.card J * B)).imp fun D ⟨f, k⟩ => ⟨f, fun Λ L Q h fr => ?_⟩
  have hb (j) : b j ∈ Λ ∧ Q (b j) ≤ B := ⟨let ⟨a, i, e⟩ := e j; e ▸ L.smul a _ (fr i).1,
    (hc j Q h.1).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (fr i).2) (c0 j).le).trans (hB j))⟩
  have k := k Λ L Q h fun j => ⟨(hb j).1, (hb j).2.trans le⟩
  refine ⟨fun v hv => ?_, fun v hv l => k v hv (by linarith)⟩
  obtain ⟨l, hl, r⟩ := h.1.round (Λ := Λ ⊓ .span ℤ D) (B := B) (by linarith) b
    (fun j => ⟨⟨(hb j).1, Submodule.subset_span (k _ (hb j).1 ((hb j).2.trans le))⟩, (hb j).2⟩) v
  exact (Submodule.sub_mem_iff_left _ hl.2).1 (Submodule.subset_span (k _ (sub_mem hv hl.1) r))

variable (K ι) in
theorem exists_seminorm : ∃ ν : Seminorm ℝ ((ι → K) →₀ ℝ), ∀ P Q, Pos Q → |pr Q P| ≤ ν P * tr Q := by
  choose c c0 hc using le_tr (K := K) (ι := ι)
  have bd (P : (ι → K) →₀ ℝ) : ∃ b ≥ 0, ∀ Q, Pos Q → |pr Q P| ≤ b * tr Q := by
    refine ⟨∑ v ∈ P.support, |P v| * c v, Finset.sum_nonneg fun v _ => mul_nonneg (abs_nonneg _) (c0 v).le, fun Q h => ?_⟩
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs (fun v => P v * Q v) P.support).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, abs_of_nonneg (h.2 v), mul_assoc]; exact mul_le_mul_of_nonneg_left (hc v Q h) (abs_nonneg _)
  let f (Q : {Q : (ι → K) → ℝ // Pos Q}) := (normSeminorm ℝ ℝ).comp ((tr Q.1)⁻¹ • pr Q.1)
  have e (Q P) : f Q P = |pr Q.1 P| / tr Q.1 := by simp [f, abs_of_nonneg Q.2.tr_nonneg, div_eq_inv_mul]
  have : BddAbove (range f) := Seminorm.bddAbove_range_iff.2 fun P => (bd P).imp fun b h => forall_mem_range.2 fun Q =>
    (e Q P).trans_le (div_le_of_le_mul₀ Q.2.tr_nonneg h.1 (h.2 _ Q.2))
  refine ⟨⨆ Q, f Q, fun P Q h => ?_⟩
  obtain z | pos := h.tr_nonneg.eq_or_lt
  · obtain ⟨b, -, l⟩ := bd P; simpa [← z] using l Q h
  · exact (div_le_iff₀ pos).1 ((e ⟨Q, h⟩ P).ge.trans (le_ciSup this ⟨Q, h⟩ P))

theorem of_lattices {𝒜 : Type} [MulAction (GL ι K) 𝒜] (free : ∀ (γ : GL ι K) (a : 𝒜), γ • a = a → IsOfFinOrder γ → γ = 1)
    (Λ : 𝒜 → Submodule ℤ (ι → K)) (L : ∀ a, Lat (Λ a)) (eq : ∀ (γ : GL ι K) a, ∀ v ∈ Λ a, γ • v ∈ Λ (γ • a))
    (fin : ∀ D : Set (ι → K), D.Finite → {a | (∀ i, Pi.single i 1 ∈ Λ a) ∧ Λ a ≤ .span ℤ D}.Finite) : Nonempty (Dominated (GL ι K) 𝒜) := by
  obtain ⟨ν, hν⟩ := exists_seminorm K ι
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation ℝ (GL ι K) ((ι → K) →₀ ℝ), ∀ γ Q P, pr Q (ρ γ P) = pr (fun v => Q (γ • v)) P :=
    ⟨⟨⟨fun γ => Finsupp.lmapDomain ℝ ℝ (γ • ·), by ext : 2; simp⟩, fun γ δ => by ext : 2; simp [mul_smul]⟩,
      fun γ Q P => Finsupp.linearCombination_mapDomain _ _ _⟩
  have mv (γ : GL ι K) {a Q} (h : Q ∈ RyshkovPolyhedron (Λ (γ • a))) : (fun v => Q (γ • v)) ∈ RyshkovPolyhedron (Λ a) :=
    ⟨h.1.move γ, fun v hv v0 => h.2 _ (eq γ a v hv) ((smul_ne_zero_iff_ne γ).2 v0)⟩
  let _ := ν.toAddGroupSeminorm.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ ((ι → K) →₀ ℝ) := ⟨fun a b => (ν.smul' a b).le⟩
  refine dominated free ρ (C := Def K ι) (convex_iff_forall_pos.2 fun P h P' h' a b a0 b0 _ v => ?_)
    ⟨∑ i, .single (Pi.single i 1) 1, fun v => ?_⟩ (fun γ P h v => (h (γ⁻¹ • v)).imp fun c l => ⟨l.1, fun Q h => by simpa [hρ] using l.2 _ (h.move γ)⟩)
    (fun a g => {P | ∀ Q ∈ RyshkovMinimisers (Λ a) P, ∀ i, g • Pi.single i 1 ∈ Λ a ∧ Q (g • Pi.single i 1) ≤ 2}) (@fun γ a g P h Q m i => ?_) (fun a P hP => ?_) ?_
  · obtain ⟨c, c0, l⟩ := h v
    obtain ⟨c', c0', l'⟩ := h' v
    refine ⟨a * c + b * c', by positivity, fun Q h => ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (l Q h) a0.le, mul_le_mul_of_nonneg_left (l' Q h) b0.le]
  · obtain ⟨c, c0, l⟩ := le_tr v
    exact ⟨c⁻¹, inv_pos.2 c0, fun Q h => by simpa [pr, tr] using (inv_mul_le_iff₀ c0).2 (l Q h)⟩
  · rw [mul_smul]
    exact (h _ ⟨mv γ m.1, fun R r => by simpa [hρ] using m.2 _ (mv γ⁻¹ (Q := R) (by rwa [inv_smul_smul]))⟩ i).imp_left (eq γ a _)
  · obtain ⟨g, δ, d0, h⟩ := (L a).near hP
    choose c c0 l using hP
    obtain ⟨ε, e0, e1⟩ := exists_pos_mul_lt d0 (∑ i, (c (Pi.single i 1))⁻¹)
    refine ⟨g, mem_of_superset (Metric.closedBall_mem_nhds P e0) fun P' m => h P' fun Q h => ?_⟩
    have a : tr Q ≤ (∑ i, (c (Pi.single i 1))⁻¹) * pr Q P := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => (le_inv_mul_iff₀ (c0 _)).2 (l _ Q h)
    have b := (hν (P' - P) Q h).trans (mul_le_mul (mem_closedBall_iff_norm.1 m) a h.tr_nonneg e0.le)
    rw [map_sub] at b
    linarith [mul_le_mul_of_nonneg_left e1.le ((mul_nonneg (c0 0).le (h.2 0)).trans (l 0 Q h))]
  obtain ⟨D, f, k⟩ := siegel K ι
  refine ((fin D f).prod ((Finite.pi' fun _ : ι => f).preimage (f := fun (g : GL ι K) i => g • Pi.single i 1)
    fun g _ h _ e => Units.ext (Matrix.ext_of_mulVec_single (congrFun e)))).subset ?_
  rintro ⟨a, g⟩ ⟨P, hP, u, v⟩
  obtain ⟨Q, h⟩ := (L a).exists_min hP
  have u := u Q h
  simp only [one_smul] at u
  have k := k _ (L a) Q h.1 u
  exact ⟨⟨fun i => (u i).1, k.1⟩, fun i => k.2 _ (v Q h i).1 (v Q h i).2⟩

end ArtinSoluble.L.Op.FiniteDomination
