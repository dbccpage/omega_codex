import Gln.GaussianModel.AllRanks.Chain.Blocks.NoLeg
import Gln.GaussianModel.AllRanks.Chain.Times

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

variable {n : ℕ} (g : GL (Fin n) 𝔸)

def embed : (Fin n → ℚ) →ₗ[ℚ] Fin n → 𝔸 := g.1.mulVecLin.restrictScalars ℚ ∘ₗ rat

theorem inv_embed (t) : g⁻¹.1 *ᵥ embed g t = rat t := (mulVec_mulVec ..).trans (by rw [g.inv_mul, one_mulVec])

theorem finite_embed {K} (k : IsCompact K) : (embed g ⁻¹' K).Finite := by
  obtain ⟨β, b⟩ := exists_bump (k.image (continuous_mulVec g⁻¹.1)) isOpen_univ (subset_univ _)
  exact (eventually_cofinite.1 (β.summable_rat.tendsto_cofinite_zero.eventually_lt_const one_pos)).subset fun t m => by simp [b.3 ⟨_, m, inv_embed g t⟩]

theorem not_hasLine_embed : ¬HasLine (embed g).range.toAddSubgroup := fun h => by
  obtain ⟨u, z, m⟩ | h := h.map (H' := rat.range.toAddSubgroup) g⁻¹ fun _ ⟨t, e⟩ => ⟨t, e ▸ (inv_embed g t).symm⟩
  · obtain ⟨t, e⟩ := m 1
    obtain rfl := (map_eq_zero_iff _ ratToFinite_injective).1 (congrArg finite e)
    exact z (by simpa using congrArg real e.symm)
  obtain ⟨y, z, -, m⟩ := h 2 Nat.prime_two
  obtain ⟨t, e⟩ := m 1
  obtain rfl : t = 0 := funext fun i => Rat.cast_eq_zero.1 (congrArg (real · i) e)
  exact z (by simpa using congrArg finite e.symm)

def Block.count (V : Submodule ℚ (Fin n → ℚ)) : Block n where
  H := (V.map (embed g)).toAddSubgroup
  μ := .sum fun t : V => .dirac (embed g t)
  haar := by
    refine ⟨CompactlyGeneratedSpace.isClosed fun K k => (((finite_embed g k).image (embed g)).subset ?_).isClosed, ⟨fun K k => ?_⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨t, -, rfl⟩, m⟩; exact ⟨t, m, rfl⟩
    · rw [Measure.sum_apply_of_countable, tsum_eq_sum (s := ((finite_embed g k).preimage V.injective_subtype.injOn).toFinset) (by simp +contextual)]
      exact ENNReal.sum_lt_top.2 fun _ _ => measure_lt_top ..
    · exact fun e => NeZero.ne _ (Measure.sum_eq_zero.1 e 0)
    · exact Measure.ae_sum_iff.2 fun t => by rw [ae_dirac_eq]; exact ⟨t, t.2, rfl⟩
    rintro _ ⟨t, m, rfl⟩
    conv_rhs => rw [← Measure.sum_comp_equiv (.addLeft ⟨t, m⟩)]
    rw [Measure.map_sum (by fun_prop)]; simp [Function.comp_def]
  map_smul {k} z := by
    conv_rhs => rw [← Measure.sum_comp_equiv (.smulRight z)]
    rw [Measure.map_sum (by fun_prop)]; simp [Function.comp_def]

theorem Block.integral_count (V) (φ : Test (Fin n) ℝ) : ∫ x, φ x ∂(count g V).μ = ∑' t, (V : Set _).indicator (fun t => φ (embed g t)) t :=
  (integral_sum_measure ((count g V).transform.left φ)).trans (by simp only [integral_dirac]; exact tsum_subtype V fun t => φ (embed g t))

theorem rank_of_embed {c : Chain n} {N : Window} {t} (z : c.z = 0) (m : t ∈ c.times N.mod) (h : ∀ v, embed g v ∈ c.group N.mod t) : (c.ball N t).rank = n := by
  rw [AtomicBall.IsSharp.rank_eq (c.ball_of_sharp N z t ▸ AtomicBall.isSharp_sharp _), c.points_ball N z m]
  set W := Submodule.span ℝ (Prod.fst '' (c.atoms N t : Set (N.Point n)))
  have this (v) : real (embed g v) ∈ W := by
    obtain ⟨D, d, l⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite (embed g v)))).exists
    obtain ⟨a, i⟩ := (N.exists_inCell (y := finite (embed g ((D : ℚ) • v)))).2 (one_le_lattice (NeZero.ne _) (by simpa [d] using smul_mem_lattice D l))
    have : real (embed g ((D : ℚ) • v)) ∈ W.restrictScalars ℚ := Submodule.subset_span ⟨(real (embed g ((D : ℚ) • v)), a), ⟨_, i, h ((D : ℚ) • v)⟩, rfl⟩
    rwa [map_smul, map_smul, Submodule.smul_mem_iff _ (mod_cast d)] at this
  suffices W = ⊤ by rw [this]; simp
  refine eq_top_iff.2 fun u _ => ?_
  obtain ⟨v, e⟩ := mulVec_surjective_iff_isUnit.2 (realGL g).isUnit u
  convert W.sum_mem (t := .univ) fun i _ => W.smul_mem (v i) (this (Pi.single i 1))
  ext i; simp [← e, embed, realGL, mulVec, dotProduct, Pi.single_apply, apply_ite, mul_comm, Prod.fst_sum]

theorem exists_filtered (z : n ≠ 0) {V : ℝ → Submodule ℚ (Fin n → ℚ)} (mono : Monotone V) (bot : ∀ t ≠ 0, ∀ᶠ r in atBot, t ∉ V r) {s} (l : s < 0) (top : V s = ⊤) :
    ∃ c : Chain n, c.z = 0 ∧ (∀ N : Window, ∃ t ∈ c.times N.mod, (c.ball N t).rank = n) ∧
      ∀ φ : Exponent n, c.G φ.val = ∫ r in Iic 0, ∫ x, φ.val x ∂(Block.count g (V r)).μ := by
  have fin : (range V).Finite := .of_injOn (f := fun W : Submodule ℚ (Fin n → ℚ) => Module.finrank ℚ W) (fun W _ => W.finrank_le) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    exact (le_total a b).elim (fun l => Submodule.eq_of_le_of_finrank_eq (mono l) e) fun l => (Submodule.eq_of_le_of_finrank_eq (mono l) e.symm).symm) (finite_Iic _)
  let B := SimpleFunc.piecewise (Iic 0) measurableSet_Iic (.map (Block.count g) ⟨V, fun _ => (ordConnected_singleton.preimage_mono mono).measurableSet, fin⟩) (.const _ .whole)
  have neg {r} (h : r ≤ 0) : B r = .count g (V r) := by simp [B, h]
  have pos {r} (h : 0 < r) : B r = .whole := by simp [B, h]
  have first : ∀ᶠ r in atBot, ∀ W ∈ range V, V r = W → W = ⊥ := fin.eventually_all.2 fun W _ => by
    obtain e | e := eq_or_ne W ⊥
    · simp [e]
    obtain ⟨t, m, z⟩ := W.ne_bot_iff.1 e
    exact (bot t z).mono fun r a e => (a (e ▸ m)).elim
  let T : Steps n := ⟨B, fun a b l => by
    obtain k | k := le_or_gt b 0
    · simp only [neg k, neg (l.trans k)]; exact Submodule.map_mono (f := embed g) (mono l)
    · simp only [pos k]; exact le_top,
    (first.and (eventually_le_atBot 0)).mono fun r h => by rw [neg h.2, h.1 _ ⟨r, rfl⟩ rfl]; simp [Block.count, Subsingleton.elim (default : (⊥ : Submodule ℚ (Fin n → ℚ))) 0],
    (eventually_gt_atTop 0).mono fun r h => congrArg Block.μ (pos h)⟩
  have a : (T.chain z).Atomic s := fun h => not_hasLine_embed g (h.mono ((T.stab_le l).trans ((congrArg Block.H (neg le_rfl)).trans_le LinearMap.map_le_range)))
  refine ⟨_, T.z_chain z, fun N => ⟨_, a.time_mem _, rank_of_embed g (T.z_chain z) (a.time_mem _) fun v => ?_⟩, fun φ => ?_⟩
  · rw [a.group_time (M := N.mod)]; exact T.le_stab ((congrArg Block.H (neg l.le)).ge ⟨v, top.ge trivial, rfl⟩)
  rw [T.val_chain, ← integral_indicator measurableSet_Iic]
  congr with r
  obtain k | k := le_or_gt r 0
  exacts [by simp [T, neg k, k], by simp [T, pos k, k, Block.whole]]

theorem exists_flag (z : n ≠ 0) {w : (Fin n → ℚ) → ℝ} (pos : ∀ t ≠ 0, 0 < w t) (smul : ∀ k : ℚ, k ≠ 0 → ∀ t ≠ 0, w (k • t) = w t)
    (add : ∀ t ≠ 0, ∀ t' ≠ 0, t + t' ≠ 0 → min (w t) (w t') ≤ w (t + t')) : ∃ c : Chain n, c.z = 0 ∧
      (∀ N : Window, ∃ t ∈ c.times N.mod, (c.ball N t).rank = n) ∧ ∀ φ : Exponent n, c.G φ.val = ∑' t, w t * φ.val (g.1 *ᵥ rat t) := by
  let V (r : ℝ) : Submodule ℚ (Fin n → ℚ) :=
    { carrier := {t | t ≠ 0 → -r ≤ w t}
      zero_mem' := by simp
      smul_mem' k t h z := (h (right_ne_zero_of_smul z)).trans (smul k (left_ne_zero_of_smul z) t (right_ne_zero_of_smul z)).ge
      add_mem' {s t} a b := by
        obtain rfl | x := eq_or_ne s 0
        · rwa [zero_add]
        obtain rfl | y := eq_or_ne t 0
        · rwa [add_zero]
        exact fun z => (le_min (a x) (b y)).trans (add s x t y z) }
  have mem {t r} (z : t ≠ 0) : t ∈ V r ↔ -w t ≤ r := (imp_iff_right z).trans neg_le
  obtain ⟨s, l, top⟩ := (eventually_all.2 fun i => eventually_ge_nhds (neg_lt_zero.2 (pos _ ((Pi.basisFun ℚ (Fin n)).ne_zero i)))).exists_lt
  obtain ⟨c, a, b, e⟩ := exists_filtered g z (V := V) (fun _ _ l _ h z => (neg_le_neg l).trans (h z)) (fun t z => by simpa only [mem z, not_le] using eventually_lt_atBot _) l
    ((Submodule.eq_top_iff_forall_basis_mem _).2 fun i _ => neg_le.1 (top i))
  refine ⟨c, a, b, fun φ => ?_⟩
  let F (t) := (Icc (-w t) 0).indicator fun _ => φ.val (embed g t)
  have int (t) {f : ℝ → ℝ} (z : f 0 = 0) : ∫ r, f (F t r) = w t * f (φ.val (embed g t)) := by
    obtain rfl | x := eq_or_ne t 0
    · simp [F, z]
    rw [← Function.comp_def f, ← indicator_comp_of_zero z]; simp [Function.comp_def, (pos t x).le]
  obtain ⟨C, bd⟩ : ∃ C, ∀ t ≠ 0, w t ≤ C := by
    obtain ⟨_, ⟨r, rfl⟩, min⟩ := wellFounded_lt.has_min (range V) (range_nonempty V)
    refine ⟨-r, fun t z => le_of_not_ge fun l => min (V (-w t - 1)) ⟨_, rfl⟩ (lt_of_le_not_ge (fun _ h z => by linarith [h z]) fun h => ?_)⟩
    linarith [h (x := t) (fun _ => l) z]
  refine ((e φ).trans ?_).trans ((integral_tsum_of_summable_integral_norm (F := F) (fun t => continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc) ?_).symm.trans
    (tsum_congr fun t => int t (f := id) rfl))
  · rw [← integral_indicator measurableSet_Iic]
    congr with r
    by_cases k : r ≤ 0
    swap; · simp [F, k]
    rw [indicator_of_mem (mem_Iic.2 k), Block.integral_count]
    congr with t
    classical
    obtain rfl | x := eq_or_ne t 0
    exacts [by simp [F], by simp [F, indicator_apply, mem x, k]]
  refine .of_nonneg_of_le (fun _ => by positivity) (fun t => ?_) ((g⁻¹ • φ.val).summable_rat.mul_left C)
  obtain rfl | x := eq_or_ne t 0
  · simp [F]
  rw [int t norm_zero]; exact mul_le_mul_of_nonneg_right (bd t x) (norm_nonneg _)

end Grand.Chain.Blocks
