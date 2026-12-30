import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.ChainSmoothing
import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.GaussianComparison
import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace GaussianFoundations.Points.Hardness
open Maass.HardSubspace₂.Permutations Finset MeasureTheory Filter Topology
open GaussianFoundations.Flag (Integrates)
variable {Λ : Type*} [Lattice Λ] [BoundedOrder Λ] {F G : ℕ → Λ} {T : ℕ}

def withTop (F : ℕ → Λ) : ℕ → Λ | 0 => ⊤ | t + 1 => F t

theorem integrates_ceil {f : ℕ → ℝ} (z : f 0 = 0) (b : ∀ t ≥ T, f (t + 1) = 0) : Integrates (fun u => f ⌈u⌉₊) (∑ t ∈ range T, f (t + 1)) := by
  have this (t : ℕ) : Integrates ((Nat.ceil ⁻¹' {t + 1}).indicator fun _ => f (t + 1)) (f (t + 1)) := by
    rw [Nat.preimage_ceil_of_ne_zero t.succ_ne_zero]; exact ⟨by simp [integrable_indicator_iff], by simp⟩
  refine (Integrates.sum _ this).congr (fun u => ?_) rfl
  classical simp only [Set.indicator_apply, Set.mem_preimage]
  obtain _ | t := ⌈u⌉₊ <;> simp +contextual [z, b]

variable [RankLattice Λ]

namespace Chain
variable (c : Chain T F) (c' : Chain T G)

def flag : Flag Λ := .ofSteps (fun u => withTop F ⌈u⌉₊)
  (.of_bounded (a := 0) (b := (T + 1 : ℕ)) ((antitone_nat_of_succ_le (f := withTop F) fun | 0 => le_top | t + 1 => c.anti t.le_succ).comp_monotone Nat.ceil_mono)
    (by simp [withTop]) (by rw [Nat.ceil_natCast]; exact c.bot le_rfl))
  fun t => (((tendsto_pure_nhds (fun n : ℤ => rk (withTop F n.toNat)) _).comp (tendsto_ceil_left_pure_ceil t)).mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self))

theorem flag_apply (u) : c.flag u = withTop F ⌈u⌉₊ := rfl

theorem lawSupportedIn_chain_flag : c.flag.LawSupportedIn (.Icc 0 T) := Flag.lawSupportedIn_Icc_iff.2 ⟨by simp [flag_apply, withTop], fun u l => by
  obtain ⟨t, e⟩ := Nat.exists_eq_add_of_lt (Nat.lt_ceil.2 l); rw [flag_apply, e]; exact c.bot (T.le_add_right t)⟩

theorem isFinite : c.flag.IsFinite := (((Set.finite_Iic T).image F).insert ⊤).subset <| Set.range_subset_iff.2 fun u => by
  rw [flag_apply]; obtain _ | t := ⌈u⌉₊; exact .inl rfl
  exact .inr ((le_total t T).elim (⟨t, ·, rfl⟩) fun l => ⟨T, le_refl T, (c.bot le_rfl).trans (c.bot l).symm⟩)

theorem integral_eq_drop (d : ℕ) : ∫ p, max (p.1 - p.2 - d) 0 ∂c.flag.joint c'.flag = drop T d F G := by
  refine ((Flag.integrates_excess_shift ..).unique (integrates_ceil (T := T) (f := fun t => exc (withTop F (d + t)) (withTop G t)) (by simp [withTop])
    fun t l => excess_eq_zero₂.2 ((c.bot (t := d + t) (by omega)).trans_le bot_le)) fun u => ?_).trans (sum_congr rfl fun t _ => by rw [add_comm t d]; rfl)
  obtain l | l := le_total u 0
  · simp [flag_apply, Nat.ceil_eq_zero.2 l, withTop, exc]
  · rw [flag_apply, flag_apply, Nat.ceil_add_natCast l, add_comm]

theorem d2_sq_le : c.flag.d2 c'.flag ^ 2 ≤ 2 * (∑ d ∈ range T, drop T d F G + ∑ d ∈ range T, drop T d G F) := by
  have key (T : ℕ) (x : ℝ) (l : x ≤ T) : max x 0 ^ 2 ≤ 2 * ∑ d ∈ range T, max (x - d) 0 := by
    induction T generalizing x with
    | zero => simp_all
    | succ T ih =>
      simp only [sum_range_succ', mul_add, Nat.cast_succ, sub_add_eq_sub_sub_swap] at l ⊢; grw [← ih _ (by linarith)]
      simp only [Nat.cast_zero, sub_zero, max_def]; split_ifs <;> nlinarith
  have i (y z : Flag Λ) (d : ℕ) (_ : d ∈ range T) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - d) 0) (y.joint z) :=
    (((Flag.memLp_sub y z).integrable one_le_two).sub (integrable_const _)).pos_part
  have j (y z : Flag Λ) : Integrable (fun p => max (p.1 - p.2) 0 ^ 2) (y.joint z) := (Flag.memLp_sub y z).pos_part.integrable_sq
  have one {F G : ℕ → Λ} (c : Chain T F) (c' : Chain T G) : ∫ p, max (p.1 - p.2) 0 ^ 2 ∂c.flag.joint c'.flag ≤ 2 * ∑ d ∈ range T, drop T d F G := by
    simp only [← c.integral_eq_drop c', ← integral_finsetSum _ (i _ _), ← integral_const_mul]
    refine integral_mono_ae (j ..) ((integrable_finsetSum _ (i _ _)).const_mul _) ?_
    filter_upwards [Flag.ae_fst _ c'.flag c.lawSupportedIn_chain_flag, Flag.ae_snd c.flag _ c'.lawSupportedIn_chain_flag] with p a b using key _ _ (by linarith [a.2, b.1])
  grw [mul_add, ← one c c', ← one c' c, Flag.integral_swap c.flag c'.flag, ← integral_add (j ..), Flag.d2, Real.sq_sqrt (by positivity)]
  · exact (integral_congr_ae (.of_forall fun p => by simp only [max_def]; split_ifs <;> nlinarith)).le
  simpa using (Flag.memLp_sub c.flag c'.flag).neg_part.integrable_sq

theorem pair_eq (y : Flag Λ) : c.flag.pair y = ∑ t ∈ range T, y.meanOn (F t) :=
  (Flag.pair_comm ..).trans <| ((Flag.integrates_pair ..).unique (integrates_ceil (T := T) (f := fun t => y.meanOn (withTop F t) - if t = 0 then y.mean else 0)
    (by simp [withTop]) fun t l => by simp [withTop, c.bot l]) (by simp [flag_apply])).trans (by simp [withTop])

end Chain

theorem meanOn_eq_peak {K : Lin} [Tensor K] {α : Type*} [Fintype α] {Q : Maass.Partition K α} {f : α → ℝ} {y : Flag (K.Sub Unit)}
    (h : ∀ u, y u = Finset.sup {a | u ≤ f a} Q) (X) : y.meanOn X = -peak Q X (-f) := by
  have this (c : ℝ) := (Flag.const c).integrates_meanOn (⊤ : K.Sub Unit)
  refine ((y.integrates_meanOn X).unique (.sum univ fun a => (this (f a)).mul (grade Q (-f) X a)) fun u => ?_).trans (by simp [peak, mul_comm])
  rw [h, inf_comm, ← sum_grade_lower Q (c := -f) (by simp only [key_lt, Pi.neg_apply]; grind), sum_filter]
  simp [mul_sub, Flag.const_apply, apply_ite rk, sum_grade]

end GaussianFoundations.Points.Hardness
