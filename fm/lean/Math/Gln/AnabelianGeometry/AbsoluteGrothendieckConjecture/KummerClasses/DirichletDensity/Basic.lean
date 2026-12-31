import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.DirichletDensity₂
open Filter Topology NumberField IsDedekindDomain
noncomputable section

def th_L (s : ℝ) : ℝ := Real.log (1 / (s - 1))

theorem th_sub_tendsto : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_id.sub continuous_const).tendsto 1
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp hs))

theorem th_log_top : Tendsto th_L (𝓝[>] 1) atTop := by
  unfold th_L
  have h1 : Tendsto (fun s : ℝ => 1 / (s - 1)) (𝓝[>] 1) atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp th_sub_tendsto
  exact Real.tendsto_log_atTop.comp h1

theorem th_log_pos : ∀ᶠ s in 𝓝[>] (1 : ℝ), 0 < th_L s := by
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs
  unfold th_L
  apply Real.log_pos
  rw [lt_one_div (by norm_num) (by linarith [hs.1])]
  linarith [hs.2]

theorem th_squeeze {f g : ℝ → ℝ} (h0 : ∀ᶠ s in 𝓝[>] (1 : ℝ), 0 ≤ f s)
    (h1 : ∀ᶠ s in 𝓝[>] (1 : ℝ), f s ≤ g s)
    (hg : Tendsto (fun s => g s / th_L s) (𝓝[>] 1) (𝓝 0)) :
    Tendsto (fun s => f s / th_L s) (𝓝[>] 1) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [h0, th_log_pos] with s a b
    exact div_nonneg a b.le
  · filter_upwards [h1, th_log_pos] with s a b
    exact div_le_div_of_nonneg_right a b.le

theorem th_const_div (C : ℝ) : Tendsto (fun s => C / th_L s) (𝓝[>] 1) (𝓝 0) :=
  tendsto_const_nhds.div_atTop th_log_top

theorem th_rpow_nonneg (n : ℕ) (s : ℝ) : 0 ≤ ((n : ℕ) : ℝ) ^ (-s) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem th_rpow_le_one (n : ℕ) {s : ℝ} (hs : 0 < s) : ((n : ℕ) : ℝ) ^ (-s) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
    norm_num
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h) (by linarith)

theorem summable_nat_rpow_neg {s : ℝ} (hs : 1 < s) : Summable fun n : ℕ => ((n : ℕ) : ℝ) ^ (-s) :=
  Real.summable_nat_rpow.mpr (by linarith)

def th_F (S : Set ℕ) (s : ℝ) : ℝ := ∑' r : S, ((r : ℕ) : ℝ) ^ (-s)

theorem th_thin_iff (S : Set ℕ) :
    Thin S ↔ Tendsto (fun s => th_F S s / th_L s) (𝓝[>] 1) (𝓝 0) := Iff.rfl

theorem th_F_ind (S : Set ℕ) (s : ℝ) :
    th_F S s = ∑' n : ℕ, S.indicator (fun n : ℕ => ((n : ℕ) : ℝ) ^ (-s)) n :=
  tsum_subtype S (fun n : ℕ => ((n : ℕ) : ℝ) ^ (-s))

theorem th_F_nonneg (S : Set ℕ) (s : ℝ) : 0 ≤ th_F S s :=
  tsum_nonneg fun _ => th_rpow_nonneg _ _
