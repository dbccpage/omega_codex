import Gln.GaussianModel.AllRanks.Weight.Lelong
import Gln.GaussianModel.AllRanks.Weight.FatPoints.Main
import Mathlib.Order.Filter.Curry

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField Filter Topology Finset

variable {E : Type} [VField E] {G : Maass.HaarGroup} {F : FunField (lin E) G} {M N : ℝ → Word F} {f f' g : C(F.Space, ℝ)} {r r' ε δ d : ℝ}

def Avoids (M N : ℝ → Word F) (g : C(F.Space, ℝ)) (r r' : ℝ) : Prop := (∀ x, |g x| ≤ 1) ∧ ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ l in long F, ∀ m n : ℕ,
  M j ^ m * N j ^ n ∣ l.1.word → l.1.size * l.2 g + j * (m * r + n * r') ≤ l.1.size * (1 + ε) + j * (m + n) * ε

theorem avoids [HasPure E] {φ : F.Space → ℝ} (a : Tracks M f) (b : Tracks N f') (h : HasElementaryDivisorBound M (f + φ) r) (k : HasElementaryDivisorBound N (f' + φ) r') (d : 0 < δ)
    (u : ∀ x, |g x| ≤ 1) (s : ∀ x, φ x < δ → g x ≤ 0) : Avoids M N g r r' := by
  refine ⟨u, fun ε p => ?_⟩
  obtain ⟨C, c, e⟩ : ∃ C > 0, C = |r| + |r'| + ε / 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨q, pos, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const p)).exists
  have (i : Fin q × Fin q) := ((a.pow h i.1).2.mul (b.pow k i.2).2 (a.pow h i.1).1 (b.pow k i.2).1).state ((a.pow h i.1).1.mul (b.pow k i.2).1) d
    (fun x => le_of_abs_le (u x)) s (half_pos p)
  filter_upwards [eventually_all.2 this, eventually_gt_atTop 0] with j h o
  filter_upwards [eventually_all.2 h, long_size (j * C / (ε / 2))] with l h z m n w
  obtain ⟨t, t₀, t₁, t₂⟩ : ∃ t > 0, m + n < q * t ∧ (t : ℝ) ≤ (m + n) / q + 1 :=
    ⟨_, Nat.succ_pos _, Nat.lt_mul_div_succ _ pos, by simpa using Nat.cast_div_le (α := ℝ) (m := m + n)⟩
  have h := h (⟨m / t, (Nat.div_lt_iff_lt_mul t₀).2 (by omega)⟩, ⟨n / t, (Nat.div_lt_iff_lt_mul t₀).2 (by omega)⟩) t <| dvd_trans (by
    simp only [Pi.mul_apply, Pi.pow_apply, mul_pow, ← pow_mul]
    exact mul_dvd_mul (pow_dvd_pow _ (Nat.div_mul_le_self ..)) (pow_dvd_pow _ (Nat.div_mul_le_self ..))) w
  have round (m : ℕ) (r : ℝ) : m * r ≤ t * (m / t : ℕ) * r + t * |r| := by
    nth_rw 1 [← Nat.div_add_mod m t]; push_cast; rw [add_mul]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left (le_abs_self r) (by positivity)).trans (by gcongr; exact (Nat.mod_lt m t₀).le)) _
  have : m * r + n * r' ≤ t * ((m / t : ℕ) * r + (n / t : ℕ) * r' - ε / 2) + (m + n) * ε + C := by
    linear_combination round m r + round n r' + C * t₂ + (m + n : ℝ) * small - t * e
  rw [div_le_iff₀ (half_pos p)] at z
  linear_combination h + j * this + z

variable (F) in
def stages : Filter (ℝ × Finset (Word F) × ℕ) := atTop.curry (atTop.curry atTop)

instance : (stages F).NeBot := ⟨fun h =>
  (eventually_curry_iff.1 (eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 h)).exists.choose_spec).exists.choose_spec.exists.choose_spec⟩

variable (F) in
def seed (k : ℕ) : Seed F (k + 1) := (nonempty_seed k.cast_add_one_pos).some

def height (M : ℝ → Word F) : ℝ × Finset (Word F) × ℕ → ℝ := fun (j, s, k) =>
  (seed F k).fat.vol (s.prod id * M j ^ (k + 1)) / ((seed F k).unit * (k + 1 + (s.prod id).deg + k * (M j).deg)) / j / (k + 1)

theorem edge (a : Tracks M f) (b : Tracks N f') (sys : ∀ j, (N j).sys = (M j).sys) (deg : Tendsto (fun j => (M j).deg / j) atTop (𝓝 d))
    (s : Finset {i : C(F.Space, ℝ) × ℝ × ℝ // Avoids M N i.1 i.2.1 i.2.2}) (p : 0 < ε) : ∀ᶠ q in stages F, ∃ μ, IsState μ ∧
      |height M q - height N q - μ (f - f')| ≤ ε ∧ ∀ i ∈ s, d * μ i.1.1 + (i.1.2.1 + i.1.2.2) / 2 ≤ d + ε := by
  obtain ⟨η, q, small⟩ := (ContinuousAt.eventually_lt (f := fun η : ℝ => (d + η) * (1 + η) + 2 * η) (g := fun _ => d + ε) (x₀ := 0)
    (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  have p := div_pos p four_pos
  simp only [stages, eventually_curry_iff]
  filter_upwards [a.exponent p, b.exponent p, (eventually_all_finset s).2 fun i _ => i.2.2 η q, eventually_gt_atTop 0,
    Metric.tendsto_nhds.1 (tendsto_inv_atTop_zero.add deg) η q] with j a b t o deg
  obtain ⟨P, δ, pos, h⟩ := exists_long (long_state.and ((long_index (M j) (mul_pos o p)).and ((long_index (N j) (mul_pos o p)).and ((eventually_all_finset s).2 t))))
  filter_upwards [eventually_ge_atTop {P}] with S m
  obtain ⟨R, e⟩ : P ∣ S.prod id := dvd_prod_of_mem id (by simpa using m)
  have := ((tendsto_const_div_atTop_nhds_zero_nat ((1 + (S.prod id).deg) / j)).add_const (j⁻¹ + (M j).deg / j)).dist (tendsto_const_nhds (x := d))
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).eventually (Word.eventually_regular R (M j) (N j) pos),
    eventually_gt_atTop 0, this.eventually_lt_const (u := η) (by simpa using deg)] with k reg k₀ near
  obtain ⟨ρ, eρ⟩ : ∃ ρ, k + 1 + (S.prod id).deg + k * (M j).deg = ρ := ⟨_, rfl⟩
  obtain ⟨θ, near, eθ⟩ : ∃ θ, |θ - d| < η ∧ ρ = j * k * θ := ⟨_, near, by rw [← eρ]; field_simp; ring⟩
  have dN : (N j).deg = (M j).deg := by simpa using congrArg Word.deg (sys j)
  let l i : Framed F := ⟨seed F k, R * (M j ^ i * N j ^ (k - i)) * P⟩
  have size i (m : i ≤ k) : (l i).size = ρ := by rw [← eρ, e]; simp [l, Framed.size, dN, m]; ring
  have : ∀ i ∈ range (k + 1), ∃ μ, IsState μ ∧ |((l i).index (M j) - (l i).index (N j)) / j - μ (f - f')| ≤ ε ∧
      ∀ c ∈ s, d * μ c.1.1 + (c.1.2.2 + i * ((c.1.2.1 - c.1.2.2) / k)) ≤ d + ε := fun i m => by
    rw [mem_range_succ_iff] at m
    obtain ⟨μ, st, x, y, t⟩ := h _ (seed F k) _ (reg i (k - i) (by norm_cast; omega) (by norm_cast; omega))
    dsimp only at st x y t
    refine ⟨μ, st, ?_, fun c n => ?_⟩
    · have a := st.abs_le (f := (M j).exponent - j • f) a
      have b := st.abs_le (f := (N j).exponent - j • f') b
      rw [div_sub' o.ne', abs_div, abs_of_pos o, div_le_iff₀ o]
      simp only [st.sub, st.smul, abs_le] at a b x y ⊢
      constructor <;> linarith
    have t := t c n i (k - i) (.mul_right (dvd_mul_left ..) _)
    rw [size i m, eθ, Nat.cast_sub m] at t
    have t : θ * μ c.1.1 + (c.1.2.2 + i * ((c.1.2.1 - c.1.2.2) / k)) ≤ θ * (1 + η) + η :=
      le_of_mul_le_mul_left (a := j * k) (by convert t using 1 <;> field_simp <;> ring) (by positivity)
    have u := abs_le.1 ((abs_mul ..).trans_le (mul_le_mul near.le (st.abs_le c.2.1) (abs_nonneg _) q.le))
    nlinarith [(abs_lt.1 near).2]
  choose! μ st x t using this
  have k₁ : (0 : ℝ) < k + 1 := by positivity
  refine ⟨∑ i ∈ range (k + 1), (k + 1 : ℝ)⁻¹ • μ i, convex_states.sum_mem (fun _ _ => by positivity) (by simp [k₁.ne']) st, ?_, fun c m => ?_⟩ <;>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, ← sum_div]
  · let V i := (seed F k).fat.vol (S.prod id * (M j ^ i * N j ^ (k + 1 - i))) / ((seed F k).unit * ρ) / j
    have step i (m : i ∈ range (k + 1)) : ((l i).index (M j) - (l i).index (N j)) / j = V (i + 1) - V i := by
      rw [mem_range_succ_iff] at m
      simp only [Framed.index, size i m, V, ← sub_div]
      rw [show S.prod id * (M j ^ (i + 1) * N j ^ (k + 1 - (i + 1))) = (l i).word * M j by simp only [l, e, Nat.add_sub_add_right, pow_succ]; ac_rfl,
        show S.prod id * (M j ^ i * N j ^ (k + 1 - i)) = (l i).word * N j by simp only [l, e, Nat.sub_add_comm m, pow_succ]; ac_rfl,
        FatPoint.vol_mul _ (l i).word, FatPoint.vol_mul _ (l i).word (N j), sys, add_sub_add_left_eq_sub]
    have := (abs_sum_le_sum_abs ..).trans (sum_le_sum x)
    rw [sum_sub_distrib, sum_congr rfl step, sum_range_sub] at this
    rw [height, height, dN, eρ, ← sub_div, ← sub_div, abs_div, abs_of_pos k₁, div_le_iff₀' k₁]
    simpa [V] using this
  have := sum_le_sum fun i n => t i n c m
  have g (k : ℕ) : ∑ i ∈ range (k + 1), (i : ℝ) = (k + 1) / 2 * k := by
    induction k with | zero => simp | succ k h => rw [sum_range_succ, h]; push_cast; ring
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, g, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 k₀.ne' : (k : ℝ) ≠ 0), sum_const, card_range, nsmul_eq_mul] at this
  rw [← le_sub_iff_add_le, ← mul_div_assoc, div_le_iff₀ k₁]; push_cast at this; linarith

theorem exists_edge {U : Ultrafilter (ℝ × Finset (Word F) × ℕ)} (u : U ≤ stages F) (a : Tracks M f) (b : Tracks N f') (sys : ∀ j, (N j).sys = (M j).sys)
    (deg : Tendsto (fun j => (M j).deg / j) atTop (𝓝 d)) : ∃ μ, IsState μ ∧ Tendsto (height M - height N) U (𝓝 (μ (f - f'))) ∧
      ∀ g r r', Avoids M N g r r' → d * μ g + (r + r') / 2 ≤ d := by
  classical
  obtain ⟨x, -, l⟩ := (isCompact_closedBall (0 : ℝ) (1 + ‖f - f'‖)).ultrafilter_le_nhds' (U.map (height M - height N)) <|
    u <| (edge a b sys deg ∅ one_pos).mono fun q ⟨μ, s, e, _⟩ => by
      simpa using (abs_add_le ..).trans (add_le_add e (s.abs_le (f - f').norm_coe_le_norm))
  have (i : Finset _ × ℕ) := (((edge a b sys deg i.1 i.2.one_div_pos_of_nat).filter_mono u).and (Metric.tendsto_nhds.1 l _ i.2.one_div_pos_of_nat)).exists
  choose q h e using this
  choose μ s k t using h
  obtain ⟨V, w⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (Finset {i : C(F.Space, ℝ) × ℝ × ℝ // Avoids M N i.1 i.2.1 i.2.2} × ℕ))
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_snd.mono_left w)
  obtain ⟨ν, s, c⟩ := isCompact_states.ultrafilter_le_nhds' (V.map μ) (Ultrafilter.mem_map.2 (univ_mem' s))
  replace c := tendsto_pi_nhds.1 (show Tendsto μ V _ from c)
  have : Tendsto (μ · (f - f')) V (𝓝 x) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (by simp) (fun i => (dist_triangle_left ..).trans (add_le_add (k i) (e i).le)) (by simpa using z.add z))
  refine ⟨ν, s, tendsto_nhds_unique this (c _) ▸ l, fun g r r' h => ?_⟩
  refine (le_of_tendsto_of_tendsto (((c g).const_mul d).add_const _) (z.const_add d) ?_).trans (add_zero d).le
  filter_upwards [(tendsto_fst.mono_left w).eventually_ge_atTop {⟨(g, r, r'), h⟩}] with i m using t i ⟨(g, r, r'), h⟩ (by simpa using m)

end Grand.Weight
