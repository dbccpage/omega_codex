import Gln.GaussianModel.AllRanks.TestFunctions.WaveExpansion

noncomputable section

namespace Grand.Test

open MeasureTheory Filter Topology 𝔸

variable {α ι E F : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ}
  {l : Filter α} {φ : α → Test ι E} {ψ : Test ι E}

structure Steady (φ : α → Test ι E) (l : Filter α) (N : ℕ) : Prop where
  ne_zero : N ≠ 0
  level : ∀ᶠ a in l, (φ a).level ∣ N
  le (k : ℕ) : ∃ M, ∀ᶠ a in l, (φ a).seminorm k ≤ M

theorem Steady.tendsto_coeff [l.IsCountablyGenerated] (s : Steady φ l N) (t : ∀ x, Tendsto (φ · x) l (𝓝 (ψ x))) (j) :
    Tendsto (fun a => coeff j (φ a)) l (𝓝 (coeff j ψ)) :=
  have ⟨M, h⟩ := s.le 0
  tendsto_integral_filter_of_dominated_convergence (fun x => ‖modulatedWindow j x‖ * M) (.of_forall fun a => ((modulatedWindow j).mul (φ a)).integrable.1)
    (h.mono fun a b => .of_forall fun x => (norm_smul ..).trans_le (mul_le_mul_of_nonneg_left (((φ a).norm_le_seminorm 0 x).trans b) (norm_nonneg _)))
    ((modulatedWindow j).integrable.norm.mul_const M) (.of_forall fun x => (t x).const_smul _)

theorem steady_act [DecidableEq ι] (ψ : Test ι E) {K : Set (GL ι 𝔸)} (c : IsCompact K) : ∃ N, Steady (fun g : GL ι 𝔸 => g • ψ) (𝓟 K) N :=
  have ⟨D, n, _, _, h⟩ := LevelSeminormBound.of_compact c
  ⟨D * ψ.level, by simpa, fun g m => (h g m).dvd (act_apply g ψ), fun k => ⟨_, fun g m => (h g m).le (act_apply g ψ) k⟩⟩

theorem Steady.comp {β : Type} {m : Filter β} {f : β → α} (s : Steady φ l N) (t : Tendsto f m l) : Steady (fun b => φ (f b)) m N :=
  ⟨s.ne_zero, t.eventually s.level, fun k => (s.le k).imp fun _ => t.eventually⟩

variable [CompleteSpace E]

theorem Steady.tendsto [l.IsCountablyGenerated] (s : Steady φ l N) (t : ∀ x, Tendsto (φ · x) l (𝓝 (ψ x))) (k) :
    Tendsto (fun a => (φ a - ψ).seminorm k) l (𝓝 0) := by
  obtain ⟨A, -, w⟩ := seminorm_wave_le_size_pow ι k
  obtain ⟨m, C, p, h⟩ := coeff_le_weight ι E k
  obtain ⟨M, b⟩ := s.le m
  have le (χ : Test ι E) : χ.seminorm k ≤ A * ∑' j : WaveIndex ι, j.size ^ k * ‖coeff j χ‖ := (χ.sums_wave_smulRight_coeff.seminorm_le k).trans <|
    hasSum_le (fun j => by grw [seminorm_smulRight_le, w, mul_assoc]) (χ.sums_wave_smulRight_coeff.summable k).hasSum ((χ.summable_coeff k).hasSum.mul_left A)
  have := tendsto_tsum_of_dominated_convergence (𝓕 := l) (f := fun a (j : WaveIndex ι) => j.size ^ k * ‖coeff j (φ a - ψ)‖) (g := fun _ => 0)
    ((WaveIndex.summable_weight ι).mul_left (C * ((N * ψ.level : ℕ) ^ (9 * Fintype.card ι) * (M + ψ.seminorm m))))
    (fun j => by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (s.tendsto_coeff t j)).const_mul (j.size ^ k)) <| by
      filter_upwards [s.level, b] with a d b j
      have := j.one_le_size
      have := j.one_le_weight
      have := (φ a - ψ).seminorm_nonneg m
      refine (Real.norm_of_nonneg (by positivity)).trans_le ((h _ j).trans ?_)
      gcongr
      exacts [Nat.le_of_dvd (mul_pos s.ne_zero.bot_lt ψ.level_pos) (level_sub_dvd (d.mul_right _) (dvd_mul_left ..)), (seminorm_sub_le ..).trans (by gcongr)]
  exact squeeze_zero (fun _ => seminorm_nonneg ..) (fun _ => le _) (by simpa only [tsum_zero, mul_zero] using this.const_mul A)

theorem Steady.tendsto_apply [l.IsCountablyGenerated] (s : Steady φ l N) (t : ∀ x, Tendsto (φ · x) l (𝓝 (ψ x))) (d : ψ.level ∣ N)
    {T : Test ι E →ₗ[ℝ] F} (b : BoundedAt T N) : Tendsto (fun a => T (φ a)) l (𝓝 (T ψ)) := by
  obtain ⟨k, C, b⟩ := b
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (s.level.mono fun a h => map_sub T .. ▸ b _ (level_sub_dvd h d))
    (by simpa only [mul_zero] using (s.tendsto t k).const_mul C))

instance _root_.Grand.𝔸.secondCountable_GL [DecidableEq ι] : SecondCountableTopology (GL ι 𝔸) :=
  have : SecondCountableTopology (Matrix ι ι 𝔸) := inferInstanceAs (SecondCountableTopology (ι → ι → 𝔸))
  have := (MulOpposite.opHomeomorph (M := Matrix ι ι 𝔸)).symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

instance _root_.Grand.𝔸.locallyCompact_GL [DecidableEq ι] : LocallyCompactSpace (GL ι 𝔸) :=
  have : LocallyCompactSpace (Matrix ι ι 𝔸) := inferInstanceAs (LocallyCompactSpace (ι → ι → 𝔸))
  inferInstance

theorem continuous_act [DecidableEq ι] {T : Test ι E →ₗ[ℝ] F} (b : ∀ N ≠ 0, BoundedAt T N) (ψ : Test ι E) : Continuous fun g : GL ι 𝔸 => T (g • ψ) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨K, c, m⟩ := exists_compact_mem_nhds g
  obtain ⟨N, s⟩ := ψ.steady_act c
  replace s := s.comp (f := id) (tendsto_principal.2 m)
  have (x : ι → 𝔸) : Continuous fun g : GL ι 𝔸 => (g • ψ) x := ψ.continuous.comp (Units.continuous_coe_inv.matrix_mulVec (continuous_const (y := x)))
  exact s.tendsto_apply (ψ := g • ψ) (fun x => (this x).tendsto g) s.level.self_of_nhds (b N s.ne_zero)

end Grand.Test
