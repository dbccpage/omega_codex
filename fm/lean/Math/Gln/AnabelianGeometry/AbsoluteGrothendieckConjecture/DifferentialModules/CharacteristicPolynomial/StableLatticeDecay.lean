import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.UnitBall

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem normalisedShiftedNabla_pow_mem (y : Point CC μ0 r) (x l : CC) (W : Submodule y.Ψ (Fin r → y.Ψ))
    (hsh : ∀ w ∈ W, y.sh x w ∈ W) : ∀ k : ℕ, ∀ w ∈ W, (normalisedShiftedNabla y x l ^ k) w ∈ W := by
  intro k
  induction k with
  | zero => intro w hw; simpa using hw
  | succ k ih =>
    intro w hw
    rw [pow_succ', Module.End.mul_apply]
    change l⁻¹ • y.sh x _ ∈ W
    rw [← algebraMap_smul y.Ψ l⁻¹ (y.sh x _)]
    exact W.smul_mem _ (hsh _ (ih w hw))

theorem exists_norm_normalisedShiftedNabla_pow_le (y : Point CC μ0 r) (x l : CC) (lam : ℝ) (hlam : 0 ≤ lam) (hl : lam < ‖l‖)
    {d : ℕ} (e : Fin d → Fin r → y.Ψ) (he : ∀ i, e i ∈ y.GrowthSpace₂ x lam) (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ i, ‖(normalisedShiftedNabla y x l ^ (N + 1)) (e i)‖ ≤ c := by
  have hlpos : 0 < ‖l‖ := lt_of_le_of_lt hlam hl
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (lam + ‖l‖) / 2 := ⟨_, rfl⟩
  have hls : lam < s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  choose K hK using fun i => he i s hls
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = s / ‖l‖ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hlpos]; linarith
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = ∑ i, |K i| := ⟨_, rfl⟩
  have hKt0 : 0 ≤ Kt := hKt ▸ Finset.sum_nonneg fun i _ => abs_nonneg _
  have hdec : ∀ i k, ‖(normalisedShiftedNabla y x l ^ k) (e i)‖ ≤ Kt * q ^ k := by
    intro i k
    rw [normalisedShiftedNabla_pow, LinearMap.smul_apply, norm_smul, norm_pow, norm_inv]
    have h2 : K i ≤ Kt := hKt ▸ (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    calc ‖l‖⁻¹ ^ k * ‖(y.sh x ^ k) (e i)‖ ≤ ‖l‖⁻¹ ^ k * (Kt * s ^ k) := by
          gcongr
          exact (hK i k).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      _ = Kt * q ^ k := by rw [hq, div_pow, inv_pow]; ring
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < c / (Kt + 1) by positivity) hq1
  refine ⟨N, fun i => (hdec i (N + 1)).trans ?_⟩
  have h1 : q ^ (N + 1) ≤ q ^ N := pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ N)
  have h2 : q ^ N * (Kt + 1) < c := (lt_div_iff₀ (by positivity)).mp hN
  calc Kt * q ^ (N + 1) ≤ Kt * q ^ N := mul_le_mul_of_nonneg_left h1 hKt0
    _ ≤ q ^ N * (Kt + 1) := by nlinarith [pow_nonneg hq0 N]
    _ ≤ c := h2.le

end
end AbsoluteGrothendieck.DifferentialModuleFamily
