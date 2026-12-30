import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.Estimates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.SubstitutionGaussNorm

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ Filter Topology Finsupp

noncomputable section

theorem seq_max (a : ℕ → ℝ) (ht : Tendsto a atTop (𝓝 0)) (hpos : 0 < ⨆ n, a n) :
    ∃ i, a i = ⨆ n, a n ∧ ∀ k, i < k → a k < ⨆ n, a n := by
  set A := ⨆ n, a n with hAdef
  have hbdd : BddAbove (Set.range a) := by
    rw [← Nat.cofinite_eq_atTop] at ht
    exact ht.bddAbove_range_of_cofinite
  have hle : ∀ n, a n ≤ A := fun n => le_ciSup hbdd n
  have hS : {n | A / 2 ≤ a n}.Finite := by
    have h := ht.eventually (gt_mem_nhds (half_pos hpos))
    rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite] at h
    simpa [not_lt] using h
  obtain ⟨n1, hn1⟩ : ∃ n, A / 2 < a n := by
    by_contra h
    push Not at h
    have : A ≤ A / 2 := ciSup_le h
    linarith
  have hF : hS.toFinset.Nonempty := ⟨n1, by simp [hn1.le]⟩
  obtain ⟨n0, hn0F, hn0⟩ := hS.toFinset.exists_max_image a hF
  have hn0' : A / 2 ≤ a n0 := by simpa using hn0F
  have hmax : a n0 = A := by
    apply le_antisymm (hle n0)
    apply ciSup_le
    intro n
    by_cases hn : A / 2 ≤ a n
    · exact hn0 n (by simp [hn])
    · push Not at hn
      linarith
  have hE : {n | a n = A}.Finite :=
    hS.subset fun n (hn : a n = A) => show A / 2 ≤ a n by rw [hn]; linarith
  have hEn : hE.toFinset.Nonempty := ⟨n0, by simp [hmax]⟩
  refine ⟨hE.toFinset.max' hEn, ?_, ?_⟩
  · have := hE.toFinset.max'_mem hEn
    simpa using this
  · intro k hk
    refine lt_of_le_of_ne (hle k) fun hkA => ?_
    have hk' : k ∈ hE.toFinset := by simp [hkA]
    exact absurd (hE.toFinset.le_max' k hk') (not_le.mpr hk)

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] {r : ℝ}

theorem gauss_mul_ge (hr : 0 < r) {f g : MvPowerSeries (Fin 1) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) (hg : g ∈ tateAlgebraEqualRadius Cp 1 r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) f * polyradiusGaussNorm (fun _ : Fin 1 => r) g ≤
      polyradiusGaussNorm (fun _ : Fin 1 => r) (f * g) := by
  set A := polyradiusGaussNorm (fun _ : Fin 1 => r) f with hAdef
  set B := polyradiusGaussNorm (fun _ : Fin 1 => r) g with hBdef
  have hA0 : 0 ≤ A := discGaussNorm_nonneg r f
  have hB0 : 0 ≤ B := discGaussNorm_nonneg r g
  have hfg := mul_mem hf hg
  rcases hA0.eq_or_lt with hA | hA
  · rw [← hA, zero_mul]; exact discGaussNorm_nonneg r _
  rcases hB0.eq_or_lt with hB | hB
  · rw [← hB, mul_zero]; exact discGaussNorm_nonneg r _
  have hAe : A = ⨆ n, ‖oneVarMvSeriesCoeff f n‖ * r ^ n := discGaussNorm_eq_iSup r f
  have hBe : B = ⨆ n, ‖oneVarMvSeriesCoeff g n‖ * r ^ n := discGaussNorm_eq_iSup r g
  obtain ⟨i, hi, hi'⟩ := seq_max (fun n => ‖oneVarMvSeriesCoeff f n‖ * r ^ n)
    ((mem_tateAlgebraEqualRadius_iff_tendsto r f).1 hf) (hAe ▸ hA)
  obtain ⟨j, hj, hj'⟩ := seq_max (fun n => ‖oneVarMvSeriesCoeff g n‖ * r ^ n)
    ((mem_tateAlgebraEqualRadius_iff_tendsto r g).1 hg) (hBe ▸ hB)
  rw [← hAe] at hi hi'
  rw [← hBe] at hj hj'
  have hfa : ∀ n, ‖oneVarMvSeriesCoeff f n‖ * r ^ n ≤ A := fun n => norm_oneVarCoeff_mul_pow_le_gaussNorm r f hf n
  have hgb : ∀ n, ‖oneVarMvSeriesCoeff g n‖ * r ^ n ≤ B := fun n => norm_oneVarCoeff_mul_pow_le_gaussNorm r g hg n
  have hc : oneVarMvSeriesCoeff (f * g) (i + j) = oneVarMvSeriesCoeff f i * oneVarMvSeriesCoeff g j +
      ∑ kl ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), oneVarMvSeriesCoeff f kl.1 * oneVarMvSeriesCoeff g kl.2 := by
    have hmem0 : ((i, j) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [oneVarMvSeriesCoeff, coeff_single_mul_eq_sum_antidiagonal, ← Finset.add_sum_erase _ _ hmem0]
  have hrpos : 0 < r ^ (i + j) := pow_pos hr _
  have hlt : ∀ kl ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j),
      ‖oneVarMvSeriesCoeff f kl.1 * oneVarMvSeriesCoeff g kl.2‖ * r ^ (i + j) < A * B := by
    intro kl hkl
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hkl
    have hs : kl.1 + kl.2 = i + j := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
    have e : ‖oneVarMvSeriesCoeff f kl.1 * oneVarMvSeriesCoeff g kl.2‖ * r ^ (i + j) =
        (‖oneVarMvSeriesCoeff f kl.1‖ * r ^ kl.1) * (‖oneVarMvSeriesCoeff g kl.2‖ * r ^ kl.2) := by
      rw [norm_mul, ← hs, pow_add]; ring
    rw [e]
    have h1 := hfa kl.1
    have h2 := hgb kl.2
    have hn1 : 0 ≤ ‖oneVarMvSeriesCoeff f kl.1‖ * r ^ kl.1 := by positivity
    have hn2 : 0 ≤ ‖oneVarMvSeriesCoeff g kl.2‖ * r ^ kl.2 := by positivity
    rcases lt_or_ge i kl.1 with hki | hki
    · have h3 := hi' kl.1 hki
      calc _ ≤ (‖oneVarMvSeriesCoeff f kl.1‖ * r ^ kl.1) * B := mul_le_mul_of_nonneg_left h2 hn1
        _ < A * B := mul_lt_mul_of_pos_right h3 hB
    · have hlj : j < kl.2 := by
        rcases hki.lt_or_eq with h | h
        · omega
        · exfalso
          apply hne
          ext
          · exact h
          · simp only; omega
      have h3 := hj' kl.2 hlj
      calc _ ≤ A * (‖oneVarMvSeriesCoeff g kl.2‖ * r ^ kl.2) := mul_le_mul_of_nonneg_right h1 hn2
        _ < A * B := mul_lt_mul_of_pos_left h3 hA
  have hrest : ‖∑ kl ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), oneVarMvSeriesCoeff f kl.1 * oneVarMvSeriesCoeff g kl.2‖ *
      r ^ (i + j) < A * B := by
    rcases ((Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j)).eq_empty_or_nonempty with hs | hs
    · rw [hs, Finset.sum_empty, norm_zero, zero_mul]; positivity
    · obtain ⟨kl0, hkl0, hmax⟩ := ((Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j)).exists_max_image
        (fun kl => ‖oneVarMvSeriesCoeff f kl.1 * oneVarMvSeriesCoeff g kl.2‖) hs
      have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax
      calc _ ≤ ‖oneVarMvSeriesCoeff f kl0.1 * oneVarMvSeriesCoeff g kl0.2‖ * r ^ (i + j) :=
            mul_le_mul_of_nonneg_right hsum hrpos.le
        _ < A * B := hlt kl0 hkl0
  have hmain : ‖oneVarMvSeriesCoeff f i * oneVarMvSeriesCoeff g j‖ * r ^ (i + j) = A * B := by
    rw [← hi, ← hj, norm_mul, pow_add]; ring
  have hyx : ‖∑ kl ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), oneVarMvSeriesCoeff f kl.1 * oneVarMvSeriesCoeff g kl.2‖ <
      ‖oneVarMvSeriesCoeff f i * oneVarMvSeriesCoeff g j‖ :=
    lt_of_mul_lt_mul_right (hrest.trans_eq hmain.symm) hrpos.le
  have hnorm : ‖oneVarMvSeriesCoeff (f * g) (i + j)‖ = ‖oneVarMvSeriesCoeff f i * oneVarMvSeriesCoeff g j‖ := by
    rw [hc, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hyx.ne', max_eq_left hyx.le]
  calc A * B = ‖oneVarMvSeriesCoeff (f * g) (i + j)‖ * r ^ (i + j) := by rw [hnorm, hmain]
    _ ≤ _ := norm_oneVarCoeff_mul_pow_le_gaussNorm r (f * g) hfg (i + j)

theorem oneVarGaussNorm_one (_hr : 0 < r) : polyradiusGaussNorm (fun _ : Fin 1 => r) (1 : MvPowerSeries (Fin 1) Cp) = 1 := by
  refine le_antisymm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.oneVarGaussNorm_one_le ?_
  have h := norm_oneVarCoeff_mul_pow_le_gaussNorm r (1 : MvPowerSeries (Fin 1) Cp) (one_mem _) 0
  rw [oneVarMvSeriesCoeff, single_zero, coeff_zero_one, norm_one, pow_zero, one_mul] at h
  exact h

theorem oneVarGaussNorm_mul (hr : 0 < r) {f g : MvPowerSeries (Fin 1) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) (hg : g ∈ tateAlgebraEqualRadius Cp 1 r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (f * g) =
      polyradiusGaussNorm (fun _ : Fin 1 => r) f * polyradiusGaussNorm (fun _ : Fin 1 => r) g :=
  le_antisymm (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.oneVarGaussNorm_mul_le hr.le hf hg) (gauss_mul_ge hr hf hg)

theorem oneVarGaussNorm_pow (hr : 0 < r) {f : MvPowerSeries (Fin 1) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) : ∀ m : ℕ,
    polyradiusGaussNorm (fun _ : Fin 1 => r) (f ^ m) = polyradiusGaussNorm (fun _ : Fin 1 => r) f ^ m
  | 0 => by rw [pow_zero, pow_zero]; exact oneVarGaussNorm_one hr
  | m + 1 => by
      rw [pow_succ, pow_succ, oneVarGaussNorm_mul hr (pow_mem hf m) hf, oneVarGaussNorm_pow hr hf m]

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps
