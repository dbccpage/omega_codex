import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.LevelSliceGrowth

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.D AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem growth_exponent_ratio_le (i A L m n₁ : ℕ) (hm : m = (i + A) * (L + 1) + L + 2 + n₁) :
    ((i * m + A : ℕ) : ℝ) * (((L + 2 : ℕ) : ℝ) - 1) / ((m : ℝ) - 1) ≤ (i : ℝ) * (L + 1) + 1 := by
  subst hm
  have h0 : (0 : ℝ) ≤ ((i : ℝ) + A) * (L + 1) := by positivity
  have hn : (0 : ℝ) ≤ (n₁ : ℝ) := by positivity
  have hL : (0 : ℝ) ≤ (L : ℝ) := by positivity
  have hpos : (0 : ℝ) < (((i + A) * (L + 1) + L + 2 + n₁ : ℕ) : ℝ) - 1 := by
    push_cast; linarith
  rw [div_le_iff₀ hpos]
  push_cast
  nlinarith

theorem sliceBoundHigherOrder_of_sliceFourierBound (hNu : SliceFourierBound p) : SliceBoundHigherOrder p := by
  intro hW ι _ μ Ψ s s'' k C₀ hD i hO
  classical
  obtain ⟨hFZ, -, -, hC2, hCk, ⟨e₁, e₂, h11, -, -, -⟩, -⟩ := hD
  obtain ⟨C, n₁, hC⟩ := hO
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpR1 : (1 : ℝ) < p := by exact_mod_cast hp1
  have hpR0 : (0 : ℝ) < p := by linarith
  have hp0' : (p : ℝ) ≠ 0 := hpR0.ne'
  have hh : Fintype.card ι ≠ 0 := by
    intro h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    have : e₁ = 0 := Subsingleton.elim _ _
    rw [this, map_zero] at h11
    exact zero_ne_one h11
  obtain ⟨A₀, hA₀⟩ := pow_unbounded_of_one_lt (max C 1) hpR1
  set L := Nat.log p (Fintype.card ι) with hL
  set A := A₀ + (i + 1) * k - C₀ with hA
  set m := (i + A) * (L + 1) + L + 2 + n₁ with hm
  refine ⟨m, fun y₀ x g hg => ?_⟩
  obtain ⟨g1, hg1⟩ := exists_indicator_of_isClopen (SL p s s'' k C₀ m y₀) (SL_clopen s s'' k C₀ m y₀)
  set N := 2 * m + k + C₀ with hN
  let ν : Dist p (Lat p ι) := ((p : ℂ_[p]) ^ N) • push p (res p μ g1) (projectOffForms s s'' e₁ e₂)
  have hν : ∀ f, ν f = (p : ℂ_[p]) ^ N * μ (g1 * LocallyConstant.comap (projectOffForms s s'' e₁ e₂) f) :=
    fun f => rfl
  have hnormN : ‖(p : ℂ_[p]) ^ N‖ = ((p : ℝ)⁻¹) ^ N := by rw [norm_pow, d_norm_p_C]
  have hFT : FT p ν 1 := by
    intro ψ hψ0 hψ
    rw [hν]
    refine hNu ι μ s s'' k C₀ m y₀ g1 hFZ hg1 (LocallyConstant.comap (projectOffForms s s'' e₁ e₂) ψ) ?_ ?_
    · rw [LocallyConstant.coe_comap_apply, projectOffForms_zero]; exact hψ0
    · intro a b
      rw [LocallyConstant.coe_comap_apply, LocallyConstant.coe_comap_apply,
        LocallyConstant.coe_comap_apply, projectOffForms_add]
      exact hψ _ _
  have hcell : ∀ a f, IsInd p f (cell p m a) → ‖ν f‖ ≤ (p : ℝ) ^ (((i * m + A : ℕ)) : ℝ) := by
    intro a f hf
    have hS : IsInd p (g1 * LocallyConstant.comap (projectOffForms s s'' e₁ e₂) f)
        (SL p s s'' k C₀ m y₀ ∩ (projectOffForms s s'' e₁ e₂) ⁻¹' cell p m a) := by
      intro y
      rw [LocallyConstant.mul_apply, LocallyConstant.coe_comap_apply]
      constructor
      · rintro ⟨h1, h2⟩
        rw [(hg1 y).1 h1, (hf _).1 h2, mul_one]
      · intro hy
        by_cases h1 : y ∈ SL p s s'' k C₀ m y₀
        · rw [(hg1 y).1 h1, (hf _).2 (fun h2 => hy ⟨h1, h2⟩), mul_zero]
        · rw [(hg1 y).2 h1, zero_mul]
    have hB : ‖μ (g1 * LocallyConstant.comap (projectOffForms s s'' e₁ e₂) f)‖ ≤
        max C 1 * (p : ℝ) ^ ((i + 2) * (m + k)) := by
      refine unions_of_cells_bound ι μ _ (m + k) _ (by positivity) ?_ ?_ _ hS
      · rintro y ⟨h1, h2⟩ z hz
        have hyy : y ∈ cell p 1 y := fun j => by
          rw [sub_self, norm_zero]; exact (prime_zpow_pos _).le
        refine ⟨(SL_cells s s'' k C₀ m y₀ y hCk.le (by omega) y ⟨h1, hyy⟩ hz).1, ?_⟩
        have hz' : z ∈ cell p m y := fun j => (hz j).trans (zpow_le (by push_cast; omega))
        have hc := projectOffForms_cell s s'' e₁ e₂ y z m hz'
        intro j
        have e3 : projectOffForms s s'' e₁ e₂ z j - a j =
            (projectOffForms s s'' e₁ e₂ z j - projectOffForms s s'' e₁ e₂ y j) + (projectOffForms s s'' e₁ e₂ y j - a j) := by ring
        rw [e3]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc j) (h2 j))
      · intro a' ha' g' hg'
        have haU : a' ∈ FormCongruentOneSet p s k := ha'.1.1.trans (zpow_le (by push_cast; omega))
        have := hC (m + k) (by omega) a' haU g' hg'
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [hν, norm_mul, hnormN, Real.rpow_natCast]
    have hexp : A₀ + (i + 2) * (m + k) = (i * m + A) + N := by
      have hk' : C₀ ≤ (i + 1) * k := le_trans hCk.le (Nat.le_mul_of_pos_left k (by omega))
      have e4 : (i + 2) * (m + k) = i * m + (i + 1) * k + 2 * m + k := by ring
      omega
    calc ((p : ℝ)⁻¹) ^ N * ‖μ (g1 * LocallyConstant.comap (projectOffForms s s'' e₁ e₂) f)‖
        ≤ ((p : ℝ)⁻¹) ^ N * ((p : ℝ) ^ A₀ * (p : ℝ) ^ ((i + 2) * (m + k))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hB.trans (mul_le_mul_of_nonneg_right hA₀.le (by positivity))
      _ = (p : ℝ) ^ (i * m + A) := by
          have e9 : (p : ℝ) ^ A₀ * (p : ℝ) ^ ((i + 2) * (m + k)) = (p : ℝ) ^ (i * m + A) * (p : ℝ) ^ N := by
            rw [← pow_add, ← pow_add, hexp]
          rw [e9, inv_pow, mul_comm ((p : ℝ) ^ (i * m + A)) _, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ hp0'), one_mul]
  have hx0 : (0 : ℝ) ≤ ((i * m + A : ℕ) : ℝ) := by positivity
  have hn2 : 2 ≤ L + 2 := by omega
  have hnm : L + 2 ≤ m := by omega
  set a₁ : Lat p ι := x - e₁ - y₀ • e₂ with ha₁
  have hWb := hW ι ν (L + 2) m _ hn2 hnm hx0 hFT hcell a₁ _ (cellIndicator_ind (p := p) 1 a₁)
  have hE1 := growth_exponent_ratio_le i A L m n₁ hm
  have hE2 : (Fintype.card ι : ℝ) * (p : ℝ) ^ (1 - ((L + 2 : ℕ) : ℝ)) ≤ 1 := by
    have e5 : (1 - ((L + 2 : ℕ) : ℝ)) = -((L + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e5, Real.rpow_neg hpR0.le, Real.rpow_natCast]
    have hlt : (Fintype.card ι : ℝ) < (p : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self hp1 _
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hlt.le
  have le_preimage_slice_box : ((i * m + A : ℕ) : ℝ) * (((L + 2 : ℕ) : ℝ) - 1) / ((m : ℝ) - 1) +
      (Fintype.card ι : ℝ) * (p : ℝ) ^ (1 - ((L + 2 : ℕ) : ℝ)) ≤ ((i * (L + 1) + 2 : ℕ) : ℝ) := by
    have e8 : ((i * (L + 1) + 2 : ℕ) : ℝ) = (i : ℝ) * (L + 1) + 1 + 1 := by push_cast; ring
    rw [e8]
    linarith
  have hpow : (p : ℝ) ^ (i * (L + 1) + 2) ≤ (p : ℝ) ^ (i + 2) * (Fintype.card ι : ℝ) ^ i := by
    have hpl : (p : ℝ) ^ L ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pow_log_le_self p hh
    calc (p : ℝ) ^ (i * (L + 1) + 2) = (p : ℝ) ^ (i + 2) * ((p : ℝ) ^ L) ^ i := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ _ := by gcongr
  have hν1 : ‖ν (cellIndicator 1 a₁)‖ ≤ (p : ℝ) ^ (i + 2) * (Fintype.card ι : ℝ) ^ i := by
    refine hWb.trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le hpR1.le le_preimage_slice_box).trans ?_
    rw [Real.rpow_natCast]
    exact hpow
  have hgeq : g = g1 * LocallyConstant.comap (projectOffForms s s'' e₁ e₂) (cellIndicator 1 a₁) := by
    ext y
    rw [LocallyConstant.mul_apply, LocallyConstant.coe_comap_apply, cellIndicator_apply]
    by_cases h1 : y ∈ SL p s s'' k C₀ m y₀
    · rw [(hg1 y).1 h1, one_mul]
      have hiff : projectOffForms s s'' e₁ e₂ y ∈ cell p 1 a₁ ↔ y ∈ cell p 1 x := by
        refine forall_congr' fun j => ?_
        have e6 : projectOffForms s s'' e₁ e₂ y j - a₁ j =
            y j - (x j + ((s y - 1) * e₁ j + (s'' y - y₀) * e₂ j)) := by
          rw [projectOffForms_apply, ha₁]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e6]
        apply padicInt_norm_sub_le_iff_of_norm_sub_le
        have ht1 : ‖(s y - 1) * e₁ j‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
            (h1.1.trans (zpow_le (by push_cast; omega)))
        have ht2 : ‖(s'' y - y₀) * e₂ j‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
            (h1.2.trans (zpow_le (by push_cast; omega)))
        have e7 : x j + ((s y - 1) * e₁ j + (s'' y - y₀) * e₂ j) - x j =
            (s y - 1) * e₁ j + (s'' y - y₀) * e₂ j := by ring
        rw [e7]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht1 ht2)
      by_cases h2 : y ∈ cell p 1 x
      · rw [(hg y).1 ⟨h1, h2⟩, if_pos (hiff.2 h2)]
      · rw [(hg y).2 (fun h => h2 h.2), if_neg (fun h => h2 (hiff.1 h))]
    · rw [(hg1 y).2 h1, zero_mul, (hg y).2 (fun h => h1 h.1)]
  have hmain : ‖ν (cellIndicator 1 a₁)‖ = ((p : ℝ)⁻¹) ^ N * ‖μ g‖ := by
    rw [hν, ← hgeq, norm_mul, hnormN]
  rw [hmain] at hν1
  calc ‖μ g‖ = (p : ℝ) ^ N * (((p : ℝ)⁻¹) ^ N * ‖μ g‖) := by
        rw [inv_pow]; field_simp
    _ ≤ (p : ℝ) ^ N * ((p : ℝ) ^ (i + 2) * (Fintype.card ι : ℝ) ^ i) := by gcongr
    _ = _ := by ring

theorem sliceBoundHigherOrder_holds : SliceBoundHigherOrder p := sliceBoundHigherOrder_of_sliceFourierBound sliceFourierBound_holds

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
