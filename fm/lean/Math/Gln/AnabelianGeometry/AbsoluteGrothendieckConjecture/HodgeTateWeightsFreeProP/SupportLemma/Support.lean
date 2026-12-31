import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.SupportStatement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem prime_pow_dvd_iff_toZModPow_eq_zero (n : ℕ) (z : ℤ_[p]) :
    (p : ℤ_[p]) ^ n ∣ z ↔ PadicInt.toZModPow n z = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem isLocallyConstant_fun_toZModPow (n : ℕ) : IsLocallyConstant (fun z : ℤ_[p] => PadicInt.toZModPow n z) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  rw [Metric.isOpen_iff]
  intro z hz
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(p : ℝ) ^ (-(n : ℤ)), zpow_pos hp0 _, fun w hw => ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
  have hw' : ‖w - z‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw.le
  have := (PadicInt.norm_le_pow_iff_mem_span_pow (w - z) n).1 hw'
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at this
  rw [this, hz]

def addHomToMonoidHom {F : Type} [Group F] [TopologicalSpace F] (α : F → ℤ_[p]) (hα : IsContinuousPadicAddHom p α) :
    F →* Multiplicative ℤ_[p] where
  toFun g := Multiplicative.ofAdd (α g)
  map_one' := by
    have h := hα.2 1 1
    simp only [mul_one] at h
    have : α 1 = 0 := by
      have h2 : α 1 + α 1 = α 1 + 0 := by rw [add_zero]; exact h.symm
      exact add_left_cancel h2
    simp [this]
  map_mul' g h := by simp [hα.2 g h]

theorem addHomToMonoidHom_apply {F : Type} [Group F] [TopologicalSpace F] (α : F → ℤ_[p])
    (hα : IsContinuousPadicAddHom p α) (g : F) : Multiplicative.toAdd (addHomToMonoidHom p α hα g) = α g := rfl

theorem isContinuousPadicAddHom_map_pow {F : Type} [Group F] [TopologicalSpace F] (α : F → ℤ_[p])
    (hα : IsContinuousPadicAddHom p α) (g : F) (k : ℕ) : α (g ^ k) = (k : ℤ_[p]) * α g := by
  rw [← addHomToMonoidHom_apply p α hα, map_pow, toAdd_pow, nsmul_eq_mul, addHomToMonoidHom_apply]

theorem zmodPowHomKernelInf_dvd {F : Type} [Group F] [TopologicalSpace F] (α : F → ℤ_[p])
    (hα : IsContinuousPadicAddHom p α) (n : ℕ) (c : zmodPowHomKernelInf p (⊤ : Subgroup F) n) :
    (p : ℤ_[p]) ^ n ∣ α ((c : (⊤ : Subgroup F)) : F) := by
  let f : (⊤ : Subgroup F) →* Multiplicative (ZMod (p ^ n)) :=
    { toFun := fun g => Multiplicative.ofAdd (PadicInt.toZModPow n (α (g : F)))
      map_one' := by
        have := (addHomToMonoidHom p α hα).map_one
        have h1 : α 1 = 0 := congrArg Multiplicative.toAdd this
        simp [h1]
      map_mul' := fun g h => by simp [hα.2] }
  have hf : IsLocallyConstant f :=
    ((isLocallyConstant_fun_toZModPow p n).comp_continuous (hα.1.comp continuous_subtype_val)).comp
      (fun z => Multiplicative.ofAdd z)
  have hc : (c : (⊤ : Subgroup F)) ∈ f.ker := Subgroup.mem_iInf.1 c.2 ⟨f, hf⟩
  rw [MonoidHom.mem_ker] at hc
  rw [prime_pow_dvd_iff_toZModPow_eq_zero]
  exact hc

theorem secondMomentThreeLinesSupport_of_sum_average_decay (hab : abelianizationCoordinates p) (h0 : secondMomentLevelSum p) (h1 : secondMomentSubgroupAverage p)
    (h3 : secondMomentCosetSumDecay p) : secondMomentThreeLinesSupport p := by
  intro H0 F _ _ _ _ _ _ x y ρ hp2 hHyp n hn i j hij
  obtain ⟨α, β, hα, hβ, hαx, hαy, hβx, hβy⟩ := hab H0 F x y ρ hHyp
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [h0 H0 F x y ρ hHyp ⊤ (by simp) n (3 * n) (by omega)]
  refine finsum_eq_zero_of_forall_eq_zero fun c => ?_
  set c' : F := (((Quotient.out c : zmodPowHomKernelInf p ⊤ n) : (⊤ : Subgroup F)) : F) with hc'
  set a : F := x ^ (i : ℕ) * y ^ (j : ℕ) * c' with ha
  have hterm : ((⟨x ^ (i : ℕ) * y ^ (j : ℕ), Subgroup.mem_top _⟩ : (⊤ : Subgroup F)) *
      ((Quotient.out c : zmodPowHomKernelInf p ⊤ n) : (⊤ : Subgroup F)) : (⊤ : Subgroup F)) =
      ⟨a, Subgroup.mem_top a⟩ := Subtype.ext rfl
  rw [hterm]
  have hcα : (p : ℤ_[p]) ^ n ∣ α c' := zmodPowHomKernelInf_dvd p α hα n (Quotient.out c)
  have hcβ : (p : ℤ_[p]) ^ n ∣ β c' := zmodPowHomKernelInf_dvd p β hβ n (Quotient.out c)
  have hαa : α a = ((i : ℕ) : ℤ_[p]) + α c' := by
    rw [ha, hα.2, hα.2, isContinuousPadicAddHom_map_pow p α hα, isContinuousPadicAddHom_map_pow p α hα, hαx, hαy]; ring
  have hβa : β a = ((j : ℕ) : ℤ_[p]) + β c' := by
    rw [ha, hβ.2, hβ.2, isContinuousPadicAddHom_map_pow p β hβ, isContinuousPadicAddHom_map_pow p β hβ, hβx, hβy]; ring
  have hnat : ∀ k : ℕ, (p : ℤ_[p]) ^ n ∣ (k : ℤ_[p]) → p ^ n ∣ k := by
    intro k hk
    rw [prime_pow_dvd_iff_toZModPow_eq_zero, map_natCast] at hk
    exact (ZMod.natCast_eq_zero_iff k (p ^ n)).1 hk
  have hA : ¬ (p : ℤ_[p]) ^ n ∣ α a := by
    intro h
    have h' : (p : ℤ_[p]) ^ n ∣ ((i : ℕ) : ℤ_[p]) := by
      have := dvd_sub h hcα; rwa [hαa, add_sub_cancel_right] at this
    exact hij (Or.inl (Nat.eq_zero_of_dvd_of_lt (hnat _ h') i.2))
  have hB : ¬ (p : ℤ_[p]) ^ n ∣ β a := by
    intro h
    have h' : (p : ℤ_[p]) ^ n ∣ ((j : ℕ) : ℤ_[p]) := by
      have := dvd_sub h hcβ; rwa [hβa, add_sub_cancel_right] at this
    exact hij (Or.inr (Or.inl (Nat.eq_zero_of_dvd_of_lt (hnat _ h') j.2)))
  have hAB : ¬ (p : ℤ_[p]) ^ n ∣ α a - β a := by
    intro h
    have h' : (p : ℤ_[p]) ^ n ∣ ((i : ℕ) : ℤ_[p]) - ((j : ℕ) : ℤ_[p]) := by
      have := dvd_sub h (dvd_sub hcα hcβ)
      rwa [hαa, hβa, show ((i : ℕ) : ℤ_[p]) + α c' - (((j : ℕ) : ℤ_[p]) + β c') - (α c' - β c') =
        ((i : ℕ) : ℤ_[p]) - ((j : ℕ) : ℤ_[p]) by ring] at this
    rw [prime_pow_dvd_iff_toZModPow_eq_zero, map_sub, map_natCast, map_natCast, sub_eq_zero,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h'
    exact hij (Or.inr (Or.inr (Fin.ext h')))
  have hA0 : α a ≠ 0 := fun h => hA (h ▸ dvd_zero _)
  have hB0 : β a ≠ 0 := fun h => hB (h ▸ dvd_zero _)
  set l := min (α a).valuation (β a).valuation with hl
  obtain ⟨kA, hkA⟩ : ∃ k, (α a).valuation = l + k := ⟨(α a).valuation - l, by omega⟩
  obtain ⟨kB, hkB⟩ : ∃ k, (β a).valuation = l + k := ⟨(β a).valuation - l, by omega⟩
  have hk0 : kA = 0 ∨ kB = 0 := by omega
  set A0 : ℤ_[p] := (PadicInt.unitCoeff hA0 : ℤ_[p]) * (p : ℤ_[p]) ^ kA with hA0d
  set B0 : ℤ_[p] := (PadicInt.unitCoeff hB0 : ℤ_[p]) * (p : ℤ_[p]) ^ kB with hB0d
  have hAe : α a = (p : ℤ_[p]) ^ l * A0 := by
    calc α a = (PadicInt.unitCoeff hA0 : ℤ_[p]) * (p : ℤ_[p]) ^ (α a).valuation :=
          PadicInt.unitCoeff_spec hA0
      _ = (p : ℤ_[p]) ^ l * A0 := by rw [hkA, pow_add, hA0d]; ring
  have hBe : β a = (p : ℤ_[p]) ^ l * B0 := by
    calc β a = (PadicInt.unitCoeff hB0 : ℤ_[p]) * (p : ℤ_[p]) ^ (β a).valuation :=
          PadicInt.unitCoeff_spec hB0
      _ = (p : ℤ_[p]) ^ l * B0 := by rw [hkB, pow_add, hB0d]; ring
  let δf : F → ℤ_[p] := fun g => B0 * α g - A0 * β g
  have hδf : IsContinuousPadicAddHom p δf :=
    ⟨(continuous_const.mul hα.1).sub (continuous_const.mul hβ.1),
      fun g h => by simp only [δf, hα.2, hβ.2]; ring⟩
  set δ := addHomToMonoidHom p δf hδf with hδ
  have hδc : Continuous δ := continuous_ofAdd.comp hδf.1
  have hδx : Multiplicative.toAdd (δ x) = B0 := by
    show δf x = B0; simp only [δf, hαx, hβx]; ring
  have hδy : Multiplicative.toAdd (δ y) = -A0 := by
    show δf y = -A0; simp only [δf, hαy, hβy]; ring
  have hδz : Multiplicative.toAdd (δ (x * y)⁻¹) = A0 - B0 := by
    rw [map_inv, map_mul, toAdd_inv, toAdd_mul, hδx, hδy]; ring
  have hunit : IsUnit (Multiplicative.toAdd (δ x)) ∨ IsUnit (Multiplicative.toAdd (δ y)) := by
    rcases hk0 with h | h
    · right; rw [hδy, IsUnit.neg_iff, hA0d, h, pow_zero, mul_one]; exact Units.isUnit _
    · left; rw [hδx, hB0d, h, pow_zero, mul_one]; exact Units.isUnit _
  have hcusp : ∀ i3 : Fin 3, ¬ (p : ℤ_[p]) ^ n ∣ Multiplicative.toAdd (δ (threeCusps x y i3)) := by
    intro i3
    fin_cases i3
    · show ¬ (p : ℤ_[p]) ^ n ∣ Multiplicative.toAdd (δ x)
      rw [hδx]; intro h; exact hB (hBe ▸ dvd_mul_of_dvd_right h _)
    · show ¬ (p : ℤ_[p]) ^ n ∣ Multiplicative.toAdd (δ y)
      rw [hδy, dvd_neg]; intro h; exact hA (hAe ▸ dvd_mul_of_dvd_right h _)
    · show ¬ (p : ℤ_[p]) ^ n ∣ Multiplicative.toAdd (δ (x * y)⁻¹)
      rw [hδz]; intro h
      apply hAB
      rw [hAe, hBe, ← mul_sub]
      exact dvd_mul_of_dvd_right h _
  have hδa : δf a = 0 := by simp only [δf]; rw [hAe, hBe]; ring
  have hker : a ∈ kerModPPow p δ (3 * n) := by
    unfold kerModPPow
    rw [MonoidHom.mem_ker]
    show Multiplicative.ofAdd (PadicInt.toZModPow (3 * n) (δf a)) = 1
    rw [hδa, map_zero]; rfl
  obtain ⟨C, hC⟩ := h3 H0 F x y ρ hp2 hHyp α hα hαx hαy δ hδc hunit n hn hcusp a hker hA
  set K0 := ‖((p : ℂ_[p]) ^ (2 * n))⁻¹‖
  have hbound : ∀ N' : ℕ, 3 * n ≤ N' →
      ‖weightQuadraticFourier p ρ ⊤ (3 * n) ⟨a, Subgroup.mem_top a⟩‖ ≤ K0 * (p : ℝ) ^ C * ((p : ℝ)⁻¹) ^ N' := by
    intro N' hN'
    rw [h1 H0 F x y ρ hp2 hHyp δ hδc hunit (2 * n) (3 * n) N' (by omega) hN' a hker, norm_mul]
    have := hC N' hN'
    rw [Real.rpow_sub hp0, Real.rpow_natCast] at this
    calc _ ≤ K0 * ((p : ℝ) ^ C / (p : ℝ) ^ N') := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by rw [inv_pow, div_eq_mul_inv]; ring
  have htend : Tendsto (fun N' : ℕ => K0 * (p : ℝ) ^ C * ((p : ℝ)⁻¹) ^ N') atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hp0.le) (inv_lt_one_of_one_lt₀ hp1)
    simpa using this.const_mul (K0 * (p : ℝ) ^ C)
  have hle : ‖weightQuadraticFourier p ρ ⊤ (3 * n) ⟨a, Subgroup.mem_top a⟩‖ ≤ 0 :=
    ge_of_tendsto htend (eventually_atTop.2 ⟨3 * n, hbound⟩)
  exact norm_le_zero_iff.1 hle

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
