import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Basic

namespace AbsoluteGrothendieck.SenDataFromTilt.D0

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

def cyclotomicDiffQuotient (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : ℂ_[p] :=
  ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (σ • x - x)

theorem cyclotomicDiffQuotient_mem_cyclotomicTowerClosure (σ : padicInertiaSubgroup p) {x : ℂ_[p]} (hx : x ∈ cyclotomicTowerClosure p) : cyclotomicDiffQuotient σ x ∈ cyclotomicTowerClosure p := by
  unfold cyclotomicDiffQuotient
  rw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.b_iota, ← map_inv₀]
  exact algebraMap_mul_mem_cyclotomicTowerClosure _ (sub_mem_cyclotomicTowerClosure (inertia_smul_mem_cyclotomicTowerClosure σ x hx) hx)

theorem inertiaCyclotomicCharVal_ne_one_of_norm_sub_one {γ : padicInertiaSubgroup p} {l : ℕ} (h : ‖inertiaCyclotomicCharVal p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ))) :
    inertiaCyclotomicCharVal p γ ≠ 1 := by
  intro h1
  rw [h1, sub_self, norm_zero] at h
  exact (zpow_pos (by exact_mod_cast hp.out.pos : (0 : ℝ) < p) _).ne' h.symm

theorem differenceQuotient_limit_eq_zero_of_fixed (hp3 : 3 ≤ p) (hT23 : cyclotomicTateSenProjection p) (H1 : Subgroup (padicInertiaSubgroup p))
    (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (c d : ℂ_[p]) (hc : c ∈ cyclotomicTowerClosure p)
    (hlim : Tendsto (fun σ => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (σ • c - c) - d‖)
      (𝓝[{σ | σ ∈ H1 ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0)) : d = 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hnear : ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (1 : padicInertiaSubgroup p), ∀ σ ∈ U, σ ∈ H1 → inertiaCyclotomicCharVal p σ ≠ 1 →
      ‖cyclotomicDiffQuotient σ c - d‖ < ε := by
    intro ε hε
    have h := hlim.eventually (gt_mem_nhds hε)
    rw [eventually_nhdsWithin_iff] at h
    exact ⟨_, h, fun σ hσ h1 h2 => hσ ⟨h1, h2⟩⟩
  have hd : d ∈ cyclotomicTowerClosure p := by
    intro h hh
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨U, hU, hUε⟩ := hnear ε hε
    obtain ⟨γ, hγH, hγU, l, -, -, hγl⟩ := exists_mem_nhds_norm_cyclotomicChar_sub_one_eq hp3 H1 hH1 U hU 0
    have hQ := hUε γ hγU hγH (inertiaCyclotomicCharVal_ne_one_of_norm_sub_one hγl)
    have hQf : h • cyclotomicDiffQuotient γ c = cyclotomicDiffQuotient γ c := cyclotomicDiffQuotient_mem_cyclotomicTowerClosure γ hc h hh
    have e : h • d - d = -(h • (cyclotomicDiffQuotient γ c - d) - (cyclotomicDiffQuotient γ c - d)) := by
      erw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_smul_sub, hQf]; ring
    erw [e]
    rw [norm_neg, zero_add]
    refine ((padicComplex_norm_sub_le_max₂ _ _).trans (max_le ?_ le_rfl)).trans hQ.le
    erw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_isom]
  have hbound : ∀ ε : ℝ, 0 < ε → ‖d‖ ≤ p * ε := by
    intro ε hε
    obtain ⟨m, hm, z, hz, hdz⟩ := AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.ax_exists_cyclotomic_approx_of_fixed (AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.compatRootOfUnity p)
      (fun m _ => AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.compatRootOfUnity_prim m) d hd ε hε
    obtain ⟨U, hU, hUε⟩ := hnear ε hε
    obtain ⟨γ, hγH, hγU, l, hml, hl1, hγl⟩ := exists_mem_nhds_norm_cyclotomicChar_sub_one_eq hp3 H1 hH1 U hU m
    obtain ⟨R, hRK, hRid, hRγ, hRb, -⟩ := hT23 l γ hl1 hγl
    set C2 : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) with hC2
    have hC2p : C2 ≤ p := by
      have hexp : 1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (l - 1) := one_le_pow₀ hp1.le
        have h2 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
          have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
          linarith
        nlinarith
      calc C2 ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1.le hexp
        _ = p := Real.rpow_one _
    have hC21 : 1 ≤ C2 := Real.one_le_rpow hp1.le (by positivity)
    have hKl : ∀ x ∈ cyclotomicLevelClosure p l, x ∈ cyclotomicTowerClosure p := fun x hx h hh => by
      refine hx h ?_
      have : inertiaCyclotomicChar p h = 1 := hh
      simp only [cyclotomicCharValue, this, Units.val_one, sub_self, norm_zero]
      positivity
    have hzl : z ∈ cyclotomicLevelClosure p l := fun σ hσ =>
      smul_eq_self_of_mem_cyclotomicLayer m _ (AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.compatRootOfUnity_prim m) σ
        (hσ.trans (zpow_le_zpow_right₀ hp1.le (by omega))) z hz
    have hRQ : R (cyclotomicDiffQuotient γ c) = 0 := by
      unfold cyclotomicDiffQuotient
      rw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.b_iota, ← map_inv₀,
        map_padic_mul_of_bounded_additive R C2 (by positivity) hRb _ _ (sub_mem_cyclotomicTowerClosure (inertia_smul_mem_cyclotomicTowerClosure γ c hc) hc),
        map_sub, hRγ c hc, hRK c hc γ hγl.le, sub_self, mul_zero]
    have hQ := hUε γ hγU hγH (inertiaCyclotomicCharVal_ne_one_of_norm_sub_one hγl)
    have hRd : ‖R d‖ ≤ C2 * ε := by
      have e : R d = R (d - cyclotomicDiffQuotient γ c) := by rw [map_sub, hRQ, sub_zero]
      rw [e]
      refine (hRb _ (sub_mem_cyclotomicTowerClosure hd (cyclotomicDiffQuotient_mem_cyclotomicTowerClosure γ hc))).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hQ.le (by positivity)
    have hdR : ‖d - R d‖ ≤ C2 * ε := by
      have e : d - R d = (d - z) - R (d - z) := by rw [map_sub, hRid z hzl]; ring
      rw [e]
      refine (padicComplex_norm_sub_le_max₂ _ _).trans (max_le ?_ ?_)
      · exact hdz.trans (le_mul_of_one_le_left hε.le hC21)
      · exact (hRb _ (sub_mem_cyclotomicTowerClosure hd (hKl z hzl))).trans
          (mul_le_mul_of_nonneg_left hdz (by positivity))
    have e : d = R d + (d - R d) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hRd.trans (mul_le_mul_of_nonneg_right hC2p hε.le)
    · exact hdR.trans (mul_le_mul_of_nonneg_right hC2p hε.le)
  by_contra hne
  have hpos : 0 < ‖d‖ := norm_pos_iff.2 hne
  have := hbound (‖d‖ / (2 * p)) (by positivity)
  rw [show (p : ℝ) * (‖d‖ / (2 * p)) = ‖d‖ / 2 by field_simp] at this
  linarith

end

end AbsoluteGrothendieck.SenDataFromTilt.D0
