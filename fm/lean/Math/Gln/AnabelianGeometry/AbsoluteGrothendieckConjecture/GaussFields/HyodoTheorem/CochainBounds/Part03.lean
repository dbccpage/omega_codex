import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Part01

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem H6m_at [IsUltrametricDist CC] [CharZero CC] (S : gaussFieldSetting p CC) (m0 : ℕ)
    (hR : hasComponentMapAtLevel S m0)
    (hAU : ∀ ε r κ, isKummerData S ε r κ → axLemmaTowerLimit S r κ ∧ hasAlmostSurjectiveTrace S κ)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (hK : isKummerData S ε r κ) (k : ℕ) (γ : Fin S.g → Fin S.g → CC) (z : isometricAutFixing S.FF → CC)
    (hγ : ∀ j l, γ j l ∈ S.FF ∧ ‖γ j l‖ ≤ 1) (hFz : factorsModPower S.FF p k z)
    (hdz : ∀ σ τ : isometricAutFixing S.FF,
      ‖σ.1 (z τ) - z (σ * τ) + z σ -
        ∑ j, ∑ l, γ j l * S.zp (κ j σ) * S.zp (κ l τ)‖ ≤ (p : ℝ) ^ (-(k : ℝ)))
    (j l : Fin S.g) :
    ‖S.de * (p : CC) ^ (3 + 2 * m0) * (γ j l - γ l j)‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := by
  classical
  obtain ⟨s, R, hs, -, hRadd, hRs, hRF, hRde⟩ := hR ε r κ hK
  obtain ⟨hAx, hUse⟩ := hAU ε r κ hK
  obtain ⟨T, hT, hTz⟩ := hFz
  obtain ⟨H, Sg, b, -, -, hHT, hSg, hrep, hHb, hb1, hc0⟩ := hUse T hT
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = (p : ℝ) ^ (-(k : ℝ)) := ⟨_, rfl⟩
  rw [← he_def] at hdz hTz ⊢
  have he : 0 ≤ e := he_def ▸ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hee : e ≤ (p : ℝ) ^ 2 * e := le_mul_of_one_le_left he (one_le_pow₀ hp1)
  have he2 : 0 ≤ (p : ℝ) ^ 2 * e := mul_nonneg (pow_nonneg hp0.le _) he
  have hnp : ‖(p : CC)‖ = (p : ℝ)⁻¹ := S.norm_p
  have hnp1 : ‖(p : CC)‖ ≤ 1 := by rw [hnp]; exact inv_le_one_of_one_le₀ hp1
  have hsum0 : ∀ σ τ : isometricAutFixing S.FF, (τ ∈ kummerKernel S κ ∨ σ ∈ kummerKernel S κ) →
      ∑ j, ∑ l, γ j l * S.zp (κ j σ) * S.zp (κ l τ) = 0 := by
    rintro σ τ (hτ | hσ)
    · simp [mem_Goo.1 hτ]
    · simp [mem_Goo.1 hσ]
  have hcoc : ∀ σ τ : isometricAutFixing S.FF, (τ ∈ kummerKernel S κ ∨ σ ∈ kummerKernel S κ) →
      ‖σ.1 (z τ) - z (σ * τ) + z σ‖ ≤ e := by
    intro σ τ h
    have := hdz σ τ
    rwa [hsum0 σ τ h, sub_zero] at this
  have hbij : ∀ σ ∈ kummerKernel S κ, ∃ f : isometricAutFixing S.FF → isometricAutFixing S.FF,
      (∀ τ ∈ Sg, f τ ∈ Sg ∧ (f τ)⁻¹ * (σ * τ) ∈ H) ∧
      ∀ g : isometricAutFixing S.FF → CC, ∑ τ ∈ Sg, g (f τ) = ∑ τ ∈ Sg, g τ := by
    intro σ hσ
    have hex : ∀ τ, ∃ τ', τ ∈ Sg → τ' ∈ Sg ∧ τ'⁻¹ * (σ * τ) ∈ H := by
      intro τ
      by_cases hτ : τ ∈ Sg
      · obtain ⟨τ', ⟨h1, h2⟩, -⟩ := hrep (σ * τ) (kummerKernel_mul hK hσ (hSg τ hτ))
        exact ⟨τ', fun _ => ⟨h1, h2⟩⟩
      · exact ⟨τ, fun h => absurd h hτ⟩
    choose f hf using hex
    refine ⟨f, fun τ hτ => hf τ hτ, fun g => ?_⟩
    apply Finset.sum_nbij f
    · intro τ hτ; exact (hf τ hτ).1
    · intro τ1 h1 τ2 h2 heq
      have ha1 := (hf τ1 h1).2
      have ha2 := (hf τ2 h2).2
      rw [heq] at ha1
      have h12 : τ1⁻¹ * τ2 ∈ H := by
        have := H.mul_mem (H.inv_mem ha1) ha2
        have eq : ((f τ2)⁻¹ * (σ * τ1))⁻¹ * ((f τ2)⁻¹ * (σ * τ2)) = τ1⁻¹ * τ2 := by group
        rwa [eq] at this
      exact (hrep τ2 (hSg τ2 h2)).unique ⟨h1, h12⟩ ⟨h2, by simp [H.one_mem]⟩
    · intro τ' h'
      have hg : σ⁻¹ * τ' ∈ kummerKernel S κ := kummerKernel_mul hK (kummerKernel_inv hK hσ) (hSg τ' h')
      obtain ⟨τ, ⟨hτ, hτH⟩, -⟩ := hrep _ hg
      refine ⟨τ, hτ, ?_⟩
      have hστ : σ * τ ∈ kummerKernel S κ := kummerKernel_mul hK hσ (hSg τ hτ)
      have h2 : τ'⁻¹ * (σ * τ) ∈ H := by
        have := H.inv_mem hτH
        have eq : (τ⁻¹ * (σ⁻¹ * τ'))⁻¹ = τ'⁻¹ * (σ * τ) := by group
        rwa [eq] at this
      exact (hrep _ hστ).unique (hf τ hτ) ⟨h', h2⟩
    · intro τ _; rfl
  have hstb : ∀ σ : isometricAutFixing S.FF, ∀ f : isometricAutFixing S.FF → isometricAutFixing S.FF,
      (∀ τ ∈ Sg, f τ ∈ Sg ∧ (f τ)⁻¹ * (σ * τ) ∈ H) → ∀ τ ∈ Sg, (σ * τ).1 b = (f τ).1 b := by
    intro σ f hf τ hτ
    have h := hHb _ (hf τ hτ).2
    have eq : σ * τ = f τ * ((f τ)⁻¹ * (σ * τ)) := by group
    rw [eq, isometricAutFixing_mul_apply, h]
  obtain ⟨c0, hc0_def⟩ : ∃ c0 : CC, c0 = ∑ τ ∈ Sg, τ.1 b := ⟨_, rfl⟩
  rw [← hc0_def] at hc0
  have hyp375 : c0 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc0
    exact absurd hc0 (not_le.2 (inv_pos.2 hp0))
  have hc0fix : ∀ σ ∈ kummerKernel S κ, σ.1 c0 = c0 := by
    intro σ hσ
    obtain ⟨f, hf, hsum⟩ := hbij σ hσ
    rw [hc0_def, map_sum]
    calc ∑ τ ∈ Sg, σ.1 (τ.1 b) = ∑ τ ∈ Sg, (f τ).1 b :=
          Finset.sum_congr rfl (fun τ hτ => hstb σ f hf τ hτ)
      _ = ∑ τ ∈ Sg, τ.1 b := hsum (fun τ => τ.1 b)
  obtain ⟨x, hx_def⟩ : ∃ x : CC, x = ∑ τ ∈ Sg, τ.1 b * z τ := ⟨_, rfl⟩
  have hx : ∀ σ ∈ kummerKernel S κ, ‖σ.1 x - x + c0 * z σ‖ ≤ e := by
    intro σ hσ
    obtain ⟨f, hf, hsum⟩ := hbij σ hσ
    have e1 : σ.1 x = ∑ τ ∈ Sg, (f τ).1 b * σ.1 (z τ) := by
      rw [hx_def, map_sum]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [map_mul, ← hstb σ f hf τ hτ]
      rfl
    have e2 : x = ∑ τ ∈ Sg, (f τ).1 b * z (f τ) := by
      rw [hx_def]; exact (hsum (fun τ => τ.1 b * z τ)).symm
    have e3 : c0 * z σ = ∑ τ ∈ Sg, (f τ).1 b * z σ := by
      rw [hc0_def, Finset.sum_mul]; exact (hsum (fun τ => τ.1 b * z σ)).symm
    have e4 : σ.1 x - x + c0 * z σ = ∑ τ ∈ Sg, ((f τ).1 b * (σ.1 (z τ) - z (σ * τ) + z σ) +
        (f τ).1 b * (z (σ * τ) - z (f τ))) := by
      rw [e3, e1, e2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [e4]
    refine ultrametric_norm_sum_le_of_le _ _ he fun τ hτ => ultrametric_norm_add_le_of_le₆ ?_ ?_
    · exact norm_mul_le_of_norm_le_one_left (by rw [isometricAutFixing_norm]; exact hb1) (hcoc σ τ (Or.inr hσ)) he
    · refine norm_mul_le_of_norm_le_one_left (by rw [isometricAutFixing_norm]; exact hb1) ?_ he
      apply hTz
      intro t ht
      have eq : σ * τ = f τ * ((f τ)⁻¹ * (σ * τ)) := by group
      rw [eq, isometricAutFixing_mul_apply, hHT _ (hf τ hτ).2 t ht]
  obtain ⟨y, hy_def⟩ : ∃ y : CC, y = (p : CC) * c0⁻¹ * x := ⟨_, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ z1 : isometricAutFixing S.FF → CC, ∀ σ, z1 σ = (p : CC) * z σ + (σ.1 y - y) :=
    ⟨_, fun _ => rfl⟩
  have hpc : ‖(p : CC) * c0⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, hnp, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hc0 (norm_nonneg _)
  have hz1normLe : ∀ τ ∈ kummerKernel S κ, ‖z1 τ‖ ≤ e := by
    intro τ hτ
    have hty : τ.1 y = (p : CC) * c0⁻¹ * τ.1 x := by
      rw [hy_def, map_mul, map_mul, map_inv₀, hc0fix τ hτ, map_natCast]
    have hinv : c0⁻¹ * c0 = 1 := inv_mul_cancel₀ hyp375
    have : z1 τ = (p : CC) * c0⁻¹ * (τ.1 x - x + c0 * z τ) := by
      rw [hz1, hty, hy_def]
      linear_combination (-(p : CC) * z τ) * hinv
    rw [this]
    exact norm_mul_le_of_norm_le_one_left hpc (hx τ hτ) he
  have hdz1 : ∀ σ τ : isometricAutFixing S.FF,
      ‖σ.1 (z1 τ) - z1 (σ * τ) + z1 σ -
        (p : CC) * ∑ j, ∑ l, γ j l * S.zp (κ j σ) * S.zp (κ l τ)‖ ≤ e := by
    intro σ τ
    have : σ.1 (z1 τ) - z1 (σ * τ) + z1 σ -
        (p : CC) * ∑ j, ∑ l, γ j l * S.zp (κ j σ) * S.zp (κ l τ) =
        (p : CC) * (σ.1 (z τ) - z (σ * τ) + z σ -
          ∑ j, ∑ l, γ j l * S.zp (κ j σ) * S.zp (κ l τ)) := by
      rw [hz1, hz1, hz1, map_add, map_mul, map_sub, map_natCast, isometricAutFixing_mul_apply]
      ring
    rw [this]
    exact norm_mul_le_of_norm_le_one_left hnp1 (hdz σ τ) he
  have hz1G1 : ∀ σ : isometricAutFixing S.FF, ∀ τ ∈ kummerKernel S κ, ‖z1 (σ * τ) - z1 σ‖ ≤ e := by
    intro σ τ hτ
    have h := hdz1 σ τ
    rw [hsum0 σ τ (Or.inl hτ), mul_zero, sub_zero] at h
    have : z1 (σ * τ) - z1 σ = σ.1 (z1 τ) - (σ.1 (z1 τ) - z1 (σ * τ) + z1 σ) := by ring
    rw [this]
    exact ultrametric_norm_sub_le_of_le₅ (by rw [isometricAutFixing_norm]; exact hz1normLe τ hτ) h
  have hz1G2 : ∀ σ : isometricAutFixing S.FF, ∀ τ ∈ kummerKernel S κ, ‖τ.1 (z1 σ) - z1 σ‖ ≤ e := by
    intro σ τ hτ
    have h := hdz1 τ σ
    rw [hsum0 τ σ (Or.inr hτ), mul_zero, sub_zero] at h
    have h2 : ‖z1 (τ * σ) - z1 σ‖ ≤ e := by
      have eq : τ * σ = σ * (σ⁻¹ * τ * σ) := by group
      rw [eq]
      exact hz1G1 σ _ (kummerKernel_conj hK σ hτ)
    have : τ.1 (z1 σ) - z1 σ = (τ.1 (z1 σ) - z1 (τ * σ) + z1 τ) + (z1 (τ * σ) - z1 σ) - z1 τ := by
      ring
    rw [this]
    exact ultrametric_norm_sub_le_of_le₅ (ultrametric_norm_add_le_of_le₆ h h2) (hz1normLe τ hτ)
  have hs' : ∀ i j', S.zp (κ i (s j')) = if i = j' then (p : CC) ^ m0 else 0 := by
    intro i j'
    rw [hs]
    split_ifs
    · rw [map_pow, map_natCast]
    · rw [map_zero]
  have hQ : ∀ j l, ∑ a, ∑ c, γ a c * S.zp (κ a (s j)) * S.zp (κ c (s l)) =
      γ j l * (p : CC) ^ m0 * (p : CC) ^ m0 := by
    intro j l
    simp only [hs', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ite_mul, zero_mul]
  have h4 : ‖((s j).1 (z1 (s l)) - z1 (s l)) - ((s l).1 (z1 (s j)) - z1 (s j)) -
      (p : CC) ^ (1 + 2 * m0) * (γ j l - γ l j)‖ ≤ e := by
    have hA := hdz1 (s j) (s l)
    have hB := hdz1 (s l) (s j)
    rw [hQ] at hA hB
    have hC : ‖z1 (s j * s l) - z1 (s l * s j)‖ ≤ e := by
      have eq : s j * s l = (s l * s j) * ((s l * s j)⁻¹ * (s j * s l)) := by group
      rw [eq]
      exact hz1G1 _ _ (kummerKernel_comm hK (s j) (s l))
    have : ((s j).1 (z1 (s l)) - z1 (s l)) - ((s l).1 (z1 (s j)) - z1 (s j)) -
        (p : CC) ^ (1 + 2 * m0) * (γ j l - γ l j) =
        ((s j).1 (z1 (s l)) - z1 (s j * s l) + z1 (s j) -
          (p : CC) * (γ j l * (p : CC) ^ m0 * (p : CC) ^ m0)) -
        ((s l).1 (z1 (s j)) - z1 (s l * s j) + z1 (s l) -
          (p : CC) * (γ l j * (p : CC) ^ m0 * (p : CC) ^ m0)) +
        (z1 (s j * s l) - z1 (s l * s j)) := by ring
    rw [this]
    exact ultrametric_norm_add_le_of_le₆ (ultrametric_norm_sub_le_of_le₅ hA hB) hC
  obtain ⟨wj, hwjm, hwj⟩ := hAx (z1 (s j)) e (fun τ hτ => hz1G2 (s j) τ hτ)
  obtain ⟨wl, hwlm, hwl⟩ := hAx (z1 (s l)) e (fun τ hτ => hz1G2 (s l) τ hτ)
  have hE : (p : CC) ^ (1 + 2 * m0) * (γ j l - γ l j) ∈ S.FF :=
    S.FF.mul_mem (S.FF.pow_mem (natCast_mem S.FF p) _) (S.FF.sub_mem (hγ j l).1 (hγ l j).1)
  have hD : ‖((s j).1 wl - wl) - ((s l).1 wj - wj) -
      (p : CC) ^ (1 + 2 * m0) * (γ j l - γ l j)‖ ≤ (p : ℝ) ^ 2 * e := by
    have : ((s j).1 wl - wl) - ((s l).1 wj - wj) - (p : CC) ^ (1 + 2 * m0) * (γ j l - γ l j) =
        (((s j).1 (z1 (s l)) - z1 (s l)) - ((s l).1 (z1 (s j)) - z1 (s j)) -
          (p : CC) ^ (1 + 2 * m0) * (γ j l - γ l j)) -
        (((s j).1 (z1 (s l) - wl) - (z1 (s l) - wl)) -
          ((s l).1 (z1 (s j) - wj) - (z1 (s j) - wj))) := by
      simp only [map_sub]; ring
    rw [this]
    refine ultrametric_norm_sub_le_of_le₅ (h4.trans hee) (ultrametric_norm_sub_le_of_le₅ (ultrametric_norm_sub_le_of_le₅ ?_ hwl) (ultrametric_norm_sub_le_of_le₅ ?_ hwj))
    · rw [isometricAutFixing_norm]; exact hwl
    · rw [isometricAutFixing_norm]; exact hwj
  have hsubK : ∀ a ∈ rootsAdjoinClosure S r, ∀ b ∈ rootsAdjoinClosure S r, a - b ∈ rootsAdjoinClosure S r :=
    fun a ha b hb => rootsAdjoinClosure_sub ha hb
  have hm1 : (s j).1 wl ∈ rootsAdjoinClosure S r := galois_apply_mem_towerLimit S hK (s j) hwlm
  have hm2 : (s l).1 wj ∈ rootsAdjoinClosure S r := galois_apply_mem_towerLimit S hK (s l) hwjm
  have hm3 : (s j).1 wl - wl ∈ rootsAdjoinClosure S r := rootsAdjoinClosure_sub hm1 hwlm
  have hm4 : (s l).1 wj - wj ∈ rootsAdjoinClosure S r := rootsAdjoinClosure_sub hm2 hwjm
  have hm5 : ((s j).1 wl - wl) - ((s l).1 wj - wj) ∈ rootsAdjoinClosure S r := rootsAdjoinClosure_sub hm3 hm4
  have hDm : ((s j).1 wl - wl) - ((s l).1 wj - wj) -
      (p : CC) ^ (1 + 2 * m0) * (γ j l - γ l j) ∈ rootsAdjoinClosure S r :=
    rootsAdjoinClosure_sub hm5 (mem_rootsAdjoinClosure_of_mem_FF hE)
  have hRD : R (((s j).1 wl - wl) - ((s l).1 wj - wj) -
      (p : CC) ^ (1 + 2 * m0) * (γ j l - γ l j)) =
      -((p : CC) ^ (1 + 2 * m0) * (γ j l - γ l j)) := by
    rw [hasComponentMap_sub hsubK hRadd hm5 (mem_rootsAdjoinClosure_of_mem_FF hE), hasComponentMap_sub hsubK hRadd hm3 hm4,
      hasComponentMap_sub hsubK hRadd hm1 hwlm, hasComponentMap_sub hsubK hRadd hm2 hwjm,
      hRs j wl hwlm, hRs l wj hwjm, hRF _ hE]
    ring
  have key := (hRde _ hDm).trans hD
  rw [hRD, mul_neg, norm_neg] at key
  have : S.de * (p : CC) ^ (3 + 2 * m0) * (γ j l - γ l j) =
      (p : CC) ^ 2 * (S.de * ((p : CC) ^ (1 + 2 * m0) * (γ j l - γ l j))) := by ring
  rw [this, norm_mul, norm_pow, hnp]
  calc ((p : ℝ)⁻¹) ^ 2 * ‖S.de * ((p : CC) ^ (1 + 2 * m0) * (γ j l - γ l j))‖
      ≤ ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ) ^ 2 * e) :=
        mul_le_mul_of_nonneg_left key (pow_nonneg (inv_nonneg.2 hp0.le) _)
    _ = e := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hp0.ne', one_pow, one_mul]

theorem cupSymmetryBoundAtLevelOfInputs_thm : cupSymmetryBoundAtLevelOfInputs.{u} := by
  intro p _ CC _ _ _ _ _ S m0 hR hAU ε r κ hK k γ z hγ _ hFz hdz j l
  exact H6m_at S m0 hR hAU ε r κ hK k γ z hγ hFz hdz j l

theorem cupSymmetryBoundOfInputs_thm : cupSymmetryBoundOfInputs.{u} := by
  intro p _ CC _ _ _ _ _ S hR hAU
  obtain ⟨m0, hm0, hRm⟩ := hR
  exact ⟨m0, hm0, fun ε r κ hK k γ z hγ _ hFz hdz j l =>
    H6m_at S m0 hRm hAU ε r κ hK k γ z hγ hFz hdz j l⟩

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
