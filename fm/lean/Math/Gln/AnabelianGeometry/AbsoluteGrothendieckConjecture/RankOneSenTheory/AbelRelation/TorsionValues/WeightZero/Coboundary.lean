import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Cocycles

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem smul_mem_cyclotomicTowerClosure₂ (σ : padicInertiaSubgroup p) {x : ℂ_[p]} (hx : x ∈ cyclotomicTowerClosure p) : σ • x ∈ cyclotomicTowerClosure p := by
  intro h hh
  have e : (h : padicInertiaSubgroup p) * σ = σ * (σ⁻¹ * h * σ) := by group
  have hx' : (σ⁻¹ * h * σ : padicInertiaSubgroup p) • x = x := hx _ (AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.b_HH0_conj σ h hh)
  show (h : padicInertiaSubgroup p) • σ • x = σ • x
  rw [← inertia_mul_smul_padicComplex, e, inertia_mul_smul_padicComplex, hx']

theorem padicComplex_norm_natCast_eq_padicInt (N : ℕ) : ‖(N : ℂ_[p])‖ = ‖(N : ℤ_[p])‖ := by
  rw [← AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, map_natCast]

theorem coboundary_of_weight_zero_of_ker_fixed : kerFixedWeightZeroCoboundary p := by
  intro hp2 H ψ hHo hψc hψ h0 hfix hlim
  classical
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨γ, l, hγH, hl, hγ⟩ := exists_mem_norm_cyclotomicChar_sub_one_eq H hHo
  obtain ⟨R, hRK, -, hRγ, hRb, hRV⟩ := AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3 l γ hl hγ
  obtain ⟨hnat, hsadd, hsnorm, lg, -, hlg, -⟩ :=
    AbsoluteGrothendieck.SenDataFromTilt.Claim.padicIntPowLogProps_holds (p := p) hp3 (inertiaCyclotomicCharVal p γ) l hl hγ
  set C : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) with hC
  have hC0 : 0 ≤ C := by positivity
  have hψ1 : ψ 1 = 0 := h0 1 H.one_mem cyclotomicChar_map_one
  have hpowH : ∀ N : ℕ, γ ^ N ∈ H := fun N => H.pow_mem hγH N
  have hψpow : ∀ N : ℕ, ψ (γ ^ N) = ∑ j ∈ Finset.range N, γ ^ j • ψ γ := by
    intro N
    induction N with
    | zero => simpa using hψ1
    | succ N ih => rw [pow_succ, hψ _ (hpowH N) _ hγH, ih, Finset.sum_range_succ]
  have hRpow : ∀ j : ℕ, ∀ x ∈ cyclotomicTowerClosure p, R (γ ^ j • x) = γ ^ j • R x := by
    intro j
    induction j with
    | zero => intro x _; rw [pow_zero, inertia_one_smul_padicComplex, inertia_one_smul_padicComplex]
    | succ j ih =>
      intro x hx
      rw [pow_succ', inertia_mul_smul_padicComplex, inertia_mul_smul_padicComplex, hRγ _ (smul_mem_cyclotomicTowerClosure₂ _ hx), ih x hx]
  have hψK : ψ γ ∈ cyclotomicTowerClosure p := hfix γ hγH
  set u := R (ψ γ) with hu
  have huK : u ∈ cyclotomicLevelClosure p l := hRK _ hψK
  have hγj : ∀ j : ℕ, γ ^ j • u = u := fun j => huK _ (by
    show ‖inertiaCyclotomicCharVal p (γ ^ j) - 1‖ ≤ _
    rw [cyclotomicChar_map_pow₂]
    exact (norm_pow_sub_one_le_norm_sub_one_padicInt _ j).trans hγ.le)
  have hRN : ∀ N : ℕ, R (ψ (γ ^ N)) = (N : ℂ_[p]) * u := by
    intro N
    rw [hψpow, map_sum, Finset.sum_congr rfl fun j _ => by rw [hRpow j _ hψK, hγj j],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hchiN : ∀ N : ℕ, ‖inertiaCyclotomicCharVal p (γ ^ N) - 1‖ = ‖(N : ℤ_[p])‖ * (p : ℝ) ^ (-(l : ℤ)) := by
    intro N
    rw [cyclotomicChar_map_pow₂, ← hnat N, hsnorm, hγ]
  have hbound : ∀ k : ℕ, ‖u‖ ≤ C * (p : ℝ) ^ (-(l : ℤ)) *
      ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (γ ^ (Nat.factorial k)) - 1))⁻¹ * ψ (γ ^ (Nat.factorial k))‖ := by
    intro k
    set N := Nat.factorial k
    have hN0 : (N : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hNn : 0 < ‖(N : ℤ_[p])‖ := norm_pos_iff.2 hN0
    have h1 := hRb _ (hfix _ (hpowH N))
    rw [hRN, norm_mul, padicComplex_norm_natCast_eq_padicInt] at h1
    rw [norm_mul, norm_inv, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, hchiN]
    have hpl := prime_real_zpow_pos (p := p) (-(l : ℤ))
    calc ‖u‖ = ‖(N : ℤ_[p])‖⁻¹ * (‖(N : ℤ_[p])‖ * ‖u‖) := by field_simp
      _ ≤ ‖(N : ℤ_[p])‖⁻¹ * (C * ‖ψ (γ ^ N)‖) := by gcongr
      _ = C * (p : ℝ) ^ (-(l : ℤ)) * ((‖(N : ℤ_[p])‖ * (p : ℝ) ^ (-(l : ℤ)))⁻¹ * ‖ψ (γ ^ N)‖) := by
          field_simp
  have htend : Tendsto (fun k : ℕ => γ ^ (Nat.factorial k)) atTop
      (𝓝[{σ | σ ∈ H ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_factorial_nhds_one γ, Eventually.of_forall fun k => ?_⟩
    refine ⟨hpowH _, fun h1 => ?_⟩
    have := hchiN (Nat.factorial k)
    rw [h1, sub_self, norm_zero] at this
    have hN0 : (Nat.factorial k : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    exact (mul_pos (norm_pos_iff.2 hN0) (prime_real_zpow_pos _)).ne' this.symm
  have hlim' := (hlim.comp htend).const_mul (C * (p : ℝ) ^ (-(l : ℤ)))
  rw [mul_zero] at hlim'
  have hu0 : u = 0 := norm_le_zero_iff.1
    (ge_of_tendsto' hlim' fun k => hbound k)
  obtain ⟨V, hVK, hV, -⟩ := hRV _ hψK
  set y := -V with hy
  have hyK : y ∈ cyclotomicTowerClosure p := fun h hh => by
    have e : (h : padicInertiaSubgroup p) • V = V := hVK h hh
    show (h : padicInertiaSubgroup p) • -V = -V
    rw [inertia_smul_neg_padicComplex, e]
  have hψγ : ψ γ = γ • y - y := by
    rw [← hu, hu0, sub_zero] at hV
    rw [hV, hy, inertia_smul_neg_padicComplex]
    ring
  set D : padicInertiaSubgroup p → ℂ_[p] := fun σ => ψ σ - (σ • y - y) with hD
  have hDmul : ∀ σ ∈ H, ∀ τ ∈ H, D (σ * τ) = D σ + σ • D τ := by
    intro σ hσ τ hτ
    simp only [hD]
    rw [hψ σ hσ τ hτ, inertia_mul_smul_padicComplex, inertia_smul_sub_padicComplex, inertia_smul_sub_padicComplex]
    ring
  have hDγ : D γ = 0 := by simp only [hD]; rw [hψγ, sub_self]
  have hDpow : ∀ m : ℕ, D (γ ^ m) = 0 := by
    intro m
    induction m with
    | zero => simp only [hD, pow_zero, inertia_one_smul_padicComplex, sub_self, hψ1]
    | succ m ih => rw [pow_succ, hDmul _ (hpowH m) _ hγH, ih, hDγ, inertia_smul_zero_padicComplex, add_zero]
  have hDker : ∀ h ∈ H, inertiaCyclotomicCharVal p h = 1 → D h = 0 := by
    intro h hh hχ
    simp only [hD]
    have e : h • y = y := hyK h (mem_HH0 hχ)
    rw [h0 h hh hχ, e, sub_self, sub_self]
  set Hl := cyclotomicCharLevelSubgroup H l with hHl
  have hHlH : Hl ≤ H := cyclotomicCharLevelSubgroup_le H l
  have hHlo : IsOpen (Hl : Set (padicInertiaSubgroup p)) := cyclotomicCharLevelSubgroup_open H hHo l
  have hγHl : γ ∈ Hl := ⟨hγH, hγ.le⟩
  have hDc : ContinuousOn D H :=
    hψc.sub (((rankOneBaseCp p).orbit_cont y).sub continuous_const).continuousOn
  have hA : IsClosed ((Hl : Set (padicInertiaSubgroup p)) ∩ D ⁻¹' {0}) :=
    (hDc.mono hHlH).preimage_isClosed_of_isClosed (Subgroup.isClosed_of_isOpen Hl hHlo)
      isClosed_singleton
  have hD0 : ∀ σ ∈ Hl, D σ = 0 := by
    intro σ hσ
    obtain ⟨hσH, hσl⟩ := hσ
    set a := lg (inertiaCyclotomicCharVal p σ) with ha
    have hsa : AbsoluteGrothendieck.SenDataFromTilt.Claim.padicIntBinomialPow p (inertiaCyclotomicCharVal p γ) a = inertiaCyclotomicCharVal p σ := hlg _ hσl
    set n : ℕ → ℕ := fun k => PadicInt.appr a k with hn
    have hχn : Tendsto (fun k => inertiaCyclotomicCharVal p (γ ^ n k)) atTop (𝓝 (inertiaCyclotomicCharVal p σ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have e : ∀ k, ‖inertiaCyclotomicCharVal p (γ ^ n k) - inertiaCyclotomicCharVal p σ‖ = ‖(n k : ℤ_[p]) - a‖ * (p : ℝ) ^ (-(l : ℤ)) := by
        intro k
        have e1 : inertiaCyclotomicCharVal p (γ ^ n k) = AbsoluteGrothendieck.SenDataFromTilt.Claim.padicIntBinomialPow p (inertiaCyclotomicCharVal p γ) a *
            AbsoluteGrothendieck.SenDataFromTilt.Claim.padicIntBinomialPow p (inertiaCyclotomicCharVal p γ) ((n k : ℤ_[p]) - a) := by
          rw [← hsadd, add_sub_cancel, hnat, cyclotomicChar_map_pow₂]
        rw [e1, hsa, ← mul_sub_one, norm_mul, norm_cyclotomicChar_eq_one, one_mul, hsnorm, hγ]
      simp_rw [e]
      rw [← zero_mul ((p : ℝ) ^ (-(l : ℤ)))]
      refine Tendsto.mul_const _ ?_
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) : (p : ℝ)⁻¹ < 1))
      have hs := PadicInt.appr_spec k a
      rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hs
      rw [norm_sub_rev, zpow_neg, zpow_natCast, ← inv_pow] at hs
      exact hs
    obtain ⟨g, -, hg⟩ := (isCompact_univ : IsCompact (Set.univ : Set (padicInertiaSubgroup p))).exists_clusterPt
      (f := map (fun k => γ ^ n k) atTop) (le_principal_iff.2 univ_mem)
    have hχg : inertiaCyclotomicCharVal p g = inertiaCyclotomicCharVal p σ := by
      have hc := hg.map (f := fun τ : padicInertiaSubgroup p => inertiaCyclotomicCharVal p τ) inertiaCyclotomicChar_cont.continuousAt
        (tendsto_map'_iff.2 hχn)
      by_contra hne
      exact hc.ne (disjoint_iff.1 (disjoint_nhds_nhds.2 hne))
    have hgA : g ∈ (Hl : Set (padicInertiaSubgroup p)) ∩ D ⁻¹' {0} := by
      have hsub : ∀ k, γ ^ n k ∈ (Hl : Set (padicInertiaSubgroup p)) ∩ D ⁻¹' {0} :=
        fun k => ⟨Hl.pow_mem hγHl _, hDpow _⟩
      have hcl : g ∈ closure ((Hl : Set (padicInertiaSubgroup p)) ∩ D ⁻¹' {0}) :=
        mem_closure_iff_clusterPt.2 (hg.mono (le_principal_iff.2 (mem_map.2 (univ_mem' hsub))))
      rwa [hA.closure_eq] at hcl
    obtain ⟨hgHl, hgD⟩ := hgA
    have hgH : g ∈ H := hHlH hgHl
    have hχh : inertiaCyclotomicCharVal p (g⁻¹ * σ) = 1 := by
      have e := cyclotomicChar_map_mul g (g⁻¹ * σ)
      rw [mul_inv_cancel_left, ← hχg] at e
      have hgu : IsUnit (inertiaCyclotomicCharVal p g) := (inertiaCyclotomicChar p g).isUnit
      exact (mul_eq_left₀ hgu.ne_zero).1 e.symm
    have e : σ = g * (g⁻¹ * σ) := by group
    rw [e, hDmul g hgH _ (H.mul_mem (H.inv_mem hgH) hσH), hgD,
      hDker _ (H.mul_mem (H.inv_mem hgH) hσH) hχh, inertia_smul_zero_padicComplex, add_zero]
  exact ⟨y, Hl, hHlo, hHlH, fun σ hσ => by
    have := hD0 σ hσ
    simp only [hD] at this
    exact sub_eq_zero.1 this⟩

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
