import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Eigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.FaithfulnessFromChain

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section

attribute [-instance] UniformSpace.Completion.instSMul

variable {p : ℕ} [hp : Fact p.Prime]

section Gen

variable {X : Type} [Field X] [MulSemiringAction (baseGaloisGroup p) X]

theorem pow_smul_fix {σ : baseGaloisGroup p} {z : X} (h : σ • z = z) (j : ℕ) : (σ ^ j) • z = z := by
  induction j with
  | zero => rw [pow_zero, one_smul]
  | succ j ih => rw [pow_succ', mul_smul, ih, h]

theorem fixH_of {H H' : Subgroup (baseGaloisGroup p)} {σ : baseGaloisGroup p} {m : ℕ}
    (hc : isCyclicQuotientBy p H H' σ m) {z : X} (hz : isFixedBySubgroup p H' z) (hσz : σ • z = z) :
    isFixedBySubgroup p H z := by
  intro τ hτ
  obtain ⟨j, -, hj⟩ := hc.2.2.2.2 τ hτ
  have e : τ = σ ^ j * ((σ ^ j)⁻¹ * τ) := by group
  rw [e, mul_smul, hz _ hj, pow_smul_fix hσz]

theorem pow_smul_eig {σ : baseGaloisGroup p} {ξ α : X} (hξ : σ • ξ = ξ) (hα : σ • α = ξ * α)
    (j : ℕ) : (σ ^ j) • α = ξ ^ j * α := by
  induction j with
  | zero => rw [pow_zero, one_smul, pow_zero, one_mul]
  | succ j ih => rw [pow_succ', mul_smul, ih, smul_mul', smul_pow', hξ, hα]; ring

end Gen

theorem norm_baseGaloisGroup_smul_eq (g : baseGaloisGroup p) (z : ℂ_[p]) : ‖g • z‖ = ‖z‖ :=
  norm_padicAbsGalois_smul (g : padicAbsGaloisGroup p) z

theorem norm_eq_of_norm_sub_le_mul_norm {F : Type} [NormedField F] [IsUltrametricDist F] {δ : ℝ}
    (hδ : δ < 1) {u a : F} (h : ‖u - a‖ ≤ δ * ‖a‖) : ‖u‖ = ‖a‖ := by
  refine le_antisymm (norm_le_of_norm_sub_le_mul_norm hδ.le h) ?_
  by_contra hlt
  push Not at hlt
  have e : a = u + (a - u) := by ring
  have h2 : ‖a‖ ≤ max ‖u‖ ‖a - u‖ := by
    conv_lhs => rw [e]
    exact IsUltrametricDist.norm_add_le_max _ _
  have h3 : ‖a - u‖ < ‖a‖ := by
    rw [norm_sub_rev]
    have : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg _) hlt
    nlinarith
  rcases le_max_iff.1 h2 with h4 | h4 <;> linarith

theorem inv_sqrt_prime_bounds : 0 ≤ (Real.sqrt p)⁻¹ ∧ (Real.sqrt p)⁻¹ < 1 ∧ (p : ℝ)⁻¹ ≤ (Real.sqrt p)⁻¹ ∧
    Real.sqrt p * (p : ℝ)⁻¹ = (Real.sqrt p)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hs1 : 1 < Real.sqrt p := by rw [Real.lt_sqrt zero_le_one]; simpa using hp1
  have hs0 : 0 < Real.sqrt p := by linarith
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  have hpinv : (p : ℝ)⁻¹ = (Real.sqrt p)⁻¹ * (Real.sqrt p)⁻¹ := by rw [← mul_inv, hsq]
  refine ⟨by positivity, inv_lt_one_of_one_lt₀ hs1, ?_, ?_⟩
  · rw [hpinv]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hs1.le)
  · rw [hpinv, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem norm_sub_one_le_max_of_norm_sharp_sub_one_le (TP : PreTiltData p Cb) {u : Cb} {δ : ℝ} (hδ : δ ≤ 1)
    (h : ‖TP.sharp u - 1‖ ≤ δ) : ‖u - 1‖ ≤ max δ (p : ℝ)⁻¹ := by
  have hu : ‖u‖ ≤ 1 := by
    rw [← TP.sharp_norm]
    exact norm_le_of_norm_sub_le_mul_norm hδ (by rw [norm_one, mul_one]; exact h) |>.trans (by rw [norm_one])
  have hu1 : ‖u - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu (by rw [norm_neg, norm_one]))
  have ha := TP.sharp_add (u - 1) 1 hu1 (by rw [norm_one])
  rw [sub_add_cancel, map_one] at ha
  rw [← TP.sharp_norm]
  have e : TP.sharp (u - 1) = (TP.sharp u - 1) + -(TP.sharp u - TP.sharp (u - 1) - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h ?_)
  rw [norm_neg]; exact ha

theorem sharp_near_one (TP : PreTiltData p Cb) {v : Cb} {r : ℝ} (hr : r ≤ 1)
    (h : ‖v - 1‖ ≤ r) : ‖TP.sharp v - 1‖ ≤ max r (p : ℝ)⁻¹ := by
  have ha := TP.sharp_add (v - 1) 1 (h.trans hr) (by rw [norm_one])
  rw [sub_add_cancel, map_one] at ha
  have e : TP.sharp v - 1 = TP.sharp (v - 1) + (TP.sharp v - TP.sharp (v - 1) - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ha)
  rw [TP.sharp_norm]; exact h

theorem kummerIndexApprox_holds (TP : PreTiltData p Cb) : kummerIndexApprox TP := by
  intro H H' σ m hm hmp hH hc hy0 hP
  obtain ⟨y0, hy0f, hmv⟩ := hy0
  obtain ⟨hH'H, hσH, hσm, hn, hrep⟩ := hc
  obtain ⟨hδ0, hδ1, hδp, hδs⟩ := inv_sqrt_prime_bounds (p := p)
  have hse : ∀ (g : baseGaloisGroup p) (z : Cb), TP.sharp (g • z) = g • TP.sharp z :=
    fun g z => TP.sharp_equiv g z
  set δ := (Real.sqrt p)⁻¹ with hδdef
  have hmaxδ : max δ (p : ℝ)⁻¹ = δ := max_eq_left hδp
  have hpm : ¬ p ∣ m := fun h => hmp ((Nat.prime_dvd_prime_iff_eq hp.out hm).1 h).symm
  have hm0 : 0 < m := hm.pos
  have hmC : ‖(m : ℂ_[p])‖ = 1 := padicComplex_norm_natCast_of_not_dvd hpm
  have hmCb : ‖(m : Cb)‖ = 1 := charP_norm_natCast_of_not_dvd hpm
  have hmC0 : (m : ℂ_[p]) ≠ 0 := by intro h; rw [h, norm_zero] at hmC; exact zero_ne_one hmC
  have hmCinv : ‖(m : ℂ_[p])⁻¹‖ = 1 := by rw [norm_inv, hmC, inv_one]
  have hRH : hasRelSharpApprox TP H := rel_of_P TP hH hP
  have hRB : hasRelSharpApprox TP ⊥ := rel_of_P TP bot_le (hasSharpApproxModP_bot TP)
  obtain ⟨ζ0, hζ0⟩ := padicComplex_exists_isPrimitiveRoot (p := p) hm0
  have hζ0fix : ∀ g : baseGaloisGroup p, g • ζ0 = ζ0 := fun g => smul_eq_of_pow_eq_one_of_not_dvd hm0 hpm hζ0.pow_eq_one g
  have hy0m : (σ ^ m) • y0 = y0 := hy0f _ hσm
  obtain ⟨i, hi0, him, hci⟩ : ∃ i, 0 < i ∧ i < m ∧ eigenComponent σ ζ0 m i y0 ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hmv
    have hs := eigenComponent_sum (σ := σ) hm0 hmC0 hζ0 y0
    rw [Finset.sum_eq_single 0 (fun j hj hj0 => hno j (Nat.pos_of_ne_zero hj0)
      (Finset.mem_range.1 hj)) (fun h => absurd (Finset.mem_range.2 hm0) h)] at hs
    have he := eigenComponent_eigen (σ := σ) (m := m) hζ0.pow_eq_one (hζ0fix σ) hy0m 0
    rw [pow_zero, one_mul, hs] at he
    exact he
  set α := eigenComponent σ ζ0 m i y0 with hαdef
  set ξ := ζ0 ^ i with hξdef
  have hξ : IsPrimitiveRoot ξ m := hζ0.pow_of_coprime i
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hm).2 (Nat.not_dvd_of_pos_of_lt hi0 him)))
  have hξfix : ∀ g : baseGaloisGroup p, g • ξ = ξ := fun g => smul_eq_of_pow_eq_one_of_not_dvd hm0 hpm hξ.pow_eq_one g
  have hσα : σ • α = ξ * α := eigenComponent_eigen hζ0.pow_eq_one (hζ0fix σ) hy0m i
  have hαf : isFixedBySubgroup p H' α :=
    eigenComponent_fix hσH hn (fun h _ => hζ0fix h) hy0f i
  have hα0 : α ≠ 0 := hci
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα0
  set a := α ^ m with hadef
  have haf : isFixedBySubgroup p H a := by
    refine fixH_of (m := m) ⟨hH'H, hσH, hσm, hn, hrep⟩ (fun h hh => ?_) ?_
    · rw [hadef, smul_pow', hαf h hh]
    · rw [hadef, smul_pow', hσα, mul_pow, hξ.pow_eq_one, one_mul]
  have ha0 : a ≠ 0 := pow_ne_zero _ hα0
  obtain ⟨x, hxf, hx⟩ := hRH a haf
  obtain ⟨W0, -, hW0⟩ := hRB α (fun g hg => by rw [Subgroup.mem_bot.1 hg, one_smul])
  have hW0n : ‖TP.sharp W0‖ = ‖α‖ := norm_eq_of_norm_sub_le_mul_norm hδ1 hW0
  have hW00 : W0 ≠ 0 := by
    intro h; rw [h, preTiltData_sharp_zero, norm_zero] at hW0n; linarith
  have hxn : ‖TP.sharp x‖ = ‖a‖ := norm_eq_of_norm_sub_le_mul_norm hδ1 hx
  have hx0 : x ≠ 0 := by
    intro h; rw [h, preTiltData_sharp_zero, norm_zero] at hxn
    exact ha0 (norm_eq_zero.1 hxn.symm)
  have han : 0 < ‖a‖ := norm_pos_iff.2 ha0
  set u := x / W0 ^ m with hudef
  have hWm : ‖TP.sharp W0 ^ m - a‖ ≤ δ * ‖a‖ := norm_pow_sub_pow_le_mul_norm hδ0 hδ1.le hW0 m
  have hsu : ‖TP.sharp u - 1‖ ≤ δ := by
    have hWmn : ‖TP.sharp W0 ^ m‖ = ‖a‖ := norm_eq_of_norm_sub_le_mul_norm hδ1 hWm
    have hW0m0 : TP.sharp W0 ^ m ≠ 0 := by
      intro h; rw [h, norm_zero] at hWmn; linarith
    have e : TP.sharp u - 1 = (TP.sharp x - TP.sharp W0 ^ m) / TP.sharp W0 ^ m := by
      rw [hudef, div_eq_mul_inv, map_mul, sharp_inv, map_pow]
      field_simp
    rw [e, norm_div, hWmn, div_le_iff₀ han]
    have e2 : TP.sharp x - TP.sharp W0 ^ m = (TP.sharp x - a) + -(TP.sharp W0 ^ m - a) := by ring
    rw [e2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ?_)
    rw [norm_neg]; exact hWm
  have hu1 : ‖u - 1‖ ≤ δ := by
    have := norm_sub_one_le_max_of_norm_sharp_sub_one_le TP hδ1.le hsu; rwa [hmaxδ] at this
  obtain ⟨n, hn2⟩ : ∃ n, m = n + 2 := ⟨m - 2, by have := hm.two_le; omega⟩
  obtain ⟨v, hv, hv1⟩ := exists_pow_eq_of_norm_sub_one_lt_one (F := Cb) n (by rw [← hn2]; exact hmCb)
    (lt_of_le_of_lt hu1 hδ1)
  rw [← hn2] at hv
  set W := W0 * v with hWdef
  have hWx : W ^ m = x := by
    rw [hWdef, mul_pow, hv, hudef]; field_simp
  have hW0' : W ≠ 0 := by
    intro h; rw [h, zero_pow hm0.ne'] at hWx; exact hx0 hWx.symm
  have hsv : ‖TP.sharp v - 1‖ ≤ δ := by
    have := sharp_near_one TP hδ1.le (hv1.trans hu1); rwa [hmaxδ] at this
  have hWα : ‖TP.sharp W - α‖ ≤ δ * ‖α‖ := by
    have := norm_mul_sub_mul_le_mul_norm hδ1.le hW0 (by rw [norm_one, mul_one]; exact hsv)
    simp only [mul_one] at this
    rw [← map_mul] at this
    exact this
  have hWn : ‖TP.sharp W‖ = ‖α‖ := norm_eq_of_norm_sub_le_mul_norm hδ1 hWα
  have hWf : isFixedBySubgroup p H' W := by
    intro h hh
    have hxh : h • x = x := hxf h (hH'H hh)
    set q := h • W / W with hq
    have hqm : q ^ m = 1 := by
      rw [hq, div_pow, ← smul_pow', hWx, hxh, div_self hx0]
    have hsq : ‖TP.sharp q - 1‖ ≤ δ := by
      have e : TP.sharp q - 1 = (h • TP.sharp W - TP.sharp W) / TP.sharp W := by
        rw [hq, div_eq_mul_inv, map_mul, sharp_inv, hse]
        have : TP.sharp W ≠ 0 := by intro h0; rw [h0, norm_zero] at hWn; linarith
        field_simp
      rw [e, norm_div, hWn, div_le_iff₀ hαn]
      have e2 : h • TP.sharp W - TP.sharp W = (h • TP.sharp W - h • α) + -(TP.sharp W - α) := by
        rw [hαf h hh]; ring
      rw [e2]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [← smul_sub, norm_baseGaloisGroup_smul_eq]; exact hWα
      · rw [norm_neg]; exact hWα
    have hq1 : ‖q - 1‖ < 1 := by
      have := norm_sub_one_le_max_of_norm_sharp_sub_one_le TP hδ1.le hsq; rw [hmaxδ] at this; linarith
    have ht := unit_root_eq (F := Cb) n (by rw [← hn2]; exact hmCb) hq1
      (by rw [add_sub_cancel, ← hn2]; exact hqm)
    have : q = 1 := sub_eq_zero.1 ht
    rw [hq, div_eq_one_iff_eq hW0'] at this
    exact this
  have hmove : ∀ τ ∈ H, τ ∉ H' → τ • W ≠ W := by
    intro τ hτ hτ' hWτ
    obtain ⟨j, hjm, hj⟩ := hrep τ hτ
    have hj0 : j ≠ 0 := by
      intro h; rw [h, pow_zero, inv_one, one_mul] at hj; exact hτ' hj
    have hτα : τ • α = ξ ^ j * α := by
      have e : τ = σ ^ j * ((σ ^ j)⁻¹ * τ) := by group
      rw [e, mul_smul, hαf _ hj, pow_smul_eig (hξfix σ) hσα]
    have hsW : τ • TP.sharp W = TP.sharp W := by rw [← hse, hWτ]
    have h1 : ‖ξ ^ j - 1‖ ≤ δ := by
      have e : (ξ ^ j - 1) * α = (τ • α - τ • TP.sharp W) + -(α - TP.sharp W) := by
        rw [hτα, hsW]; ring
      have h2 : ‖(ξ ^ j - 1) * α‖ ≤ δ * ‖α‖ := by
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [← smul_sub, norm_baseGaloisGroup_smul_eq, norm_sub_rev]; exact hWα
        · rw [norm_neg, norm_sub_rev]; exact hWα
      rw [norm_mul] at h2
      exact le_of_mul_le_mul_right h2 hαn
    have ht := unit_root_eq (F := ℂ_[p]) n (by rw [← hn2]; exact hmC)
      (t := ξ ^ j - 1) (lt_of_le_of_lt h1 hδ1)
      (by rw [add_sub_cancel, ← pow_mul, mul_comm, pow_mul, ← hn2, hξ.pow_eq_one, one_pow])
    exact hξ.pow_ne_one_of_pos_of_lt hj0 hjm (sub_eq_zero.1 ht)
  have hRH' : hasRelSharpApprox TP H' := by
    intro y hy
    by_cases hy0 : y = 0
    · refine ⟨0, fun g _ => smul_zero g, ?_⟩
      rw [preTiltData_sharp_zero, hy0, sub_zero, norm_zero, mul_zero]
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hym : (σ ^ m) • y = y := hy _ hσm
    set yi : ℕ → ℂ_[p] := fun k => eigenComponent σ ξ m k y with hyi
    have hyis : ∑ k ∈ Finset.range m, yi k = y := eigenComponent_sum hm0 hmC0 hξ y
    have hyin : ∀ k, ‖yi k‖ ≤ ‖y‖ := fun k => by
      have := eigenComponent_norm (X := ℂ_[p]) (σ := σ) norm_baseGaloisGroup_smul_eq hm0 hξ.pow_eq_one y k
      rwa [hmCinv, one_mul] at this
    have hai : ∀ k, isFixedBySubgroup p H (yi k / α ^ k) := by
      intro k
      refine fixH_of (m := m) ⟨hH'H, hσH, hσm, hn, hrep⟩ (fun h hh => ?_) ?_
      · rw [smul_div₀', smul_pow', hαf h hh,
          eigenComponent_fix hσH hn (fun g _ => hξfix g) hy k h hh]
      · rw [smul_div₀', smul_pow', hσα, eigenComponent_eigen hξ.pow_eq_one (hξfix σ) hym k, mul_pow]
        have : ξ ^ k ≠ 0 := pow_ne_zero _ (hξ.ne_zero hm0.ne')
        field_simp
        try rfl
    choose xs hxsf hxs using fun k => hRH _ (hai k)
    set Xs : ℕ → Cb := fun k => xs k * W ^ k with hXs
    have hXsr : ∀ k, ‖TP.sharp (Xs k) - yi k‖ ≤ δ * ‖yi k‖ := by
      intro k
      have h1 := norm_mul_sub_mul_le_mul_norm hδ1.le (hxs k) (norm_pow_sub_pow_le_mul_norm hδ0 hδ1.le hWα k)
      have e : yi k / α ^ k * α ^ k = yi k := by field_simp
      rwa [e, ← map_pow, ← map_mul] at h1
    have hXsn : ∀ k, ‖Xs k‖ ≤ ‖y‖ := fun k => by
      rw [← TP.sharp_norm]; exact (norm_le_of_norm_sub_le_mul_norm hδ1.le (hXsr k)).trans (hyin k)
    obtain ⟨z, -, hz1, hz2⟩ := exists_fixed_norm_between_sqrt_mul TP hyn
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; linarith
    refine ⟨∑ k ∈ Finset.range m, Xs k, fun g hg => ?_, ?_⟩
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hXs, smul_mul', smul_pow', hxsf k g (hH'H hg), hWf g hg]
    · have hsum := sharp_sum_sc TP (Finset.range m) Xs z hz0
        (fun k _ => (hXsn k).trans hz1)
      have e : TP.sharp (∑ k ∈ Finset.range m, Xs k) - y =
          (TP.sharp (∑ k ∈ Finset.range m, Xs k) - ∑ k ∈ Finset.range m, TP.sharp (Xs k)) +
          ∑ k ∈ Finset.range m, (TP.sharp (Xs k) - yi k) := by
        rw [Finset.sum_sub_distrib, hyis]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine hsum.trans ?_
        calc ‖z‖ * (p : ℝ)⁻¹ ≤ (Real.sqrt p * ‖y‖) * (p : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hz2 (by positivity)
          _ = δ * ‖y‖ := by rw [mul_comm (Real.sqrt p), mul_assoc, hδs, mul_comm]
      · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
          (fun k _ => (hXsr k).trans (mul_le_mul_of_nonneg_left (hyin k) hδ0))
  exact ⟨⟨W, hWf, hmove⟩, hasSharpApproxModP_of_rel TP hRH'⟩

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
