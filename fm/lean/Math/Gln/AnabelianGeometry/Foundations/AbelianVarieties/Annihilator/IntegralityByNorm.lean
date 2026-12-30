import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.RationalTateSpace
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.LargeNormVectors

noncomputable section

open Classical

namespace PadicSections.G.IntegralOfNorm

open PadicSections.G.RationalTateSpace

variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n]

theorem lpos : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
theorem one_lt_cast_prime : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
theorem lne : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero

theorem padic_norm_prime_pow₃ (k : ℕ) : ‖(l : ℚ_[l]) ^ k‖ = ((l : ℝ) ^ k)⁻¹ := by
  rw [norm_pow, Padic.norm_p, inv_pow]

theorem padic_norm_prime_pow_inv (k : ℕ) : ‖((l : ℚ_[l]) ^ k)⁻¹‖ = (l : ℝ) ^ k := by
  rw [norm_inv, padic_norm_prime_pow₃, inv_inv]

theorem bound (v : n → ℚ_[l]) : ∃ m : ℕ, ‖(l : ℚ_[l]) ^ m • v‖ ≤ 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖v‖ (one_lt_cast_prime (l := l))
  refine ⟨m, ?_⟩
  rw [norm_smul, padic_norm_prime_pow₃, inv_mul_le_iff₀ (pow_pos lpos m), mul_one]
  exact hm.le

theorem int_of_norm {v : n → ℚ_[l]} (hv : ‖v‖ ≤ 1) : ∀ i, ‖v i‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mp hv

theorem anC : PadicSections.G.RationalTateSpace.TorsionInTateSpace := by
  intro l _ n G _ _ ι₀ S h1
  set P : Set (n → ℚ_[l]) := {v | ι₀ v ∈ S} with hPdef
  have hL : ∀ v : n → ℚ_[l], ‖v‖ ≤ 1 → v ∈ P := fun v hv => by
    show ι₀ v ∈ S; rw [(h1 v).2 (int_of_norm hv)]; exact S.zero_mem
  have hPadd : ∀ v w, v ∈ P → w ∈ P → v + w ∈ P := fun v w hv hw => by
    show ι₀ (v + w) ∈ S; rw [map_add]; exact S.add_mem hv hw
  have hPsub : ∀ v w, v ∈ P → w ∈ P → v - w ∈ P := fun v w hv hw => by
    show ι₀ (v - w) ∈ S; rw [map_sub]; exact S.sub_mem hv hw
  have hPn : ∀ (m : ℕ) v, v ∈ P → ((m : ℚ_[l])) • v ∈ P := fun m v hv => by
    show ι₀ _ ∈ S; rw [Nat.cast_smul_eq_nsmul, map_nsmul]; exact S.nsmul_mem hv m
  have hPz : ∀ (a : ℤ_[l]) v, v ∈ P → (a : ℚ_[l]) • v ∈ P := by
    intro a v hv
    obtain ⟨N, hN⟩ := bound (l := l) v
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec N a)
    have ha : (a : ℚ_[l]) = ((PadicInt.appr a N : ℕ) : ℚ_[l]) + (d : ℚ_[l]) * (l : ℚ_[l]) ^ N := by
      have := congrArg (fun x : ℤ_[l] => (x : ℚ_[l])) hd
      simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub] at this
      linear_combination -this
    rw [ha, add_smul, mul_smul]
    refine hPadd _ _ (hPn _ v hv) (hL _ ?_)
    rw [norm_smul]
    exact mul_le_one₀ d.2 (norm_nonneg _) hN
  have hWP : ∀ w ∈ RationalTateSpace₂ ι₀ S, w ∈ P := fun w hw => by have := hw 1; rwa [one_smul] at this
  have hkey : ∀ x, (∀ k : ℕ, ((l : ℚ_[l]) ^ k)⁻¹ • x ∈ P) → x ∈ RationalTateSpace₂ ι₀ S := by
    intro x hx c
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖c‖ (one_lt_cast_prime (l := l))
    have hak : ‖(l : ℚ_[l]) ^ k * c‖ ≤ 1 := by
      rw [norm_mul, padic_norm_prime_pow₃, inv_mul_le_iff₀ (pow_pos lpos k), mul_one]; exact hk.le
    have e : c • x = (((⟨(l : ℚ_[l]) ^ k * c, hak⟩ : ℤ_[l]) : ℚ_[l])) • (((l : ℚ_[l]) ^ k)⁻¹ • x) := by
      rw [smul_smul]
      congr 1
      show c = (l : ℚ_[l]) ^ k * c * ((l : ℚ_[l]) ^ k)⁻¹
      rw [mul_comm ((l : ℚ_[l]) ^ k) c, mul_inv_cancel_right₀ (pow_ne_zero _ lne)]
    show ι₀ (c • x) ∈ S
    rw [e]
    exact hPz _ _ (hx k)
  set U : Set (n → ℚ_[l]) := {x | ∃ w ∈ RationalTateSpace₂ ι₀ S, ‖x - w‖ ≤ (l : ℝ)⁻¹} with hUdef
  have hUo : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨w, hw, hxw⟩
    refine ⟨(l : ℝ)⁻¹, inv_pos.mpr lpos, fun y hy => ⟨w, hw, ?_⟩⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [pi_norm_le_iff_of_nonneg (inv_pos.mpr lpos).le]
    intro i
    have h1 : ‖(y - x) i‖ ≤ (l : ℝ)⁻¹ := ((pi_norm_lt_iff (inv_pos.mpr lpos)).mp hy i).le
    have h2 : ‖(x - w) i‖ ≤ (l : ℝ)⁻¹ := (pi_norm_le_iff_of_nonneg (inv_pos.mpr lpos).le).mp hxw i
    have e : (y - w) i = (y - x) i + (x - w) i := by simp
    rw [e]
    exact (Padic.nonarchimedean _ _).trans (max_le h1 h2)
  have hVc : ∀ k : ℕ, IsClosed {x : n → ℚ_[l] | ((l : ℚ_[l]) ^ k)⁻¹ • x ∈ P} := by
    intro k
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    refine ⟨((l : ℝ) ^ k)⁻¹, inv_pos.mpr (pow_pos lpos k), fun y hy hyP => hx ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hint : ((l : ℚ_[l]) ^ k)⁻¹ • (y - x) ∈ P := by
      apply hL
      rw [norm_smul, padic_norm_prime_pow_inv]
      have := (mul_lt_mul_of_pos_left hy (pow_pos (lpos (l := l)) k))
      rw [mul_inv_cancel₀ (pow_ne_zero _ (lpos (l := l)).ne')] at this
      exact this.le
    have e : ((l : ℚ_[l]) ^ k)⁻¹ • x = ((l : ℚ_[l]) ^ k)⁻¹ • y - ((l : ℚ_[l]) ^ k)⁻¹ • (y - x) := by
      rw [smul_sub]; abel
    show ((l : ℚ_[l]) ^ k)⁻¹ • x ∈ P
    rw [e]
    exact hPsub _ _ hyP hint
  have hk₀ : ∃ k₀ : ℕ, ∀ x : n → ℚ_[l], ‖x‖ ≤ 1 → ((l : ℚ_[l]) ^ k₀)⁻¹ • x ∈ P → x ∈ U := by
    by_contra hc
    push Not at hc
    set C : ℕ → Set (n → ℚ_[l]) := fun k => {x | ‖x‖ ≤ 1} ∩ {x | ((l : ℚ_[l]) ^ k)⁻¹ • x ∈ P} ∩ Uᶜ with hC
    have hdec : ∀ k, C (k + 1) ⊆ C k := by
      rintro k x ⟨⟨h1x, h2x⟩, h3x⟩
      refine ⟨⟨h1x, ?_⟩, h3x⟩
      have e : ((l : ℚ_[l]) ^ k)⁻¹ • x = ((l : ℕ) : ℚ_[l]) • (((l : ℚ_[l]) ^ (k + 1))⁻¹ • x) := by
        have hl0 : (l : ℚ_[l]) ≠ 0 := lne
        rw [smul_smul]
        congr 1
        rw [pow_succ]
        field_simp
      show ((l : ℚ_[l]) ^ k)⁻¹ • x ∈ P
      rw [e]
      exact hPn l _ h2x
    have hne : ∀ k, (C k).Nonempty := by
      intro k
      obtain ⟨x, h1x, h2x, h3x⟩ := hc k
      exact ⟨x, ⟨h1x, h2x⟩, h3x⟩
    have hcl : ∀ k, IsClosed (C k) := fun k =>
      ((isClosed_le continuous_norm continuous_const).inter (hVc k)).inter hUo.isClosed_compl
    have hcpt : IsCompact (C 0) :=
      (isCompact_closedBall (0 : n → ℚ_[l]) 1).of_isClosed_subset (hcl 0)
        (fun x hx => mem_closedBall_zero_iff.mpr hx.1.1)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hdec hne hcpt hcl
    rw [Set.mem_iInter] at hx
    have hxW : x ∈ RationalTateSpace₂ ι₀ S := hkey x (fun k => (hx k).1.2)
    exact (hx 0).2 ⟨x, hxW, by rw [sub_self, norm_zero]; exact (inv_pos.mpr lpos).le⟩
  obtain ⟨k₀, hk₀⟩ := hk₀
  have hind : ∀ m : ℕ, ∀ v ∈ P, ‖(l : ℚ_[l]) ^ m • v‖ ≤ 1 →
      ∃ w ∈ RationalTateSpace₂ ι₀ S, ‖(l : ℚ_[l]) ^ k₀ • v - w‖ ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro v _ hm
      refine ⟨0, (RationalTateSpace₂ ι₀ S).zero_mem, ?_⟩
      rw [sub_zero, norm_smul]
      rw [pow_zero, one_smul] at hm
      exact mul_le_one₀ (PadicSections.G.PrimePowerNormBound.padicNorm_prime_pow_le_one l k₀) (norm_nonneg _) hm
    | succ m ih =>
      intro v hv hm
      by_cases hmk : m + 1 ≤ k₀
      · refine ⟨0, (RationalTateSpace₂ ι₀ S).zero_mem, ?_⟩
        rw [sub_zero, show k₀ = (k₀ - (m + 1)) + (m + 1) by omega, pow_add, mul_smul, norm_smul]
        exact mul_le_one₀ (PadicSections.G.PrimePowerNormBound.padicNorm_prime_pow_le_one l _) (norm_nonneg _) hm
      · push Not at hmk
        set x := (l : ℚ_[l]) ^ (m + 1) • v with hxdef
        have hxP : ((l : ℚ_[l]) ^ k₀)⁻¹ • x ∈ P := by
          have e : ((l : ℚ_[l]) ^ k₀)⁻¹ • x = (((l ^ (m + 1 - k₀) : ℕ)) : ℚ_[l]) • v := by
            rw [hxdef, smul_smul, show m + 1 = (m + 1 - k₀) + k₀ by omega, pow_add, ← mul_assoc,
              mul_comm _ ((l : ℚ_[l]) ^ (m + 1 - k₀)), mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ lne),
              mul_one]
            push_cast; congr 2; omega
          rw [e]; exact hPn _ v hv
        obtain ⟨w, hw, hxw⟩ := hk₀ x hm hxP
        set v' := v - ((l : ℚ_[l]) ^ (m + 1))⁻¹ • w with hv'def
        have hv' : v' ∈ P := hPsub _ _ hv (hWP _ ((RationalTateSpace₂ ι₀ S).smul_mem _ hw))
        have hv'm : ‖(l : ℚ_[l]) ^ m • v'‖ ≤ 1 := by
          have e : (l : ℚ_[l]) ^ m • v' = (l : ℚ_[l])⁻¹ • (x - w) := by
            have hl0 : (l : ℚ_[l]) ≠ 0 := lne
            rw [hv'def, hxdef, smul_sub, smul_smul, smul_sub, smul_smul]
            congr 1
            · congr 1; rw [pow_succ]; field_simp
            · congr 1; rw [pow_succ]; field_simp
          rw [e, norm_smul, norm_inv, Padic.norm_p, inv_inv]
          have := mul_le_mul_of_nonneg_left hxw (lpos (l := l)).le
          rwa [mul_inv_cancel₀ (lpos (l := l)).ne'] at this
        obtain ⟨w', hw', hvw'⟩ := ih v' hv' hv'm
        refine ⟨w' + (l : ℚ_[l]) ^ k₀ • ((l : ℚ_[l]) ^ (m + 1))⁻¹ • w,
          (RationalTateSpace₂ ι₀ S).add_mem hw' ((RationalTateSpace₂ ι₀ S).smul_mem _ ((RationalTateSpace₂ ι₀ S).smul_mem _ hw)), ?_⟩
        have e : (l : ℚ_[l]) ^ k₀ • v - (w' + (l : ℚ_[l]) ^ k₀ • ((l : ℚ_[l]) ^ (m + 1))⁻¹ • w) =
            (l : ℚ_[l]) ^ k₀ • v' - w' := by
          rw [hv'def, smul_sub]; abel
        rw [e]; exact hvw'
  refine ⟨k₀, fun v hv => ?_⟩
  obtain ⟨m, hm⟩ := bound (l := l) v
  obtain ⟨w, hw, hvw⟩ := hind m v hv hm
  refine ⟨w, hw, fun i => ?_⟩
  have := int_of_norm hvw i
  simpa [smul_eq_mul] using this

end PadicSections.G.IntegralOfNorm
