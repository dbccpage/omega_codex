import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Decomposition

namespace AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂ Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem padicComplex_norm_sum_le_of_forall_le {ι : Type} (s : Finset ι) (f : ι → ℂ_[p]) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem exists_sub_eq_sub_smul_of_telescoping (γ : baseGaloisGroup p) (F : ℂ_[p] →+ ℂ_[p]) {B C : ℝ} (hB : 0 ≤ B)
    (D : AddSubgroup ℂ_[p]) (hDKI : ∀ y ∈ D, y ∈ cyclotomicTowerClosure p)
    (hdense : ∀ x ∈ cyclotomicTowerClosure p, ∀ ε : ℝ, 0 < ε → ∃ y ∈ D, ‖x - y‖ ≤ ε)
    (hF : ∀ z ∈ cyclotomicTowerClosure p, ‖F z‖ ≤ C * ‖z‖)
    (hV : ∀ d ∈ D, ∃ V ∈ cyclotomicTowerClosure p, d - F d = V - γ • V ∧ ‖V‖ ≤ B * ‖d‖) :
    ∀ x ∈ cyclotomicTowerClosure p, ∃ V ∈ cyclotomicTowerClosure p, x - F x = V - γ • V ∧ ‖V‖ ≤ B * ‖x‖ := by
  intro x hx
  by_cases hx0 : x = 0
  · refine ⟨0, (cyclotomicClosureSubfield (p := p)).zero_mem, ?_, by rw [norm_zero]; exact mul_nonneg hB (norm_nonneg _)⟩
    rw [hx0, map_zero, AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_smul_zero₄, sub_zero]
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hsub : ∀ a b : ℂ_[p], ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by
    rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _
  have happ : ∀ k : ℕ, ∃ y ∈ D, ‖x - y‖ ≤ ‖x‖ * (1 / 2) ^ k := fun k =>
    hdense x hx _ (mul_pos hxp (pow_pos (by norm_num) k))
  choose y hyD hyx using happ
  let z : ℕ → ℂ_[p] := fun k => Nat.casesOn k 0 y
  have hz0 : z 0 = 0 := rfl
  have hzs : ∀ k, z (k + 1) = y k := fun k => rfl
  have hzD : ∀ k, z k ∈ D := fun k => by cases k with
    | zero => exact D.zero_mem
    | succ k => exact hyD k
  let d : ℕ → ℂ_[p] := fun k => z (k + 1) - z k
  have hdD : ∀ k, d k ∈ D := fun k => D.sub_mem (hzD (k + 1)) (hzD k)
  have hsumd : ∀ m, ∑ k ∈ Finset.range m, d k = z m := fun m => by
    rw [Finset.sum_range_sub (fun k => z k), hz0, sub_zero]
  have hyle : ∀ k, ‖x - y k‖ ≤ ‖x‖ := fun k => (hyx k).trans
    (mul_le_of_le_one_right hxp.le (pow_le_one₀ (by norm_num) (by norm_num)))
  have hd0 : ‖d 0‖ ≤ ‖x‖ := by
    show ‖y 0 - 0‖ ≤ ‖x‖
    rw [sub_zero]
    have e : y 0 = x - (x - y 0) := by ring
    rw [e]
    exact (hsub _ _).trans (max_le le_rfl (hyle 0))
  have hds : ∀ k, ‖d (k + 1)‖ ≤ ‖x‖ * (1 / 2) ^ k := fun k => by
    show ‖y (k + 1) - y k‖ ≤ _
    have e : y (k + 1) - y k = (x - y k) - (x - y (k + 1)) := by ring
    rw [e]
    refine (hsub _ _).trans (max_le (hyx k) ((hyx (k + 1)).trans ?_))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_succ k)) hxp.le
  have hdle : ∀ k, ‖d k‖ ≤ ‖x‖ := fun k => by
    cases k with
    | zero => exact hd0
    | succ k => exact (hds k).trans (mul_le_of_le_one_right hxp.le (pow_le_one₀ (by norm_num)
        (by norm_num)))
  choose V hVKI hVeq hVb using fun k => hV (d k) (hdD k)
  have hVle : ∀ k, ‖V k‖ ≤ B * ‖x‖ := fun k =>
    (hVb k).trans (mul_le_mul_of_nonneg_left (hdle k) hB)
  have hV0 : Tendsto V atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hg : Tendsto (fun k : ℕ => B * (‖x‖ * (1 / 2) ^ k)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (B * ‖x‖)
      simpa [mul_assoc] using this
    refine squeeze_zero_norm (fun k => ?_) hg
    exact (hVb (k + 1)).trans (mul_le_mul_of_nonneg_left (hds k) hB)
  have hsum : Summable V := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rwa [Nat.cofinite_eq_atTop]
  have hlim := hsum.hasSum.tendsto_sum_nat
  set W := ∑' k, V k with hW
  have hWKI : W ∈ cyclotomicTowerClosure p := by
    apply isClosed_cyclotomicTowerClosure.mem_of_tendsto hlim
    exact Filter.Eventually.of_forall fun m =>
      (cyclotomicClosureSubfield (p := p)).sum_mem fun k _ => hVKI k
  have hWb : ‖W‖ ≤ B * ‖x‖ := by
    have hc : Tendsto (fun m => ‖∑ k ∈ Finset.range m, V k‖) atTop (𝓝 ‖W‖) :=
      (continuous_norm.tendsto W).comp hlim
    exact le_of_tendsto hc (Filter.Eventually.of_forall fun m =>
      padicComplex_norm_sum_le_of_forall_le _ _ (mul_nonneg hB (norm_nonneg _)) fun k _ => hVle k)
  refine ⟨W, hWKI, ?_, hWb⟩
  have hpart : ∀ m, ∑ k ∈ Finset.range m, (V k - γ • V k) = z m - F (z m) := fun m => by
    rw [Finset.sum_congr rfl (fun k _ => (hVeq k).symm), Finset.sum_sub_distrib, ← map_sum,
      hsumd]
  have hzx : Tendsto z atTop (𝓝 x) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    show Tendsto y atTop (𝓝 x)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun k : ℕ => ‖x‖ * (1 / 2) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul ‖x‖
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hg
    rw [norm_sub_rev]; exact hyx k
  have hzKI : ∀ m, z m ∈ cyclotomicTowerClosure p := fun m => hDKI _ (hzD m)
  have hFz : Tendsto (fun m => F (z m)) atTop (𝓝 (F x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hC : Tendsto (fun m => |C| * ‖z m - x‖) atTop (𝓝 0) := by
      have := ((tendsto_iff_norm_sub_tendsto_zero.1 hzx).const_mul |C|)
      simpa using this
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hC
    rw [← map_sub]
    exact (hF _ ((cyclotomicClosureSubfield (p := p)).sub_mem (hzKI m) hx)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  have h1 : Tendsto (fun m => ∑ k ∈ Finset.range m, (V k - γ • V k)) atTop (𝓝 (x - F x)) := by
    simp_rw [hpart]; exact hzx.sub hFz
  have h2 : Tendsto (fun m => ∑ k ∈ Finset.range m, (V k - γ • V k)) atTop (𝓝 (W - γ • W)) := by
    have hγ : Tendsto (fun m => γ • ∑ k ∈ Finset.range m, V k) atTop (𝓝 (γ • W)) :=
      ((continuous_baseGaloisGroup_smul_padicComplex γ).tendsto W).comp hlim
    have := hlim.sub hγ
    refine this.congr (fun m => ?_)
    rw [baseGaloisGroup_smul_sum, Finset.sum_sub_distrib]
  exact tendsto_nhds_unique h1 h2

end

end AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower
