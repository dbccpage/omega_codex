import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.OrthonormalBases.Basic

namespace AbsoluteGrothendieck.WittFrames.UltrametricOrthonormalBases
noncomputable section

variable {K : Type} [NormedField K] {h : ℕ}

theorem norm_fin_succ {l : ℕ} (Y : Fin (l + 1) → K) :
    ‖Y‖ = max ‖fun a : Fin l => Y a.castSucc‖ ‖Y (Fin.last l)‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (norm_nonneg _))).2 fun a => ?_
    induction a using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast i => exact (norm_le_pi_norm (fun a : Fin l => Y a.castSucc) i).trans (le_max_left _ _)
  · exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm Y _)
      (norm_le_pi_norm Y _)

theorem on_ext {N : (Fin h → K) → ℝ} {l : ℕ} {e : Fin l → Fin h → K} (hN : NormOn N) (he : IsOrthonormalFamilyFor N e)
    (w : Fin h → K) (y : Fin l → K) (ρ : K) (hρ : ρ ≠ 0)
    (hd : N (w - ∑ a, y a • e a) = ‖ρ‖)
    (hmin : ∀ y' : Fin l → K, ‖ρ‖ ≤ N (w - ∑ a, y' a • e a)) (Y' : Fin l → K) (t : K) :
    N (∑ a, Y' a • e a + t • (ρ⁻¹ • (w - ∑ a, y a • e a))) = max ‖Y'‖ ‖t‖ := by
  have hv : N (ρ⁻¹ • (w - ∑ a, y a • e a)) = 1 := by
    rw [hN.smul, hd, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hρ)]
  have hS1 : N (∑ a, Y' a • e a + t • (ρ⁻¹ • (w - ∑ a, y a • e a))) ≤ max ‖Y'‖ ‖t‖ := by
    have h1 := hN.add_le (∑ a, Y' a • e a) (t • (ρ⁻¹ • (w - ∑ a, y a • e a)))
    rwa [he, hN.smul t, hv, mul_one] at h1
  have hS2 : ‖t‖ ≤ N (∑ a, Y' a • e a + t • (ρ⁻¹ • (w - ∑ a, y a • e a))) := by
    by_cases ht : t = 0
    · rw [ht, norm_zero]; exact normOn_nonneg hN _
    · have hsum : ∑ a, (y - (ρ / t) • Y') a • e a =
          ∑ a, y a • e a - (ρ / t) • ∑ a, Y' a • e a := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Pi.sub_apply, Pi.smul_apply, sub_smul, smul_eq_mul, mul_smul]
      have hc : (t * ρ⁻¹) * (ρ / t) = 1 := by field_simp
      have hrw : ∑ a, Y' a • e a + t • (ρ⁻¹ • (w - ∑ a, y a • e a)) =
          (t * ρ⁻¹) • (w - ∑ a, (y - (ρ / t) • Y') a • e a) := by
        rw [hsum, show w - (∑ a, y a • e a - (ρ / t) • ∑ a, Y' a • e a) =
          (w - ∑ a, y a • e a) + (ρ / t) • ∑ a, Y' a • e a by abel, smul_add, smul_smul (t * ρ⁻¹) (ρ / t), hc,
          one_smul, smul_smul t ρ⁻¹, add_comm]
      rw [hrw, hN.smul, norm_mul, norm_inv]
      have h2 := hmin (y - (ρ / t) • Y')
      have hρ' : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
      calc ‖t‖ = ‖t‖ * ‖ρ‖⁻¹ * ‖ρ‖ := by field_simp
        _ ≤ ‖t‖ * ‖ρ‖⁻¹ * N (w - ∑ a, (y - (ρ / t) • Y') a • e a) := by gcongr
  apply le_antisymm hS1
  refine max_le ?_ hS2
  have h3 := normOn_sub_le hN (∑ a, Y' a • e a + t • (ρ⁻¹ • (w - ∑ a, y a • e a)))
    (t • (ρ⁻¹ • (w - ∑ a, y a • e a)))
  rw [add_sub_cancel_right, he, hN.smul t, hv, mul_one] at h3
  exact h3.trans (max_le le_rfl hS2)

theorem on_snoc {N : (Fin h → K) → ℝ} {l : ℕ} {e : Fin l → Fin h → K} (hN : NormOn N) (he : IsOrthonormalFamilyFor N e)
    (w : Fin h → K) (y : Fin l → K) (ρ : K) (hρ : ρ ≠ 0)
    (hd : N (w - ∑ a, y a • e a) = ‖ρ‖)
    (hmin : ∀ y' : Fin l → K, ‖ρ‖ ≤ N (w - ∑ a, y' a • e a)) :
    IsOrthonormalFamilyFor N (Fin.snoc e (ρ⁻¹ • (w - ∑ a, y a • e a)) : Fin (l + 1) → Fin h → K) := by
  intro Y
  rw [Fin.sum_univ_castSucc, norm_fin_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact on_ext hN he w y ρ hρ hd hmin (fun a => Y a.castSucc) (Y (Fin.last l))

theorem exists_out {E : Type} [Field E] (j : E →+* K) {l : ℕ} (hl : l < h) (v : Fin l → Fin h → K) :
    ∃ w : Fin h → E, ∀ y : Fin l → K, (fun b => j (w b)) ≠ ∑ a, y a • v a := by
  by_contra hcon
  push_neg at hcon
  have hall : ∀ b : Fin h, (Pi.single b 1 : Fin h → K) ∈ Submodule.span K (Set.range v) := by
    intro b
    obtain ⟨y, hy⟩ := hcon (Pi.single b 1)
    have hj : (fun c => j ((Pi.single b (1 : E) : Fin h → E) c)) = (Pi.single b 1 : Fin h → K) := by
      funext c
      by_cases hc : c = b <;> simp [hc]
    rw [← hj, hy]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have htop : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun K (Fin h)).span_eq, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [Pi.basisFun_apply]
    exact hall b
  have h1 := finrank_range_le_card (R := K) v
  rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
  omega

end
end AbsoluteGrothendieck.WittFrames.UltrametricOrthonormalBases
