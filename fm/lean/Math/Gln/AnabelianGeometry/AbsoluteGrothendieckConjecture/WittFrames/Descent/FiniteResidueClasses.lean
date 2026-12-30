import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.Descent.CoordinateMaps

namespace AbsoluteGrothendieck.WittFrames.De
noncomputable section
open AbsoluteGrothendieck.WittFrames Matrix

variable {K : Type} [NormedField K] [IsUltrametricDist K] {h : ℕ}

theorem fix_close {E : Type} [Field E] (j : E →+* K) (hR : ResOnto j) (i : K →+* K)
    (hi : Aut j i) (z : Fin h → K) (hz : ‖z‖ ≤ 1) (b : Fin h) : ‖i (z b) - z b‖ < 1 := by
  obtain ⟨c, hc⟩ := hR (z b) ((norm_le_pi_norm z b).trans hz)
  have : i (z b) - z b = i (z b - j c) - (z b - j c) := by rw [map_sub, hi.2]; ring
  rw [this]
  exact (norm_sub_le_max_norm₃ _ _).trans_lt (max_lt (by rw [hi.1]; exact hc) hc)

theorem v_eq (f fi : Matrix (Fin h) (Fin h) K) (hff : f * fi = 1) {l : ℕ} (W : Fin h → K)
    (Ev : Fin l → Fin h → K) (y : Fin l → K) (ρ : K) (hρ : ρ ≠ 0) (i : K →+* K)
    (hW : vmap i W = W) (hEv : ∀ a : Fin l, vmap i (Ev a) = Ev a) :
    (fi * f.map i) *ᵥ vmap i (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) =
      (ρ / i ρ) • (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) +
        ∑ a, ((y a - i (y a)) / i ρ) • (fi *ᵥ Ev a) := by
  have h1 : f.map i * fi.map i = 1 := by
    rw [← Matrix.map_mul, hff, Matrix.map_one _ (map_zero i) (map_one i)]
  have hiρ : i ρ ≠ 0 := (map_ne_zero i).2 hρ
  rw [vmap_smul, vmap_mulVec, vmap_sub, vecMap_sum, hW]
  simp only [vmap_smul, hEv, map_inv₀]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]
  have hc : ρ / i ρ * ρ⁻¹ = (i ρ)⁻¹ := by field_simp
  have hs : ∑ a, ((y a - i (y a)) / i ρ) • (fi *ᵥ Ev a) =
      (i ρ)⁻¹ • (∑ a, y a • (fi *ᵥ Ev a) - ∑ a, i (y a) • (fi *ᵥ Ev a)) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sub_smul, smul_smul, div_eq_inv_mul]
  rw [smul_smul, hc, hs, ← smul_add]
  congr 1
  abel

theorem exists_V {E : Type} [Field E] (j : E →+* K) (hR : ResOnto j)
    (f fi : Matrix (Fin h) (Fin h) K)
    (H1 : ∀ i : K →+* K, Aut j i → IsIntegralMatrix (fi * f.map i))
    (H2 : ∀ a b : Fin h, ∃ T : Finset K, ∀ i : K →+* K, Aut j i →
      ∃ t : K, t ∈ T ∧ ‖(fi * f.map i) a b - t‖ < 1)
    (z : Fin h → K) (hz : ‖z‖ ≤ 1) :
    ∃ V : Finset (Fin h → K), ∀ i : K →+* K, Aut j i →
      ∃ v' ∈ V, ‖(fi * f.map i) *ᵥ vmap i z - v'‖ < 1 := by
  classical
  choose T hT using H2
  refine ⟨(Fintype.piFinset fun a : Fin h => Fintype.piFinset fun b : Fin h => T a b).image
    (fun t : Fin h → Fin h → K => fun a => ∑ b, t a b * z b), ?_⟩
  intro i hi
  refine ⟨fun a => ∑ b, (hT a b i hi).choose * z b, Finset.mem_image.2
    ⟨fun a b => (hT a b i hi).choose, Fintype.mem_piFinset.2 fun a =>
      Fintype.mem_piFinset.2 fun b => (hT a b i hi).choose_spec.1, rfl⟩, ?_⟩
  refine (pi_norm_lt_iff one_pos).2 fun a => ?_
  have hsum : ((fi * f.map i) *ᵥ vmap i z - fun a => ∑ b, (hT a b i hi).choose * z b) a =
      ∑ b, ((fi * f.map i) a b * (i (z b) - z b) +
        ((fi * f.map i) a b - (hT a b i hi).choose) * z b) := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, vmap, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hsum]
  refine sum_lt_one _ _ fun b _ => ?_
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖(fi * f.map i) a b‖ * ‖i (z b) - z b‖ ≤ 1 * ‖i (z b) - z b‖ :=
          mul_le_mul_of_nonneg_right (H1 i hi a b) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact fix_close j hR i hi z hz b
  · rw [norm_mul]
    calc ‖(fi * f.map i) a b - (hT a b i hi).choose‖ * ‖z b‖ ≤
          ‖(fi * f.map i) a b - (hT a b i hi).choose‖ * 1 :=
          mul_le_mul_of_nonneg_left ((norm_le_pi_norm z b).trans hz) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact (hT a b i hi).choose_spec.2

theorem core {E : Type} [Field E] (j : E →+* K) (hR : ResOnto j) {l : ℕ}
    (f fi : Matrix (Fin h) (Fin h) K) (hff : f * fi = 1)
    (H1 : ∀ i : K →+* K, Aut j i → IsIntegralMatrix (fi * f.map i))
    (H2 : ∀ a b : Fin h, ∃ T : Finset K, ∀ i : K →+* K, Aut j i →
      ∃ t : K, t ∈ T ∧ ‖(fi * f.map i) a b - t‖ < 1)
    (W : Fin h → K) (Ev : Fin l → Fin h → K) (hW : ∀ i : K →+* K, Aut j i → vmap i W = W)
    (hEv : ∀ i : K →+* K, Aut j i → ∀ a : Fin l, vmap i (Ev a) = Ev a)
    (y : Fin l → K) (ρ : K) (hρ : ρ ≠ 0)
    (hz : ‖ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))‖ ≤ 1)
    (horth : ∀ (c : K) (cv : Fin l → K), max ‖c‖ ‖cv‖ ≤
      ‖c • (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) + ∑ a, cv a • (fi *ᵥ Ev a)‖) :
    (∃ T : Finset K, ∀ i : K →+* K, Aut j i → ∃ t ∈ T, ‖ρ / i ρ - t‖ < 1) ∧
    ∀ a : Fin l, ∃ T : Finset K, ∀ i : K →+* K, Aut j i →
      ∃ t ∈ T, ‖(y a - i (y a)) / i ρ - t‖ < 1 := by
  obtain ⟨V, hV⟩ := exists_V j hR f fi H1 H2 _ hz
  have hv : ∀ i : K →+* K, Aut j i → (fi * f.map i) *ᵥ vmap i (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) =
      (ρ / i ρ) • (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) +
        ∑ a, ((y a - i (y a)) / i ρ) • (fi *ᵥ Ev a) :=
    fun i hi => v_eq f fi hff W Ev y ρ hρ i (hW i hi) (hEv i hi)
  have hsep : ∀ i i' : K →+* K, Aut j i → Aut j i' →
      ‖(fi * f.map i) *ᵥ vmap i (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) -
        (fi * f.map i') *ᵥ vmap i' (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a)))‖ < 1 →
      ‖ρ / i ρ - ρ / i' ρ‖ < 1 ∧
        ‖(fun a => (y a - i (y a)) / i ρ) - (fun a => (y a - i' (y a)) / i' ρ)‖ < 1 := by
    intro i i' hi hi' hlt
    rw [hv i hi, hv i' hi'] at hlt
    have heq : ((ρ / i ρ) • (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) +
          ∑ a, ((y a - i (y a)) / i ρ) • (fi *ᵥ Ev a)) -
        ((ρ / i' ρ) • (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) +
          ∑ a, ((y a - i' (y a)) / i' ρ) • (fi *ᵥ Ev a)) =
        (ρ / i ρ - ρ / i' ρ) • (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) +
          ∑ a, ((fun a => (y a - i (y a)) / i ρ) - (fun a => (y a - i' (y a)) / i' ρ)) a •
            (fi *ᵥ Ev a) := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      abel
    rw [heq] at hlt
    have h3 := (horth _ _).trans_lt hlt
    exact ⟨(le_max_left _ _).trans_lt h3, (le_max_right _ _).trans_lt h3⟩
  refine ⟨fin_classes (fun i => Aut j i) _ V hV (fun i => ρ / i ρ)
    fun i i' hi hi' hlt => (hsep i i' hi hi' hlt).1, fun a => ?_⟩
  exact fin_classes (fun i => Aut j i) _ V hV (fun i => (y a - i (y a)) / i ρ)
    fun i i' hi hi' hlt => (norm_le_pi_norm _ a).trans_lt (hsep i i' hi hi' hlt).2

end
end AbsoluteGrothendieck.WittFrames.De
