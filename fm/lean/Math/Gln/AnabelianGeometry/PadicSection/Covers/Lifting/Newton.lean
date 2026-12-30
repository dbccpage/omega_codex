import Gln.AnabelianGeometry.PadicSection.Covers.Lifting.Hensel
import Gln.AnabelianGeometry.PadicSection.Covers.Lifting.Deformation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Lift

variable {p : ℕ} [hp : Fact p.Prime] {L ι : Type} [Field L] {v : AbsoluteValue L ℝ} {π u₁ u₂ h : L}

variable (p π u₁ u₂ h) in
def defect : L := u₁ + u₂ + π ^ p * (u₁ * u₂) - isogeny p π h

omit hp in
theorem defect_eq (hπ : π ≠ 0) : defect p π u₁ u₂ h =
    (π ^ p)⁻¹ * ((1 + π ^ p * u₁) * (1 + π ^ p * u₂) - (1 + π * h) ^ p) := by
  rw [defect, isogeny]
  generalize (1 + π * h) ^ p = z
  field_simp
  ring

theorem IsDworkRoot.exists_defect_eq_zero [Algebra (PadicAlgCl p) L] [Fintype ι] (H : IsDworkRoot p v π)
    (hc : ∀ c : PadicAlgCl p, v (algebraMap _ L c) = ‖c‖) {U₁ U₂ U₃ : Submodule (PadicAlgCl p) L}
    {e₁ e₂ e₃ : ι → L} (he₁ : ∀ i, e₁ i ∈ U₁ ∧ v (e₁ i) ≤ 1) (he₂ : ∀ i, e₂ i ∈ U₂ ∧ v (e₂ i) ≤ 1)
    (he₃ : ∀ i, e₃ i ∈ U₃ ∧ v (e₃ i) ≤ 1)
    (hw : ∀ c : ι → PadicAlgCl p, ‖c‖ ≤ v (∑ i, c i • (e₁ + e₂ + e₃) i))
    (hU : ∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, ∀ h ∈ U₃,
      defect p π u₁ u₂ h ∈ Submodule.span (PadicAlgCl p) (Set.range (e₁ + e₂ + e₃)))
    (h₁ : u₁ ∈ U₁ ∧ v u₁ ≤ 1) (h₂ : u₂ ∈ U₂ ∧ v u₂ ≤ 1) (h₃ : h ∈ U₃ ∧ v h ≤ 1)
    (h0 : v (u₁ + u₂ - (h ^ p - h)) < 1) :
    ∃ u₁' ∈ U₁, ∃ u₂' ∈ U₂, ∃ h', v (u₁' - u₁) < 1 ∧ v u₂' ≤ 1 ∧ defect p π u₁' u₂' h' = 0 := by
  have hv := H.isNonarchimedean
  obtain ⟨ε, hε, hπ, hε₁, hε₂⟩ : ∃ ε < 1, v π ≤ ε ∧ v (u₁ + u₂ - (h ^ p - h)) ≤ ε ∧
      v (isogeny p π h - (h ^ p - h)) ≤ ε :=
    ⟨_, max_lt H.lt_one (max_lt h0 (H.val_isogeny_sub h₃.2)), by simp⟩
  have hε0 := (v.nonneg π).trans hπ
  have small {a : L} {r : ℝ} (ha : v a ≤ r) : v (π ^ p * a) ≤ ε * r :=
    (v.map_mul _ _).trans_le (mul_le_mul (H.val_pow_le_self.trans hπ) ha (v.nonneg a) hε0)
  let S (e : ι → L) := Fintype.linearCombination (PadicAlgCl p) e
  have hS {U : Submodule (PadicAlgCl p) L} {e : ι → L} (he : ∀ i, e i ∈ U ∧ v (e i) ≤ 1) (c) :
      S e c ∈ U ∧ v (S e c) ≤ ‖c‖ :=
    ⟨U.sum_mem fun i _ => U.smul_mem _ (he i).1, val_sum_le hv (norm_nonneg c) fun i _ => by
      rw [Algebra.smul_def, mul_comm]
      exact val_mul_le (he i).2 ((hc _).trans_le (norm_le_pi_norm c i))⟩
  have integral {U : Submodule (PadicAlgCl p) L} {e : ι → L} (he : ∀ i, e i ∈ U ∧ v (e i) ≤ 1) {u c}
      (hu : v u ≤ 1) (hc : ‖c‖ ≤ ε) : v (u + S e c) ≤ 1 :=
    val_add_le hv hu ((hS he c).2.trans (hc.trans hε.le))
  let P (u : L) (e : ι → L) : MvPolynomial ι L := .C u + ∑ i, .X i * .C (e i)
  obtain ⟨c, hc, hz⟩ := exists_zero v (S (e₁ + e₂ + e₃)) hw
    (f := fun c => defect p π (u₁ + S e₁ c) (u₂ + S e₂ c) (h + S e₃ c))
    (.C (π ^ p)⁻¹ * ((1 + .C π ^ p * P u₁ e₁) * (1 + .C π ^ p * P u₂ e₂) - (1 + .C π * P h e₃) ^ p))
    (fun c => by simp [defect_eq H.ne_zero, P, S, Fintype.linearCombination_apply, Algebra.smul_def])
    (fun c => (Fintype.range_linearCombination _ _).ge <| hU _ (add_mem h₁.1 (hS he₁ c).1) _
      (add_mem h₂.1 (hS he₂ c).1) _ (add_mem h₃.1 (hS he₃ c).1)) hε
    (by
      convert val_add_le hv (val_sub_le hv hε₁ hε₂) ((small (val_mul_le h₁.2 h₂.2)).trans (mul_one ε).le)
        using 2
      simp only [map_zero, add_zero, defect]
      ring)
    fun c c' hc hc' => by
      have hd : ‖c - c'‖ ≤ ε := by
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hc, hc'])
      have hsum (c) : S (e₁ + e₂ + e₃) c = S e₁ c + S e₂ c + S e₃ c := by
        simp [S, Fintype.linearCombination_apply, Finset.sum_add_distrib]
      convert val_sub_le hv (small (val_add_le hv
        (val_mul_le (integral he₁ h₁.2 hc) (hS he₂ (c - c')).2)
        (val_mul_le (integral he₂ h₂.2 hc') (hS he₁ (c - c')).2)))
        ((H.val_isogeny_add_small (integral he₃ h₃.2 hc') hε.le hπ ((hS he₃ _).2.trans hd)).trans
          (mul_le_mul_of_nonneg_left (hS he₃ _).2 hε0)) using 2
      simp only [defect, hsum, map_sub, add_add_sub_cancel]
      ring
  exact ⟨_, add_mem h₁.1 (hS he₁ c).1, _, add_mem h₂.1 (hS he₂ c).1, _,
    by simpa using ((hS he₁ c).2.trans hc).trans_lt hε, integral he₂ h₂.2 hc, hz⟩

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Lift
