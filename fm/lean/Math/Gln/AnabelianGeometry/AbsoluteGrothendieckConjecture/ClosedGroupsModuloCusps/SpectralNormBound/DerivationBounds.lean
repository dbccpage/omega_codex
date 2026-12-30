import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
variable {Ψ : Type} [NormedField Ψ] [IsUltrametricDist Ψ] {D : Ψ →+ Ψ}

theorem bd_quot (hD : ∀ a b, D (a * b) = D a * b + a * D b) {u v : Ψ} (hv : v ≠ 0) {ε : ℝ}
    (h1 : ‖D u‖ ≤ ε * ‖u‖) (h2 : ‖D v‖ ≤ ε * ‖v‖) :
    D (u / v) * v ^ 2 = D u * v - u * D v ∧ ‖D (u / v)‖ ≤ ε * ‖u / v‖ := by
  have e : D (u / v) * v ^ 2 = D u * v - u * D v := by
    have := hD (u / v) v
    rw [div_mul_cancel₀ _ hv] at this
    rw [this]; field_simp; ring
  refine ⟨e, ?_⟩
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h3 : ‖D (u / v)‖ * ‖v‖ ^ 2 ≤ ε * ‖u‖ * ‖v‖ := by
    rw [← norm_pow, ← norm_mul, e, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right h1 hv'.le
    · rw [norm_neg, norm_mul]
      calc _ ≤ ‖u‖ * (ε * ‖v‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = _ := by ring
  refine le_of_mul_le_mul_right (h3.trans (le_of_eq ?_)) (pow_pos hv' 2)
  rw [norm_div]; field_simp

theorem bd_dom {y t : Ψ} {ε δ : ℝ} (hεδ : ε < δ) (ht : δ ≤ ‖t‖) (hy : ‖D y‖ ≤ ε * ‖y‖) :
    δ * ‖y‖ ≤ ‖D y + t * y‖ := by
  by_cases h0 : y = 0
  · simp [h0]
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 h0
  have h1 : δ * ‖y‖ ≤ ‖t * y‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ht hy'.le
  have h2 : ‖D y‖ < δ * ‖y‖ := hy.trans_lt (mul_lt_mul_of_pos_right hεδ hy')
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h2.trans_le h1).ne]
  exact h1.trans (le_max_right _ _)

theorem bd_den {R : Type} [CommRing R] [IsDomain R] (W : Subring R) {ι : Type} (Ξ : Finset ι) (b : ι → R)
    (dec : ∀ f, ∃ u : ι → R, (∀ ξ ∈ Ξ, u ξ ∈ W) ∧ f = ∑ ξ ∈ Ξ, b ξ * u ξ) {g : R} (hg : g ≠ 0) :
    ∃ g', g * g' ∈ W ∧ g * g' ≠ 0 := by
  classical
  have : Module.Finite W R := by
    refine ⟨⟨Ξ.image b, eq_top_iff.2 fun f _ => ?_⟩⟩
    obtain ⟨u, hu, rfl⟩ := dec f
    refine Submodule.sum_mem _ fun ξ hξ => ?_
    rw [mul_comm]
    exact Submodule.smul_mem _ (⟨u ξ, hu ξ hξ⟩ : W) (Submodule.subset_span (by simpa using ⟨ξ, hξ, rfl⟩))
  have h1 : IsAlgebraic W g := (Algebra.IsIntegral.isIntegral g).isAlgebraic
  obtain ⟨r, hr, g', e⟩ := h1.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
  exact ⟨g', e ▸ r.2, e ▸ fun h => hr (Subtype.ext h)⟩

theorem bd_low {R : Type} [CommRing R] [IsDomain R] (j : R →+* Ψ) (hj : ∀ f, j f = 0 → f = 0)
    (hz : ∀ z, ∃ f g : R, g ≠ 0 ∧ z = j f / j g) (hD : ∀ a b, D (a * b) = D a * b + a * D b) (d : R → R)
    (hd : ∀ f, D (j f) = j (d f)) (W : Subring R) (hW : ∀ w ∈ W, d w ∈ W) {ι : Type} (Ξ : Finset ι)
    (b e : ι → R) (γ : R) (he : ∀ ξ, e ξ ∈ W) (hγ : γ ∈ W) (hb : ∀ ξ, d (b ξ) = e ξ * b ξ)
    (hb1 : ∀ ξ, ‖j (b ξ)‖ ≤ 1) {ε δ M : ℝ} (hδ0 : 0 < δ) (hM : 0 ≤ M) (hεδ : ε < δ)
    (hδ : ∀ ξ, δ ≤ ‖j (e ξ + γ)‖) (hε : ∀ w ∈ W, ‖j (d w)‖ ≤ ε * ‖j w‖)
    (dec : ∀ f, ∃ u : ι → R, (∀ ξ ∈ Ξ, u ξ ∈ W) ∧ f = ∑ ξ ∈ Ξ, b ξ * u ξ)
    (cmp : ∀ w : ι → R, (∀ ξ ∈ Ξ, w ξ ∈ W) → ∀ ξ ∈ Ξ, ‖j (w ξ)‖ ≤ M * ‖j (∑ ξ ∈ Ξ, b ξ * w ξ)‖) (z : Ψ) :
    δ * ‖z‖ ≤ M * ‖D z + j γ * z‖ := by
  obtain ⟨f, g, hg, rfl⟩ := hz z
  obtain ⟨g', hv, hv0⟩ := bd_den W Ξ b dec hg
  obtain ⟨u, hu, e1⟩ := dec (f * g')
  set v := g * g' with hvd
  have hg' : j g' ≠ 0 := fun h => hv0 (by rw [hvd, hj g' h, mul_zero])
  have hjv : j v ≠ 0 := fun h => hv0 (hj v h)
  have e2 : j f / j g = ∑ ξ ∈ Ξ, j (b ξ) * (j (u ξ) / j v) := by
    rw [← mul_div_mul_right _ _ hg', ← map_mul, ← map_mul, e1, map_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun ξ _ => by rw [map_mul, mul_div_assoc]
  rw [e2]
  have hq := fun ξ (hξ : ξ ∈ Ξ) => bd_quot hD (u := j (u ξ)) hjv (ε := ε) (by rw [hd]; exact hε _ (hu ξ hξ))
    (by rw [hd]; exact hε _ hv)
  set t : ι → Ψ := fun ξ => D (j (u ξ) / j v) + j (e ξ + γ) * (j (u ξ) / j v) with ht
  set w : ι → R := fun ξ => d (u ξ) * v - u ξ * d v + (e ξ + γ) * u ξ * v with hw
  have hwW : ∀ ξ ∈ Ξ, w ξ ∈ W := fun ξ hξ => add_mem (sub_mem (mul_mem (hW _ (hu ξ hξ)) hv)
    (mul_mem (hu ξ hξ) (hW _ hv))) (mul_mem (mul_mem (add_mem (he ξ) hγ) (hu ξ hξ)) hv)
  have htw : ∀ ξ ∈ Ξ, j (w ξ) = t ξ * j v ^ 2 := fun ξ hξ => by
    simp only [ht, hw, add_mul, (hq ξ hξ).1, hd, map_add, map_sub, map_mul]
    field_simp
  have e3 : D (∑ ξ ∈ Ξ, j (b ξ) * (j (u ξ) / j v)) + j γ * ∑ ξ ∈ Ξ, j (b ξ) * (j (u ξ) / j v) =
      ∑ ξ ∈ Ξ, j (b ξ) * t ξ := by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [ht, hD, hd, hb, map_mul, map_add]; ring
  rw [e3]
  have e4 : j (∑ ξ ∈ Ξ, b ξ * w ξ) = (∑ ξ ∈ Ξ, j (b ξ) * t ξ) * j v ^ 2 := by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ξ hξ => by rw [map_mul, htw ξ hξ, mul_assoc]
  have h5 : ∀ ξ ∈ Ξ, ‖t ξ‖ ≤ M * ‖∑ ξ ∈ Ξ, j (b ξ) * t ξ‖ := fun ξ hξ => by
    have := cmp w hwW ξ hξ
    rw [e4, htw ξ hξ, norm_mul, norm_mul, ← mul_assoc] at this
    exact le_of_mul_le_mul_right this (norm_pos_iff.2 (pow_ne_zero 2 hjv))
  rw [← le_div_iff₀' hδ0]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ξ hξ => ?_
  rw [le_div_iff₀' hδ0, norm_mul]
  refine le_trans ?_ ((bd_dom hεδ (hδ ξ) (hq ξ hξ).2).trans (h5 ξ hξ))
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hb1 ξ)) hδ0.le

end AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
