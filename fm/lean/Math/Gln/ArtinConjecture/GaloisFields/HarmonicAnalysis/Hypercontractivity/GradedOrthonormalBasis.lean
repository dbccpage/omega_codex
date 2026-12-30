import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.ProductBasisExpansion
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

lemma loc_facts {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (E : ℕ → Submodule ℂ (Y → ℂ)) (hE0 : E 0 = Submodule.span ℂ {1}) (d : ℕ) (e : Fin d → Y → ℂ)
    (j : Fin d → ℕ) (L : ℕ) (hmem : ∀ a, j a ≤ L ∧ e a ∈ E (j a))
    (hon : ∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0)
    (hspan : ∀ k ≤ L, E k = Submodule.span ℂ (e '' {a | j a ≤ k}))
    (hsum : ∀ k x, ∑ a ∈ Finset.univ.filter (j · = k), ‖e a x‖ ^ 2 = (Finset.univ.filter (j · = k)).card)
    (he : ∀ a, Measurable (e a)) :
    (∀ a x, ‖e a x‖ ≤ d) ∧ (∀ a, j a = 0 → ∀ x y, e a x = e a y) ∧ (∀ a, j a ≠ 0 → ∫ x, e a x ∂μ = 0) ∧
    (∀ k, Module.Finite ℂ (E k) → (Finset.univ.filter (j · = k)).card ≤ Module.finrank ℂ (E k)) := by
  have hb : ∀ a x, ‖e a x‖ ≤ d := fun a x => by
    have h1 : ‖e a x‖ ^ 2 ≤ ∑ b ∈ Finset.univ.filter (j · = j a), ‖e b x‖ ^ 2 :=
      Finset.single_le_sum (f := fun b => ‖e b x‖ ^ 2) (fun b _ => sq_nonneg _) (by simp)
    rw [hsum] at h1
    have h2 : ((Finset.univ.filter (j · = j a)).card : ℝ) ≤ d := by
      have := Finset.card_le_univ (Finset.univ.filter (j · = j a))
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    have hd : (1 : ℝ) ≤ d := by have := a.pos; exact_mod_cast this
    nlinarith [norm_nonneg (e a x)]
  have hint : ∀ a b, Integrable (fun x => e a x * conj (e b x)) μ := fun a b =>
    Integrable.of_bound ((he a).mul ((Complex.continuous_conj.measurable).comp (he b))).aestronglyMeasurable
      ((d : ℝ) * d) (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hb a x) (hb b x) (norm_nonneg _) (Nat.cast_nonneg _))
  refine ⟨hb, fun a ha x y => ?_, fun a ha => ?_, fun k hk => ?_⟩
  · have h := (hmem a).2
    rw [ha, hE0] at h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h
    rw [← ht]; rfl
  · have h1 : (1 : Y → ℂ) ∈ Submodule.span ℂ (e '' {b | j b ≤ 0}) := by
      rw [← hspan 0 (Nat.zero_le _), hE0]; exact Submodule.subset_span rfl
    obtain ⟨γ, hγ, h1e⟩ := span_coeffs e (fun b => j b ≤ 0) h1
    have hγa : γ a = 0 := by
      by_contra h; exact ha (Nat.le_zero.1 (hγ a h))
    have e1 : ∀ x, e a x = e a x * conj (∑ b, γ b * e b x) := fun x => by
      have : ∑ b, γ b * e b x = 1 := by
        have := congrFun h1e x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at this
        exact this.symm
      rw [this, map_one, mul_one]
    calc ∫ x, e a x ∂μ = ∫ x, e a x * conj (∑ b, γ b * e b x) ∂μ := by congr 1; funext x; exact e1 x
      _ = ∫ x, ∑ b, conj (γ b) * (e a x * conj (e b x)) ∂μ := by
          congr 1; funext x; rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_mul]; ring
      _ = ∑ b, conj (γ b) * (if a = b then 1 else 0) := by
          rw [integral_finset_sum _ fun b _ => (hint a b).const_mul _]
          simp only [integral_const_mul, hon]
      _ = 0 := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hγa, map_zero]
  · let ι := {a : Fin d // j a = k}
    let v : ι → E k := fun a => ⟨e a.1, by have := (hmem a.1).2; rwa [a.2] at this⟩
    have hli : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i0
      have hg' : ∀ x, ∑ i, g i * e i.1 x = 0 := fun x => by
        have := congrArg (fun u : E k => (u : Y → ℂ) x) hg
        simpa [v, Submodule.coe_sum, Finset.sum_apply] using this
      have hI : ∫ x, (∑ i, g i * e i.1 x) * conj (e i0.1 x) ∂μ = g i0 := by
        have e2 : ∀ x, (∑ i, g i * e i.1 x) * conj (e i0.1 x) = ∑ i, g i * (e i.1 x * conj (e i0.1 x)) :=
          fun x => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; ring
        simp only [e2]
        rw [integral_finset_sum _ fun i _ => (hint i.1 i0.1).const_mul _]
        simp only [integral_const_mul, hon]
        have : ∀ i : ι, (if i.1 = i0.1 then (1 : ℂ) else 0) = if i = i0 then 1 else 0 := fun i => by
          by_cases h : i = i0
          · subst h; simp
          · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'))]
        simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← hI]; simp [hg']
    have := hli.fintype_card_le_finrank
    simpa [ι, Fintype.card_subtype] using this
end ArtinGaloisProofs.FourthMomentBound
