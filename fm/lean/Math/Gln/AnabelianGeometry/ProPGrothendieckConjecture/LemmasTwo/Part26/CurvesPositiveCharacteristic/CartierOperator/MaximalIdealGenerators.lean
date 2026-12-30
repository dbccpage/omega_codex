import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.ComponentAtMovingPoint

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open MvPowerSeries
section
variable {k : Type} [Field k] {g : ℕ}
theorem mem_maximalIdeal_iff_constantCoeff {f : MvPowerSeries (Fin g) k} : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k) ↔ constantCoeff f = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
theorem maximalIdeal_eq_span_X₂ : IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k) = Ideal.span (Set.range X) := by
  refine le_antisymm ?_ (Ideal.span_le.2 ?_)
  · have key : ∀ (s : Finset (Fin g)) (f : MvPowerSeries (Fin g) k), (∀ e : Fin g →₀ ℕ, (∀ i ∈ s, e i = 0) → coeff e f = 0) →
        f ∈ Ideal.span (Set.range (X : Fin g → MvPowerSeries (Fin g) k)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro f h
        have : f = 0 := by
          ext e
          simpa using h e (by simp)
        rw [this]
        exact zero_mem _
      | insert i s _ ih =>
        intro f h
        let f1 : MvPowerSeries (Fin g) k := fun e => if e i = 0 then coeff e f else 0
        have c1 : ∀ e, coeff e f1 = if e i = 0 then coeff e f else 0 := fun e => rfl
        obtain ⟨q, hq⟩ : X i ∣ f - f1 := X_dvd_iff.2 fun e he => by rw [map_sub, c1, if_pos he, sub_self]
        have m1 : f1 ∈ Ideal.span (Set.range (X : Fin g → MvPowerSeries (Fin g) k)) := ih f1 fun e he => by
          rw [c1]
          split_ifs with h0
          · exact h e fun j hj => by
              rcases Finset.mem_insert.1 hj with rfl | hj
              exacts [h0, he j hj]
          · rfl
        have : f = X i * q + f1 := by rw [← hq]; ring
        rw [this]
        exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)) m1
    intro f hf
    exact key Finset.univ f fun e he => by
      have : e = 0 := Finsupp.ext fun i => he i (Finset.mem_univ i)
      rw [this, coeff_zero_eq_constantCoeff_apply]
      exact mem_maximalIdeal_iff_constantCoeff.1 hf
  · rintro _ ⟨i, rfl⟩
    exact mem_maximalIdeal_iff_constantCoeff.2 (constantCoeff_X i)
theorem exists_finset_span_mod_maximalIdeal_pow (n : ℕ) : ∃ s : Finset (MvPowerSeries (Fin g) k), ∀ f, ∃ w ∈ Submodule.span k (s : Set (MvPowerSeries (Fin g) k)),
    f - w ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k) ^ n := by
  classical
  induction n with
  | zero => exact ⟨∅, fun f => ⟨0, zero_mem _, by simp⟩⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance (IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k) ^ n)
    refine ⟨s ∪ t, fun f => ?_⟩
    obtain ⟨w, hw, hf⟩ := hs f
    rw [← ht] at hf
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hf
    refine ⟨w + ∑ y ∈ t, constantCoeff (c y) • y, add_mem (Submodule.span_mono (by simp) hw)
      (sum_mem fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span (by simp [hy]))), ?_⟩
    have : f - (w + ∑ y ∈ t, constantCoeff (c y) • y) = ∑ y ∈ t, (c y - C (constantCoeff (c y))) * y := by
      rw [← sub_sub, ← hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_eq_mul, sub_mul, smul_eq_C_mul]
    rw [this, pow_succ']
    exact sum_mem fun y hy => Ideal.mul_mem_mul (mem_maximalIdeal_iff_constantCoeff.2 (by simp)) (ht ▸ Ideal.subset_span hy)
theorem finite_quotient_of_maximalIdeal_pow_le (n : ℕ) {A : Ideal (MvPowerSeries (Fin g) k)} (h : IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k) ^ n ≤ A) :
    Module.Finite k (MvPowerSeries (Fin g) k ⧸ A) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_span_mod_maximalIdeal_pow (k := k) (g := g) n
  refine ⟨⟨s.image (Ideal.Quotient.mk A), top_le_iff.1 fun y _ => ?_⟩⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨w, hw, hf⟩ := hs f
  have e : Ideal.Quotient.mk A f = (Ideal.Quotient.mkₐ k A).toLinearMap w := Ideal.Quotient.eq.2 (h hf)
  have := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k A).toLinearMap) hw
  rw [Submodule.map_span] at this
  rw [e, Finset.coe_image]
  exact this
theorem eq_top_of_constantCoeff_surjective_via_nakayama {B : Type} [Fintype B] [DecidableEq B] (M : Submodule (MvPowerSeries (Fin g) k) (B → MvPowerSeries (Fin g) k))
    (h : ∀ w : B → k, ∃ x ∈ M, ∀ b, constantCoeff (x b) = w b) : M = ⊤ := by
  have mt : ∀ y : B → MvPowerSeries (Fin g) k, (∀ b, constantCoeff (y b) = 0) →
      y ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k) • (⊤ : Submodule (MvPowerSeries (Fin g) k) (B → MvPowerSeries (Fin g) k)) := fun y hy => by
    rw [pi_eq_sum_univ y]
    exact sum_mem fun b _ => Submodule.smul_mem_smul (mem_maximalIdeal_iff_constantCoeff.2 (hy b)) trivial
  refine top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson _) fun y _ => ?_)
  obtain ⟨x, hx, e⟩ := h fun b => constantCoeff (y b)
  have : y = x + (y - x) := by abel
  rw [this]
  exact Submodule.add_mem_sup hx (mt _ fun b => by simp [e])
end
theorem exists_sub_smul_mem_of_sup_span_eq_top {A B : Type} [CommRing A] [Fintype B] [DecidableEq B] (M : Submodule A (B → A)) (e : B → A) (h : M ⊔ Submodule.span A {e} = ⊤) :
    ∃ ρ : B → A, ∀ w : B → A, w - (∑ b, ρ b * w b) • e ∈ M := by
  have : ∀ b, ∃ r : A, (Pi.single b 1 : B → A) - r • e ∈ M := fun b => by
    obtain ⟨y, hy, z, hz, e1⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : (Pi.single b 1 : B → A) ∈ M ⊔ Submodule.span A {e})
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨r, by rw [← e1, add_sub_cancel_right]; exact hy⟩
  choose ρ hρ using this
  refine ⟨ρ, fun w => ?_⟩
  have : w - (∑ b, ρ b * w b) • e = ∑ b, w b • ((Pi.single b 1 : B → A) - ρ b • e) := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]
    congr 1
    · ext c
      simp [Finset.sum_apply, Pi.single_apply]
    · exact Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  rw [this]
  exact sum_mem fun b _ => M.smul_mem _ (hρ b)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
