import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.GradedCover

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
noncomputable section
variable {K : Type} [Field K] {h R f : ℕ}

theorem k2_fib (hR : h + f = R + 1) (ψ : Fin h → Fin R → K) (hψ : LinearIndependent K ψ) (ρ0 : Fin f → Fin R → K)
    (T0 : Fin R → Fin R → K) (wa : Fin h → K) (hT : ∀ k r, ∑ l, T0 l r * ψ k l = wa k * ψ k r)
    (hF : ∀ φ : Fin R → K, (∀ k, ∑ r, φ r * ρ0 k r = 0) ↔ ∃ t : Fin h → K, ∀ r, φ r = ∑ k, t k * ψ k r) :
    ∃ (x : Fin h → Fin R → K) (k0 : Fin f),
      (∀ a, ∃ q : Fin f → K, ∀ r, ∑ l, T0 r l * x a l - wa a * x a r = ∑ j, q j * ρ0 j r) ∧
      (∀ s, ∃ (t : Fin h → K) (u : {k // k ≠ k0} → K), ∀ r,
        ∑ a, t a * x a r + ∑ k, u k * ρ0 k r = if r = s then 1 else 0) ∧
      ∃ u : {k // k ≠ k0} → K, ∀ r, ρ0 k0 r = ∑ k, u k * ρ0 k r := by
  choose x hx using fun a : Fin h => k2_ext hψ fun j => if j = a then 1 else 0
  have hρ : ∀ j k, ∑ r, ψ j r * ρ0 k r = 0 := fun j => (hF (ψ j)).mpr ⟨Pi.single j 1, fun r => by
    simp [Pi.single_apply]⟩
  have sw : ∀ {ι : Type} [Fintype ι] (j : Fin h) (t : ι → K) (y : ι → Fin R → K),
      ∑ r, ψ j r * ∑ a, t a * y a r = ∑ a, t a * ∑ r, ψ j r * y a r := fun j t y => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have ann : ∀ y : Fin R → K, (∀ j, ∑ r, ψ j r * y r = 0) → ∃ q : Fin f → K, ∀ r, y r = ∑ j, q j * ρ0 j r :=
    fun y hy => by
      have : y ∈ Submodule.span K (Set.range ρ0) := by
        rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
        intro φ hφ
        obtain ⟨t, ht⟩ := (hF fun r => φ fun j => if r = j then 1 else 0).mp fun k => by
          have h0 := (Submodule.mem_dualAnnihilator φ).mp hφ (ρ0 k) (Submodule.subset_span ⟨k, rfl⟩)
          rw [LinearMap.pi_apply_eq_sum_univ φ (ρ0 k)] at h0
          simpa only [smul_eq_mul, mul_comm] using h0
        rw [LinearMap.pi_apply_eq_sum_univ φ y]
        simp only [ht, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ => by
          simp only [mul_left_comm _ (t j), mul_comm (y _), ← Finset.mul_sum, hy, mul_zero]
      obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp this
      exact ⟨q, fun r => by rw [← hq]; simp⟩
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp fun hl : LinearIndependent K (Sum.elim x ρ0) => by
    have := hl.fintype_card_le_finrank
    simp at this
    omega
  have hg1 : ∀ r, ∑ a, g (Sum.inl a) * x a r + ∑ k, g (Sum.inr k) * ρ0 k r = 0 := fun r => by
    simpa [Fintype.sum_sum_type] using congrFun hg r
  have hg2 : ∀ a, g (Sum.inl a) = 0 := fun a => by
    have : ∑ r, ψ a r * (∑ a, g (Sum.inl a) * x a r + ∑ k, g (Sum.inr k) * ρ0 k r) = 0 := by simp [hg1]
    simpa only [mul_add, Finset.sum_add_distrib, sw, hx, hρ, mul_zero, Finset.sum_const_zero, add_zero, mul_ite,
      mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true] using this
  obtain ⟨k0, rfl⟩ : ∃ k, i = Sum.inr k := by
    cases i with
    | inl a => exact absurd (hg2 a) hi
    | inr k => exact ⟨k, rfl⟩
  have hk : ∀ r, ρ0 k0 r = ∑ k : {k // k ≠ k0}, (-(g (Sum.inr k0))⁻¹ * g (Sum.inr k)) * ρ0 k r := fun r => by
    have := hg1 r
    simp only [hg2, zero_mul, Finset.sum_const_zero, zero_add] at this
    rw [Fintype.sum_eq_add_sum_subtype_ne _ k0] at this
    simp only [mul_assoc, ← Finset.mul_sum]
    field_simp
    linear_combination this
  refine ⟨x, k0, fun a => ann _ fun j => ?_, fun s => ?_, _, hk⟩
  · have h1 : ∑ r, ψ j r * ∑ l, T0 r l * x a l = wa j * ∑ l, ψ j l * x a l := by
      simp only [Finset.mul_sum, ← mul_assoc, ← hT, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib, h1, mul_left_comm _ (wa a), ← Finset.mul_sum, hx]
    split_ifs with e
    · rw [e, sub_self]
    · simp
  · obtain ⟨q, hq⟩ := ann (fun r => (if r = s then 1 else 0) - ∑ a, ψ a s * x a r) fun j => by
      simp [mul_sub, Finset.sum_sub_distrib, sw, hx]
    refine ⟨fun a => ψ a s, fun k => q k + q k0 * (-(g (Sum.inr k0))⁻¹ * g (Sum.inr k)), fun r => ?_⟩
    have := hq r
    rw [Fintype.sum_eq_add_sum_subtype_ne _ k0, hk r] at this
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc (q k0), ← Finset.mul_sum]
    linear_combination -this

theorem k2_count [CharZero K] (N : Matrix (Fin h) (Fin h) K) (c : Fin h → Fin h → K) (hc : LinearIndependent K c)
    (w : Fin h → ℤ) (hN : ∀ k, N.mulVec (c k) = (w k : K) • c k) (z : ℤ) :
    Module.finrank K (Module.End.eigenspace (Matrix.toLin' N) (z : K)) =
      (Finset.univ.filter fun k => w k = z).card := by
  have h1 : Module.End.eigenspace (Matrix.toLin' N) (z : K) =
      Submodule.span K (Set.range (c ∘ (Subtype.val : {k // w k = z} → Fin h))) := by
    apply le_antisymm
    · intro y hy
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hy
      obtain ⟨μ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
        (hc.span_eq_top_of_card_eq_finrank' (by simp) ▸ Submodule.mem_top : y ∈ Submodule.span K (Set.range c))
      have h2 := Fintype.linearIndependent_iff.mp hc (fun k => μ k * ((w k : K) - z)) (by
        rw [← sub_eq_zero.mpr hy, Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mulVec_smul, hN]; module)
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases e : w k = z
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, e⟩, rfl⟩)
      · rw [(mul_eq_zero.mp (h2 k)).resolve_right (sub_ne_zero.mpr (by exact_mod_cast e)), zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply, Function.comp_apply, hN, k.2])
  rw [h1, finrank_span_eq_card (hc.comp _ Subtype.val_injective), Fintype.card_subtype]

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
