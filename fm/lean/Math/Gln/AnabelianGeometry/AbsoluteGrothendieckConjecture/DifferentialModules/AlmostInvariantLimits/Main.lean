import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantLimits.LimitsOfQuotients

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

theorem inv1_main (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] (μ0 : ℝ) (m k r : ℕ) (hSb : OneVariableSubstitution CC m) : almostInvariantAreLow p CC μ0 m k r := by
  intro S W H ε e a n1 _ hε hε1 ha hIP z hz hn κ f hκ hf hτ
  obtain ⟨n, za, ok⟩ := z
  obtain rfl : za = fin a := funext hz
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hT : ∀ j, ¬ dead (fin a) j := fun j ⟨i, _, h⟩ => ENat.coe_ne_top (a i) h
  refine ⟨hn, fun i => Or.inl rfl, ?_, ?_⟩
  · rw [norm_smul, norm_inv, W.j_norm, ← div_eq_inv_mul]
    exact div_le_one_of_le₀ hf (norm_nonneg _)
  · refine inv1_core hSb S (Fact.out : p.Prime).pos hε hε1 ha hIP t hT (W.pl ⟨n1 + t, fin a, ok⟩) _
      (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
      (fun j => Subfield.subset_closure (Or.inr ⟨j, hT j, by simp only [Nat.add_sub_cancel_left]⟩))
      (W.τ _) (W.τ_norm _) (fun σ y hy => (W.τ_ev _ σ y hy).2) hκ ?_ (by rwa [W.j_norm]) fun σ hσ => ?_
    · rw [← W.j_range]
      exact ⟨f, rfl⟩
    · rw [← W.j_τ, ← map_sub, W.j_norm]
      exact hτ σ hσ

end
end AbsoluteGrothendieck.DifferentialModuleFamily
