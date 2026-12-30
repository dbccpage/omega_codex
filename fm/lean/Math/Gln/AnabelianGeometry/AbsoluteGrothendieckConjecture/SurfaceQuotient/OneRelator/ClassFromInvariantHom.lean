import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.FiniteLevelClasses

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem on_level {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] (R V : Subgroup Φ)
    [V.Normal] (hR : R.Normal) (hRV : R ≤ V) (hVo : IsOpen (V : Set Φ)) [Finite (Φ ⧸ V)]
    (γ β₀ : Φ → ZMod p) (hadd : ∀ r ∈ R, ∀ r' ∈ R, γ (r * r') = γ r + γ r')
    (hinv : ∀ v ∈ V, ∀ r ∈ R, γ (v * r * v⁻¹) = γ r)
    (hfix : ∀ g : Φ, ∃ η : Φ → ZMod p, ContinuousOn η V ∧ (∀ a ∈ V, ∀ b ∈ V, η (a * b) = η a + η b) ∧
      ∀ r ∈ R, η r = γ (g * r * g⁻¹) - γ r)
    (haug : ∀ r ∈ R, ∑ᶠ q : Φ ⧸ V, γ ((Quotient.out q)⁻¹ * r * Quotient.out q) = β₀ r) :
    HasPoincareDualityClassAtLevel p R β₀ V := by
  have := Fintype.ofFinite (Φ ⧸ V)
  obtain ⟨β, hβ⟩ : ∃ β : Φ → QuotientGroupAlgebra p V, ∀ (r : Φ) (q : Φ ⧸ V),
      (β r).coeff q = γ ((Quotient.out q)⁻¹ * r * Quotient.out q) :=
    ⟨fun r => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm
      fun q => γ ((Quotient.out q)⁻¹ * r * Quotient.out q)), fun _ _ => rfl⟩
  have hrep : ∀ (r : Φ), r ∈ R → ∀ (q : Φ ⧸ V) (a : Φ), (a : Φ ⧸ V) = q →
      (β r).coeff q = γ (a⁻¹ * r * a) := by
    intro r hr q a ha
    have hv : a⁻¹ * Quotient.out q ∈ V := QuotientGroup.eq.1 (ha.trans (QuotientGroup.out_eq' q).symm)
    rw [hβ, ← hinv _ hv _ (on_conj_mem hR (Quotient.out q) hr)]
    congr 1
    group
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · intro r hr r' hr'
    rw [← MonoidAlgebra.coeff_inj]
    ext q
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hβ, hβ, hβ,
      ← hadd _ (on_conj_mem hR _ hr) _ (on_conj_mem hR _ hr')]
    congr 1
    group
  · intro g r hr
    rw [← MonoidAlgebra.coeff_inj]
    ext q
    rw [bar, MonoidAlgebra.coeff_single_mul_apply, one_mul, hβ,
      hrep r hr _ (g⁻¹ * Quotient.out q)
        (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq'])]
    congr 1
    group
  · intro r hr
    rw [on_aug_sum, ← haug r hr, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun q _ => hβ r q
  · intro g
    obtain ⟨η, hc, ha, he⟩ := hfix g
    refine ⟨inducedCrossedHom₂ p V η, on_crossed p V hVo hc ha, fun r hr => ?_⟩
    rw [mul_sub, mul_one, eq_sub_iff_add_eq, ← MonoidAlgebra.coeff_inj]
    ext q
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, c_coeff, transversalCocycle_of_mem V (hRV hr),
      he _ (on_conj_mem hR _ hr), hβ, sub_add_cancel, bar, MonoidAlgebra.coeff_mul_single_apply, mul_one,
      hrep r hr _ (Quotient.out q * g⁻¹)
        (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq'])]
    congr 1
    group

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
