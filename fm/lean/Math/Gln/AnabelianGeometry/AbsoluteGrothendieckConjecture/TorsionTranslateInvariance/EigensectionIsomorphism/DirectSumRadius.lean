import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.ExponentialIndependence

namespace AbsoluteGrothendieck.W72.Iso
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h h' : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} {β0 : (Fin h' → ℤ_[p]) → CC} {k : ℕ} {r : ℝ}
  {n : ℕ} {ζ : Fin n → Fin h → ℤ_[p]}

theorem exists_exp_expansion_cong_zero (hL : Lin io β) (hr : 0 < r) (hconv : ∀ y : CC, r * ‖y‖ < expConvergenceRadius p → Conv r (es y))
    (hS : Sys β r ζ) (hlg : ∀ a, r * ‖β a‖ < expConvergenceRadius p → Cong k a 0)
    (φ : (Fin h' → ℤ_[p]) → Fin h → ℤ_[p]) (hφ : ∀ a, β0 a = β (φ a)) (hφ0 : ∀ a, Cong k (φ a) 0)
    {q : PowerSeries CC} (hq : IsHolomorphicOverRadius β0 r q) :
    ∃ H : Fin n → PowerSeries CC, (∀ j, Conv r (H j)) ∧ q = ∑ j, es (β (ζ j)) * H j ∧
      ∀ j, H j ≠ 0 → Cong k (ζ j) 0 := by
  obtain ⟨T, G, hR⟩ := hq
  obtain ⟨T', G', hR', hsupp, -⟩ := exists_rep_reindex_constantCoeff hr.le hR φ hφ
  obtain ⟨H, hH, hq, hHs⟩ := exists_exp_expansion_near hr hconv hS.1 hR'
  refine ⟨H, hH, hq, fun j hj => ?_⟩
  obtain ⟨b, hb, hb'⟩ := hHs j hj
  obtain ⟨a, -, rfl⟩ := hsupp b hb
  have h1 : Cong k (φ a - ζ j) 0 := hlg _ (by rwa [lin_map_sub₂ hL])
  have h2 := cong_zero_sub (hφ0 a) h1
  simpa using h2

theorem exp_expansion_unique_of_holR (hL : Lin io β) (hr : 0 < r) (hconv : ∀ y : CC, r * ‖y‖ < expConvergenceRadius p → Conv r (es y))
    (hF : ∀ (n : ℕ) (y : Fin n → CC) (g : Fin n → PowerSeries CC), (∀ i, Conv r (g i)) →
      (∀ i j, i ≠ j → expConvergenceRadius p < r * ‖y i - y j‖) → ∑ i, es (y i) * g i = 0 → g = 0)
    (hS : Sys β r ζ) (hlg : ∀ a, r * ‖β a‖ < expConvergenceRadius p → Cong k a 0)
    (φ : (Fin h' → ℤ_[p]) → Fin h → ℤ_[p]) (hφ : ∀ a, β0 a = β (φ a)) (hφ0 : ∀ a, Cong k (φ a) 0)
    {ι : Type*} [Fintype ι] (ξ : ι → Fin h → ℤ_[p]) (hξ : ∀ i i', Cong k (ξ i) (ξ i') → i = i')
    (g g' : ι → PowerSeries CC) (hg : ∀ i, IsHolomorphicOverRadius β0 r (g i)) (hg' : ∀ i, IsHolomorphicOverRadius β0 r (g' i))
    (he : ∑ i, es (β (ξ i)) * g i = ∑ i, es (β (ξ i)) * g' i) : g = g' := by
  classical
  choose H hH hgH hHs using fun i => exists_exp_expansion_cong_zero hL hr hconv hS hlg φ hφ hφ0 (hg i)
  choose H' hH' hgH' hHs' using fun i => exists_exp_expansion_cong_zero hL hr hconv hS hlg φ hφ hφ0 (hg' i)
  have z0 : ∀ i j, ¬ Cong k (ζ j) 0 → H i j = 0 ∧ H' i j = 0 := fun i j hj =>
    ⟨by by_contra hh; exact hj (hHs i j hh), by by_contra hh; exact hj (hHs' i j hh)⟩
  have e1 : ∀ i, ∑ j : {j // Cong k (ζ j) 0}, es (β (ξ i) + β (ζ j.1)) * (H i j.1 - H' i j.1) =
      es (β (ξ i)) * g i - es (β (ξ i)) * g' i := by
    intro i
    rw [hgH i, hgH' i, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Fintype.sum_subtype_add_sum_subtype (fun j => Cong k (ζ j) 0)]
    have z : ∑ j : {j // ¬ Cong k (ζ j) 0}, es (β (ξ i)) * (es (β (ζ j.1)) * H i j.1 -
        es (β (ζ j.1)) * H' i j.1) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [(z0 i j.1 j.2).1, (z0 i j.1 j.2).2]; simp
    rw [z, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [expSeries_add₅]; ring
  have hD : (fun x : ι × {j // Cong k (ζ j) 0} => H x.1 x.2.1 - H' x.1 x.2.1) = 0 := by
    refine exp_independent_of_separated hF (fun x => β (ξ x.1) + β (ζ x.2.1)) _
      (fun x => conv_sub hr.le (hH _ _) (hH' _ _)) ?_ ?_
    · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
      by_cases hii : i = i'
      · subst hii
        have hjj : (j : Fin n) ≠ j' := fun hh => hne (by rw [Subtype.ext hh])
        have := hS.2 _ _ hjj
        simp only
        rwa [add_sub_add_left_eq_sub]
      · have e : β (ξ i) + β (ζ j.1) - (β (ξ i') + β (ζ j'.1)) =
            β (ξ i + ζ j.1 - (ξ i' + ζ j'.1)) := by
          rw [lin_map_sub₂ hL, lin_map_add₂ hL, lin_map_add₂ hL]
        simp only
        rw [e]
        have hnc : ¬ Cong k (ξ i + ζ j.1 - (ξ i' + ζ j'.1)) 0 := by
          intro hc
          refine hii (hξ _ _ fun m => ?_)
          have := dvd_add (dvd_sub (hc m) (j.2 m)) (j'.2 m)
          convert this using 1
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, sub_zero]
          ring
        have h1 : ¬ r * ‖β (ξ i + ζ j.1 - (ξ i' + ζ j'.1))‖ < expConvergenceRadius p := fun hh => hnc (hlg _ hh)
        exact lt_of_le_of_ne (not_lt.1 h1) (mul_norm_ne_expConvergenceRadius hL hr hS _).symm
    · rw [Fintype.sum_prod_type]
      simp only
      rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_sub_distrib, he, sub_self]
  funext i
  rw [hgH i, hgH' i]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : Cong k (ζ j) 0
  · have := congrFun hD (i, ⟨j, hj⟩)
    simp only [Pi.zero_apply] at this
    rw [sub_eq_zero.1 this]
  · rw [(z0 i j hj).1, (z0 i j hj).2]

end
end AbsoluteGrothendieck.W72.Iso
