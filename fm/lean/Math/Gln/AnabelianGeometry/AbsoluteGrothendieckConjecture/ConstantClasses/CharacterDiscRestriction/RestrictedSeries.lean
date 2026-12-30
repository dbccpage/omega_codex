import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.CharacterDiscRestriction.GeometricDecay
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.CharacterDiscRestriction.ConvergentSums

namespace AbsoluteGrothendieck.ConstantClassPlane.Ona
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
open Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem finite_multiIndexTotalDegree_le (k : ℕ) : {I : Fin h →₀ ℕ | multiIndexTotalDegree I ≤ k}.Finite := Finsupp.finite_of_degree_le k

theorem exists_radius_isRestricted_mem_levelRing (D : PB p h) (n : ℕ) (j : MvPowerSeries (Fin h) ℂ_[p] →+* IteratedPowerSeries D.K)
    (hC : ∀ a, j (MvPowerSeries.C a) = kC (D.io a))
    (hX : ∀ i, j (MvPowerSeries.X i) = D.br (Pi.single i 1) - 1)
    (hD : ∀ (k : ℕ) f, (∀ I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I f = 0) → Deg k (j f)) :
    ∃ r ∈ admissibleNormRadii ℂ_[p] p, 0 < r ∧ ∀ f, MvPowerSeries.IsRestricted (fun _ => r) f →
      D.A n D.F (j f) ∧ ((∀ I, ‖MvPowerSeries.coeff I f‖ ≤ 1) → D.gn n (j f) ≤ 1) := by
  obtain ⟨r, hr, hr0, C, hb⟩ := exists_levelNorm_monomial_le_geometric D n
  refine ⟨r, hr, hr0, fun f hf => ?_⟩
  let u : (Fin h →₀ ℕ) → IteratedPowerSeries D.K := fun I => j (MvPowerSeries.monomial I (MvPowerSeries.coeff I f))
  have hm : ∀ I : Fin h →₀ ℕ, ∏ i, (D.br (Pi.single i 1) - 1) ^ I i ∈ levelUnitBall D n :=
    fun I => prod_mem fun _ _ => pow_mem (groupLike_sub_one_mem_levelUnitBall D n _) _
  have hu : ∀ I, u I = kC (D.io (MvPowerSeries.coeff I f)) * ∏ i, (D.br (Pi.single i 1) - 1) ^ I i := by
    intro I
    simp only [u]
    rw [MvPowerSeries.monomial_eq', Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, hC, map_prod]
    simp only [map_pow, hX]
  have hA : ∀ I, D.A n D.F (u I) := fun I => by
    have h1 := D.levelComponent_planeConst (n := n) (D.io_mem_field (MvPowerSeries.coeff I f))
    rw [hu]; exact D.lp_A_mul le_rfl (D.A_T2 n h1.1 h1.2) (hm I).1
  have hg : ∀ I, D.gn n (u I) =
      ‖MvPowerSeries.coeff I f‖ * D.gn n (∏ i, (D.br (Pi.single i 1) - 1) ^ I i) := fun I => by
    rw [hu, gn_kC_mul D _ (levelRing_top_of_mem_levelUnitBall D (hm I)), D.io_norm]
  have hε : Tendsto (fun I => D.gn n (u I)) cofinite (𝓝 0) := by
    have h1 := Tendsto.const_mul C hf
    rw [mul_zero] at h1
    refine squeeze_zero (fun I => D.componentNorm_nonneg n _) (fun I => ?_) h1
    rw [hg, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb I) (norm_nonneg _)
  have hs : ∀ a b, HasSum (fun I => co (u I) a b) (co (j f) a b) := by
    intro a b
    have h1 := hD (a + b) (f - ∑ I ∈ (finite_multiIndexTotalDegree_le (h := h) (a + b)).toFinset,
        MvPowerSeries.monomial I (MvPowerSeries.coeff I f)) (fun J hJ => by
      rw [map_sub, map_sum, Finset.sum_eq_single J, MvPowerSeries.coeff_monomial_same, sub_self]
      · intro I _ hI; exact MvPowerSeries.coeff_monomial_ne hI.symm _
      · intro hn; exact (hn ((Set.Finite.mem_toFinset _).2 hJ)).elim) a b le_rfl
    rw [map_sub, map_sum, D.lp_co_sub, D.lp_co_sum, sub_eq_zero] at h1
    rw [h1]
    refine hasSum_sum_of_ne_finset_zero fun I hI => hD (a + b) _ (fun J hJ => ?_) a b le_rfl
    refine MvPowerSeries.coeff_monomial_ne (fun e => hI ((Set.Finite.mem_toFinset _).2 ?_)) _
    rw [← e]; exact hJ
  obtain ⟨h1, h2⟩ := mem_levelRing_and_levelNorm_le_of_hasSum D u (j f) hA hε hs
  refine ⟨h1, fun h3 => h2 1 zero_le_one fun I => ?_⟩
  rw [hg]; exact mul_le_one₀ (h3 I) (D.componentNorm_nonneg n _) (hm I).2

theorem isRestricted_of_norm_coeff_le_one {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : ∀ I, ‖MvPowerSeries.coeff I f‖ ≤ 1) : MvPowerSeries.IsRestricted (fun _ => r) f := by
  have e : ∀ I : Fin h →₀ ℕ, (I.prod fun _ k => r ^ k) = r ^ multiIndexTotalDegree I :=
    fun I => Finset.prod_pow_eq_pow_sum _ _ _
  have ht : Tendsto (fun I : Fin h →₀ ℕ => multiIndexTotalDegree I) cofinite atTop :=
    tendsto_atTop.2 fun N => Filter.eventually_cofinite.2 ((finite_multiIndexTotalDegree_le N).subset fun I hI => (not_le.1 hI).le)
  refine squeeze_zero (fun I => ?_) (fun I => ?_) ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp ht)
  · rw [e]; positivity
  · rw [e]; exact mul_le_of_le_one_left (by positivity) (hf I)

end
end AbsoluteGrothendieck.ConstantClassPlane.Ona
