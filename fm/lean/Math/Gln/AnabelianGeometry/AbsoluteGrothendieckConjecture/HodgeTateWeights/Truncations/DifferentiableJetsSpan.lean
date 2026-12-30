import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.VanishingOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizRule

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.W71.Sn MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def jetCoefficients (h R k : ℕ) : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe h k → ℂ_[p]) where
  toFun v ri := coeff ri.2.1 (v ri.1)
  map_add' v w := by funext ri; simp
  map_smul' a v := by funext ri; simp

theorem jetCoefficients_jet {h R k : ℕ} (v : Fin R → padicComplexPowerSeries p h) : jetCoefficients h R k v = jetCoeffsAt 0 k v := by
  funext ri
  simp only [jetCoefficients, LinearMap.coe_mk, AddHom.coe_mk, jetCoeffsAt, taylorCoeffAt_zero_eq_coeff]

theorem jetCoefficients_le {h R k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (v : Fin R → padicComplexPowerSeries p h)
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) : ‖jetCoefficients h R k v‖ ≤ vectorGaussNorm r v / r ^ k := by
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (vectorGaussNorm_nonneg₂ _) (pow_pos hr0 _).le)).2 fun ri => ?_
  have h1 := norm_taylorCoeffAt_le hr0 (z := (0 : Fin h → ℂ_[p])) (fun i => by simp [hr0.le]) (hv ri.1) ri.2.1
  rw [taylorCoeffAt_zero_eq_coeff] at h1
  have h2 : r ^ k ≤ r ^ multiIndexTotalDegree ri.2.1 := pow_le_pow_of_le_one hr0.le hr1.le (mem_multiIndicesDegreeLe_iff.1 ri.2.2)
  have h3 := polyradiusGaussNorm_le_vectorGaussNorm₂ (r := r) v ri.1
  have h4 : 0 ≤ polyradiusGaussNorm (fun _ : Fin h => r) (v ri.1) := polyradiusGaussNorm_const_radius_nonneg _ _
  calc ‖jetCoefficients h R k v ri‖ = ‖coeff ri.2.1 (v ri.1)‖ := rfl
    _ ≤ polyradiusGaussNorm (fun _ => r) (v ri.1) / r ^ multiIndexTotalDegree ri.2.1 := h1
    _ ≤ vectorGaussNorm r v / r ^ k := div_le_div₀ (h4.trans h3) h3 (pow_pos hr0 _) h2

theorem exists_finite_differentiable_family_spanning_jets {h R : ℕ} (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (D : (Fin R → padicComplexPowerSeries p h) → Prop)
    (hD : ∀ u, D u → ∀ i, u i ∈ tateAlgebraEqualRadius ℂ_[p] h r)
    (hpin : ∀ v : Fin R → padicComplexPowerSeries p h, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) → ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (a : Fin m → ℂ_[p]) (u : Fin m → Fin R → padicComplexPowerSeries p h), (∀ l, D (u l)) ∧
        vectorGaussNorm r (fun i => v i - ∑ l, C (a l) * u l i) < ε) :
    ∃ (N : ℕ) (M : Fin N → Fin R → padicComplexPowerSeries p h), (∀ l, D (M l)) ∧
      ∀ v : Fin R → padicComplexPowerSeries p h, ∃ μ : Fin N → ℂ_[p], ∀ i, mvSeriesVanishesToOrder k (v i - ∑ l, C (μ l) * M l i) := by
  classical
  set cj := jetCoefficients (p := p) h R k with hcj
  set S : Set (Fin R × multiIndexDegLe h k → ℂ_[p]) := {y | ∃ u, D u ∧ cj u = y}
  have hall : ∀ y, y ∈ Submodule.span ℂ_[p] S := by
    intro y
    have hcl : IsClosed (Submodule.span ℂ_[p] S : Set (Fin R × multiIndexDegLe h k → ℂ_[p])) :=
      Submodule.closed_of_finiteDimensional _
    refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    set P := jetPolynomial (0 : Fin h → ℂ_[p]) y
    have hP : ∀ i, P i ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun i => a_poly_mem r _ y i
    have hPy : cj P = y := by
      rw [jetCoefficients_jet]
      exact a_jet_poly hr0 hr1 (fun i => by simp [hr0.le]) y
    obtain ⟨m, a, u, hu, hlt⟩ := hpin P hP (ε * r ^ k) (mul_pos hε (pow_pos hr0 _))
    refine ⟨∑ l, a l • cj (u l), Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u l, hu l, rfl⟩), ?_⟩
    have hmem : ∀ i, P i - ∑ l, C (a l) * u l i ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun i =>
      Subring.sub_mem _ (hP i) (Subring.sum_mem _ fun l _ =>
        Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (hD _ (hu l) i))
    have e : cj (fun i => P i - ∑ l, C (a l) * u l i) = y - ∑ l, a l • cj (u l) := by
      rw [← hPy]
      funext ri
      simp only [hcj, jetCoefficients, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_sub, map_sum, coeff_C_mul]
    rw [dist_eq_norm, ← e]
    refine lt_of_le_of_lt (jetCoefficients_le hr0 hr1 _ hmem) ?_
    rw [div_lt_iff₀ (pow_pos hr0 _)]
    exact hlt
  obtain ⟨b, hbS, hbsp, hbli⟩ := exists_linearIndependent ℂ_[p] S
  have : Finite b := hbli.finite
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  have hch : ∀ t : Fin N, ∃ u, D u ∧ cj u = (e.symm t : Fin R × multiIndexDegLe h k → ℂ_[p]) :=
    fun t => hbS (e.symm t).2
  choose M hMD hMc using hch
  refine ⟨N, M, hMD, fun v => ?_⟩
  have hv : cj v ∈ Submodule.span ℂ_[p] (Set.range fun t => cj (M t)) := by
    have hr : Set.range (fun t => cj (M t)) = b := by
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        show cj (M t) ∈ b
        rw [hMc t]
        exact (e.symm t).2
      · intro hy
        refine ⟨e ⟨y, hy⟩, ?_⟩
        show cj (M (e ⟨y, hy⟩)) = y
        rw [hMc, e.symm_apply_apply]
    rw [hr, hbsp]
    exact hall _
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hv
  refine ⟨μ, fun i I hI => ?_⟩
  have h1 := congrFun hμ (i, ⟨I, mem_multiIndicesDegreeLe_iff.2 hI⟩)
  simp only [hcj, jetCoefficients, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
  rw [map_sub, map_sum, ← h1, sub_eq_zero]
  simp only [coeff_C_mul]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Js
