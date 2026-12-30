import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.DiscSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Twist

namespace AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hasSenDerivAt_sum_mul {I K A : Type} [Fintype I] [Fintype K] [Fintype A] {H H' H2 : Subgroup (baseGaloisGroup p)}
    (hH2 : IsOpen (H2 : Set (baseGaloisGroup p))) (hle : H2 ≤ H')
    {V : baseGaloisGroup p → I → I → ℂ_[p]} {W : baseGaloisGroup p → K → K → ℂ_[p]} {v w : A → I → ℂ_[p]}
    (hd : ∀ b, hasSenDerivAt p H V (v b) (w b)) {y : K → ℂ_[p]} (m : K → A → ℂ_[p] → ℂ_[p]) (D : K → A → ℂ_[p])
    (π : K → A → I) (hm : ∀ k b, HasDerivAt (m k b) (D k b) 1) (hy : ∀ k, y k = ∑ b, m k b 1 * v b (π k b))
    (hρ : ∀ σ ∈ H2, ∀ k, semilinearMatrixAction p W σ y k = ∑ b, m k b (cyclotomicCharCp p σ) * semilinearMatrixAction p V σ (v b) (π k b)) :
    hasSenDerivAt p H' W y fun k => ∑ b, (m k b 1 * w b (π k b) + D k b * v b (π k b)) := by
  choose Hv hHvo hHvH hfix hT using fun b => (hd b).2
  have hmem : ∀ σ, σ ∈ H2 ⊓ ⨅ b, Hv b → σ ∈ H2 ∧ ∀ b, σ ∈ Hv b := fun σ hσ =>
    ⟨hσ.1, Subgroup.mem_iInf.1 hσ.2⟩
  refine ⟨tendsto_zero_cofinite_of_finite_index p _, H2 ⊓ ⨅ b, Hv b, ?_, inf_le_left.trans hle, fun σ hσ h1 => ?_, ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hH2.inter (isOpen_iInter_of_finite hHvo)
  · have hc : cyclotomicCharCp p σ = 1 := by simp [cyclotomicCharCp, h1]
    funext k
    rw [hρ σ (hmem σ hσ).1, hy, hc]
    exact Finset.sum_congr rfl fun b _ => by rw [hfix b σ ((hmem σ hσ).2 b) h1]
  · set l := 𝓝[{σ | σ ∈ H2 ⊓ ⨅ b, Hv b ∧ inertiaCyclotomicChar p σ ≠ 1}] (1 : baseGaloisGroup p) with hl
    have hD := fun b i => ((tendsto_vectorSupNorm_zero_iff p _).1 (hT b) i).mono_left
      (show l ≤ _ from nhdsWithin_mono _ fun σ hσ => ⟨(hmem σ hσ.1).2 b, hσ.2⟩)
    refine (tendsto_vectorSupNorm_zero_iff p _).2 fun k => ?_
    have hx : Tendsto (cyclotomicCharCp p) l (𝓝 1) := by
      have := ((chiC_cont p).tendsto 1).mono_left (show l ≤ 𝓝 1 from nhdsWithin_le_nhds)
      rwa [chiC_one] at this
    have hx' : Tendsto (cyclotomicCharCp p) l (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨hx, eventually_nhdsWithin_of_forall fun σ hσ => cyclotomicCharCp_ne_one p σ hσ.2⟩
    have he : ∀ b, Tendsto (fun σ => m k b (cyclotomicCharCp p σ)) l (𝓝 (m k b 1)) := fun b =>
      (hm k b).continuousAt.tendsto.comp hx
    have hs : ∀ b, Tendsto (fun σ => slope (m k b) 1 (cyclotomicCharCp p σ)) l (𝓝 (D k b)) := fun b =>
      (hasDerivAt_iff_tendsto_slope.1 (hm k b)).comp hx'
    have h0 := tendsto_finsetSum (Finset.univ : Finset A) fun b _ =>
      (((he b).mul (hD b (π k b))).add (((he b).sub_const (m k b 1)).mul_const (w b (π k b)))).add
        (((hs b).sub_const (D k b)).mul_const (v b (π k b)))
    simp only [mul_zero, sub_self, zero_mul, add_zero, Finset.sum_const_zero] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
    show _ = (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p W σ y k - y k) - _
    rw [hρ σ (hmem σ hσ.1).1, hy, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [slope_def_field, div_eq_mul_inv]
    ring

theorem fix_diff {I : Type} [Fintype I] {H H' : Subgroup (baseGaloisGroup p)} (hH' : IsOpen (H' : Set (baseGaloisGroup p)))
    (hle : H' ≤ H) {V : baseGaloisGroup p → I → I → ℂ_[p]} {y : I → ℂ_[p]} (hy : ∀ σ ∈ H', semilinearMatrixAction p V σ y = y) :
    hasSenDerivAt p H V y 0 := by
  refine ⟨tendsto_zero_cofinite_of_finite_index p _, H', hH', hle, fun σ hσ _ => hy σ hσ, (tendsto_vectorSupNorm_zero_iff p _).2 fun i => ?_⟩
  refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
  simp [hy σ hσ.1]

theorem mem_span_hasSenDerivAt_of_isSenDerivMatrix {I : Type} [Fintype I] {H : Subgroup (baseGaloisGroup p)} {V : baseGaloisGroup p → I → I → ℂ_[p]}
    {Θ : I → I → ℂ_[p]} (hD : isSenDerivMatrix p H V Θ) (v : I → ℂ_[p]) :
    v ∈ Submodule.span ℂ_[p] {x : I → ℂ_[p] | ∃ w, hasSenDerivAt p H V x w} := by
  set S := Submodule.span ℂ_[p] {x : I → ℂ_[p] | ∃ w, hasSenDerivAt p H V x w} with hS
  have hcl : IsClosed (S : Set (I → ℂ_[p])) := Submodule.closed_of_finiteDimensional S
  rw [← SetLike.mem_coe, ← hcl.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨k, a, u, hu, hlt⟩ := hD.2 v (tendsto_zero_cofinite_of_finite_index p v) ε hε
  refine ⟨∑ l, a l • u l, S.sum_mem fun l _ => S.smul_mem _ (Submodule.subset_span (hu l).2), ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hlt
  refine (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun i => norm_nonneg _)).2 fun i => ?_
  exact le_ciSup (f := fun i => ‖(v - ∑ l, a l • u l) i‖) (Set.finite_range _).bddAbove i

theorem isSenDerivMatrix_of_span_hasSenDerivAt {I : Type} [Fintype I] {H : Subgroup (baseGaloisGroup p)} {V : baseGaloisGroup p → I → I → ℂ_[p]}
    {Θ : I → I → ℂ_[p]} (h1 : ∀ v w, hasSenDerivAt p H V v w → w = infiniteMatrixMulVec p Θ v)
    (h2 : ∀ v, v ∈ Submodule.span ℂ_[p] {x : I → ℂ_[p] | ∃ w, hasSenDerivAt p H V x w}) : isSenDerivMatrix p H V Θ := by
  refine ⟨fun v w _ h => h1 v w h, fun v _ ε hε => ?_⟩
  obtain ⟨n, f, g, e⟩ := Submodule.mem_span_set'.1 (h2 v)
  refine ⟨n, f, fun l => g l, fun l => ⟨tendsto_zero_cofinite_of_finite_index p _, (g l).2⟩, ?_⟩
  rw [e, sub_self]
  simpa [vectorSupNorm] using hε

end
end AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
