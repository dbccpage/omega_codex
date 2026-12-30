import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Substitution

namespace AbsoluteGrothendieck.ConstantClassPlane.Rho
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G K] (S : W4Base p K G)

theorem eq_and_sum_eq_of_mem_filter_finsuppAntidiag {i j : ℕ} {d : Fin S.g →₀ ℕ}
    (hd : d ∈ (Finset.univ.finsuppAntidiag (i + j)).filter (fun d => d 0 = i)) :
    d 0 = i ∧ ∑ l : Fin S.e, d l.succ = j := by
  rw [Finset.mem_filter, Finset.mem_finsuppAntidiag, Fin.sum_univ_succ] at hd
  exact ⟨hd.2, by omega⟩

theorem leafSeriesToPlane_coeff_mem (F : Subfield K) (c : Fin S.g → K) (hc : ∀ s, c s ∈ F) (f : S.PS)
    (hf : ∀ d, MvPowerSeries.coeff d f ∈ F) : InF F (leafSeriesToPlane S c f) := fun i j => by
  rw [co_levelLeafSeriesToPlane]
  exact sum_mem fun d _ => mul_mem (hf d) (prod_mem fun s _ => pow_mem (hc s) _)

variable {S}

theorem norm_coeff_mul_prod_pow_mul_eq (c : Fin S.g → K) {r ρ : ℝ} (h0 : ‖c 0‖ * r = S.rad 0)
    (h1 : ∀ l : Fin S.e, ‖c l.succ‖ * ρ = S.rad l.succ) (f : S.PS) {i j : ℕ} {d : Fin S.g →₀ ℕ}
    (hd : d ∈ (Finset.univ.finsuppAntidiag (i + j)).filter (fun d => d 0 = i)) :
    ‖MvPowerSeries.coeff d f * ∏ s, c s ^ d s‖ * r ^ i * ρ ^ j =
      ‖MvPowerSeries.coeff d f‖ * d.prod (S.rad · ^ ·) := by
  obtain ⟨hi, hj⟩ := eq_and_sum_eq_of_mem_filter_finsuppAntidiag S hd
  rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _), norm_mul, norm_prod, Fin.prod_univ_succ, Fin.prod_univ_succ,
    ← h0, ← hj, ← Finset.prod_pow_eq_pow_sum, hi]
  simp_rw [norm_pow, ← h1, mul_pow, Finset.prod_mul_distrib]
  ring

theorem norm_planeCoeff_leafSeriesToPlane_le (c : Fin S.g → K) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (h0 : ‖c 0‖ * r = S.rad 0)
    (h1 : ∀ l : Fin S.e, ‖c l.succ‖ * ρ = S.rad l.succ) (f : S.PS) (i j : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ d ∈ (Finset.univ.finsuppAntidiag (i + j)).filter (fun d => d 0 = i),
      ‖MvPowerSeries.coeff d f‖ * d.prod (S.rad · ^ ·) ≤ B) :
    ‖co (leafSeriesToPlane S c f) i j‖ * r ^ i * ρ ^ j ≤ B := by
  have hA : 0 < r ^ i * ρ ^ j := by positivity
  rw [mul_assoc, ← le_div_iff₀ hA, co_levelLeafSeriesToPlane]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hB hA.le) fun d hd => ?_
  rw [le_div_iff₀ hA, ← mul_assoc, norm_coeff_mul_prod_pow_mul_eq c h0 h1 f hd]
  exact h d hd

theorem leafSeriesToPlane_convergent_and_gaussNorm_le (c : Fin S.g → K) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (h0 : ‖c 0‖ * r = S.rad 0)
    (h1 : ∀ l : Fin S.e, ‖c l.succ‖ * ρ = S.rad l.succ) {f : S.PS} (hf : MvPowerSeries.IsRestricted S.rad f) :
    T2 r ρ (leafSeriesToPlane S c f) ∧ g2 r ρ (leafSeriesToPlane S c f) ≤ S.gauss f := by
  have hbdd : BddAbove (Set.range fun t : Fin S.g →₀ ℕ => ‖MvPowerSeries.coeff t f‖ * t.prod (S.rad · ^ ·)) :=
    hf.bddAbove_range_of_cofinite
  have hw : ∀ t : Fin S.g →₀ ℕ, ‖MvPowerSeries.coeff t f‖ * t.prod (S.rad · ^ ·) ≤ S.gauss f :=
    fun t => le_ciSup hbdd t
  have hrad : ∀ t : Fin S.g →₀ ℕ, 0 ≤ ‖MvPowerSeries.coeff t f‖ * t.prod (S.rad · ^ ·) := by
    intro t
    refine mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun s _ => pow_nonneg ?_ _)
    refine Fin.cases ?_ (fun l => ?_) s
    · rw [← h0]; positivity
    · rw [← h1 l]; positivity
  have hg0 : 0 ≤ S.gauss f := (hrad 0).trans (hw 0)
  refine ⟨?_, ciSup_le fun q => norm_planeCoeff_leafSeriesToPlane_le c hr hρ h0 h1 f q.1 q.2 _ hg0 fun d _ => hw d⟩
  rw [T2]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun q => lt_of_lt_of_le ha (by positivity), ?_⟩
  intro ε hε
  have hA := Filter.eventually_cofinite.1 (hf.eventually (gt_mem_nhds (half_pos hε)))
  refine Filter.eventually_cofinite.2 ((hA.image fun d => (d 0, ∑ l : Fin S.e, d l.succ)).subset ?_)
  intro q hq
  by_contra hn
  apply hq
  refine lt_of_le_of_lt (norm_planeCoeff_leafSeriesToPlane_le c hr hρ h0 h1 f q.1 q.2 (ε / 2) (by positivity) fun d hd => ?_) (half_lt_self hε)
  by_contra hd'
  obtain ⟨h0', h1'⟩ := eq_and_sum_eq_of_mem_filter_finsuppAntidiag S hd
  exact hn ⟨d, fun h => hd' h.le, Prod.ext h0' h1'⟩

end
end AbsoluteGrothendieck.ConstantClassPlane.Rho
