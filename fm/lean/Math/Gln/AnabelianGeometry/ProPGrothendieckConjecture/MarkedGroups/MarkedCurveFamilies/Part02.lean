import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.DifferenceQuotients

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open Filter Topology ProPGrothendieck.OpenSubgroupCriterionFirstCase
open scoped Matrix Kronecker
theorem eventually_map_mul_pow_comm {E J R : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J] [Monoid R]
    {j : J →* E} (c : Continuous j) (n : j.range.Normal) (ρ : E →* R) (h : ∀ᶠ q in 𝓝 1, ρ (j q) = 1) {d e : E} {a : ℕ → ℕ} (t : Tendsto (fun k => d ^ a k) atTop (𝓝 1))
    (m : e * d * e⁻¹ * d⁻¹ ∈ j.range) : ∀ᶠ k in atTop, ρ (e * d ^ a k) = ρ (d ^ a k * e) := by
  have o : IsOpen ((ρ.comp j).ker : Set J) := Subgroup.isOpen_of_mem_nhds _ h
  have k := (o.isClosed_compl.isCompact.image c).isClosed.isOpen_compl.mem_nhds (x := 1) fun ⟨q, u, v⟩ => u (show ρ (j q) = 1 by rw [v, map_one])
  have t' := ((t.const_mul e).mul_const e⁻¹).mul t.inv
  simp only [mul_one, mul_inv_cancel, inv_one] at t'
  have w : Commute (e : E ⧸ j.range) d := commutatorElement_eq_one_iff_commute.1 ((QuotientGroup.eq_one_iff _).2 m)
  filter_upwards [t'.eventually k] with i u
  obtain ⟨q, v⟩ : e * d ^ a i * e⁻¹ * (d ^ a i)⁻¹ ∈ j.range := (QuotientGroup.eq_one_iff _).1 (commutatorElement_eq_one_iff_commute.2 (w.pow_right (a i)))
  have z : ρ (j q) = 1 := by_contra fun z => u ⟨q, z, v⟩
  rw [← one_mul (ρ (_ * e)), ← z, ← map_mul, v]
  congr 1
  group
theorem lo_holds : FrameLogarithm := by
  intro p _ X d d1 d2 d3
  have c : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]}, Continuous ρ → Tendsto (fun k : ℕ => ρ d ^ p ^ k) atTop (𝓝 1) := fun {_ _ _ ρ} o => by
    simpa only [Function.comp_def, map_pow, map_one] using (o.tendsto 1).comp d2
  refine ⟨fun ι _ _ ρ => SurfaceGroupOuterActions.bc (limUnder atTop (logDifferenceQuotient p (ρ d))), ⟨fun ρ e => ?_, fun ι κ _ _ _ _ ρ ρ' o o' => ⟨fun A e => ?_, fun r e => ?_⟩⟩, fun ι _ _ ρ o e m => ?_, fun ι _ _ ρ o z => ?_⟩
  · have u : ρ d = 1 := Matrix.ext fun _ _ => by simpa [d1] using e d
    have : logDifferenceQuotient p (ρ d) = fun _ => 0 := funext fun k => by simp [logDifferenceQuotient, u]
    simp [this, tendsto_const_nhds.limUnder_eq]
  · exact baseChange_mul_log_eq_log_mul_baseChange A (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).1 (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o')).1 ((d2.eventually e).mono fun k h => by simpa only [map_pow] using h)
  · have y := (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).1
    have z := (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o')).1
    beta_reduce
    generalize limUnder atTop (logDifferenceQuotient p (ρ d)) = a at y ⊢
    generalize limUnder atTop (logDifferenceQuotient p (ρ' d)) = b at z ⊢
    have k : Continuous fun x : Matrix ι ι ℚ_[p] × Matrix κ κ ℚ_[p] => x.1 ⊗ₖ x.2 := continuous_matrix fun i j =>
      (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)
    have t : Tendsto (logDifferenceQuotient p (r d)) atTop (𝓝 (a ⊗ₖ 1 + 1 ⊗ₖ b)) :=
      (((k.tendsto (a, 1)).comp (y.prodMk_nhds (c o'))).add ((k.tendsto (1, b)).comp (tendsto_const_nhds.prodMk_nhds z))).congr fun n => by
        simp only [Function.comp, logDifferenceQuotient, ← map_pow, Matrix.smul_kronecker, Matrix.kronecker_smul, ← smul_add]
        congr 1
        rw [← Matrix.one_kronecker_one, e]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]
        ring
    rw [t.limUnder_eq]
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite (algebraMap ℚ_[p] ℂ_[p])]
  · exact baseChange_mul_log_eq_log_mul_baseChange (ρ e) (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o.1)).1 (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o.1)).1 ((eventually_map_mul_pow_comm X.con.1 X.inn.1 ρ o.2.2 d2 (d3 e m)).mono fun k h => by simpa only [map_mul, map_pow] using h)
  · simp only [map_pow]
    exact (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).2 (Matrix.ext fun i j => (map_eq_zero (algebraMap ℚ_[p] ℂ_[p])).1 (congrFun (congrFun z i) j))
end ProPGrothendieck.MarkedSurfaceGroups
