import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TiltFrame.MuElements

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open Filter Topology AbsoluteGrothendieck.GaussFields.H1

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem mem_integralSpan_of_tendsto_norm_one {g h : ℕ} (v : Fin g → Fin h → K) (hv : LinearIndependent K v)
    (w : Fin h → K) (hw : w ∈ Submodule.span K (Set.range v)) (a : ℕ → K)
    (ha : Tendsto (fun j : ℕ => ‖a j‖) atTop (𝓝 1))
    (hos : ∀ j : ℕ, Osp v (fun l : Fin h => a j * w l)) : Osp v w := by
  obtain ⟨o, ho⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  refine ⟨o, fun k => ?_, ho.symm⟩
  have hb : ∀ j : ℕ, ‖a j‖ * ‖o k‖ ≤ 1 := by
    intro j
    obtain ⟨o', ho', he⟩ := hos j
    have e1 : (fun l : Fin h => a j * w l) = ∑ i : Fin g, (a j * o i) • v i := by
      rw [← ho]
      ext l
      simp [Finset.mul_sum, mul_assoc]
    have hz := (Fintype.linearIndependent_iff.1 hv) (fun i => o' i - a j * o i) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← he, ← e1, sub_self])
    have := ho' k
    rw [sub_eq_zero.1 (hz k), norm_mul] at this
    exact this
  have ht := ha.mul_const ‖o k‖
  rw [one_mul] at ht
  exact le_of_tendsto' ht hb

variable {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharP E p]

theorem b5_eps_tendsto (T : Tilt p K E) :
    Tendsto (fun j : ℕ => ‖T.sharp (T.eps j : E) - 1‖) atTop (𝓝 1) := by
  have h := ac_mu_tendsto T
  simp_rw [ac_mu_coeff0] at h
  apply h.congr'
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  filter_upwards [h.eventually (lt_mem_nhds hp1)] with j hj
  have he : ‖(T.eps j : E) - 1‖ ≤ 1 := ((T.eps j - 1 : ultrametricClosedUnitBallSubring E)).2
  have hs := T.sharp_add ((T.eps j : E) - 1) 1 he (by simp)
  rw [sub_add_cancel, map_one] at hs
  have hn : ‖T.sharp ((T.eps j : E) - 1)‖ = ‖(T.eps j : E) - 1‖ := T.sharp_norm _
  have e : T.sharp (T.eps j : E) - 1 = T.sharp ((T.eps j : E) - 1) +
      (T.sharp (T.eps j : E) - T.sharp ((T.eps j : E) - 1) - 1) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hn]; linarith), hn,
    max_eq_left (by linarith)]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
