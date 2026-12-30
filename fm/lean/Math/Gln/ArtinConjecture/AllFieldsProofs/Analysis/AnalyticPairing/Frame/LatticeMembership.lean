import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K}

omit [FiniteDimensional ℚ_[p] K] in
theorem eventually_co_b_le (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ i, ‖𝔉.co (𝔉.b j i)‖ ≤ 1 := by
  have lim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
  have lim2 := lim.comp (tendsto_id.const_mul_atTop' two_pos)
  rw [Filter.eventually_all]
  intro i
  have t := (lim2.norm.mul_const ‖𝔉.co (𝔉.b₀ i)‖)
  rw [norm_zero, zero_mul] at t
  filter_upwards [t.eventually (ge_mem_nhds zero_lt_one)] with j hj
  have e : 𝔉.b j i = (p : ℚ_[p]) ^ (2 * j) • 𝔉.b₀ i := rfl
  rw [e, map_smul]
  exact (norm_smul_le _ _).trans hj

theorem eventually_latPt_inv_mem (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ (k : Vec.Two N F →₀ ℕ) (g : GL (Fin N) K),
    (g : Vec.Mat K N) = Vec.latPt (𝔉.b j) k → (g⁻¹, (1 : GL (Fin N) K)) ∈ 𝔉.U j := by
  filter_upwards [𝔉.eventually_subgroup, eventually_co_b_le 𝔉] with j ⟨U, hU, _⟩ hj k g hg
  have c1 : ‖𝔉.co (1 : Vec.Mat K N)‖ ≤ 1 := by rw [← 𝔉.B_o]; exact (Vec.ThinOrderLinearAlgebra.norm_B 𝔉 _).le
  have cg : ‖𝔉.co (g : Vec.Mat K N)‖ ≤ 1 := by
    rw [hg, Vec.latPt, map_add, map_sum]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le c1 ?_)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [map_nsmul]
    exact (IsUltrametricDist.norm_nsmul_le _ _).trans (hj i)
  have h1 : (g, (1 : GL (Fin N) K)) ∈ 𝔉.U j := by
    refine ⟨fun l => (norm_le_pi_norm _ l).trans cg, fun l => (norm_le_pi_norm _ l).trans c1, ?_⟩
    refine ⟨fun i => (k i : ℤ_[p]), ?_⟩
    simp only [Units.val_one, mul_one, hg, Vec.latPt, add_sub_cancel_left, PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
  have h2 : (g, (1 : GL (Fin N) K)) ∈ U := (hU _).2 (by simpa using h1)
  simpa using (hU _).1 (inv_mem h2)

end ArtinAllFieldsProofs.AnalyticPairing.Frame
