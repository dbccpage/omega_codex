import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K}

theorem eventually_norm_det_latPt (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ k : Vec.Two N F →₀ ℕ,
    ‖(Vec.latPt (𝔉.b j) k).det‖ = 1 := by
  have lim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
  have lim2 := lim.comp (tendsto_id.const_mul_atTop' two_pos)
  have small : ∀ᶠ j in atTop, ∀ i r c, ‖𝔉.b j i r c‖ ≤ 1 / 2 := by
    simp only [Filter.eventually_all]
    intro i r c
    have t := lim2.norm.mul_const ‖𝔉.b₀ i r c‖
    rw [norm_zero, zero_mul] at t
    filter_upwards [t.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
    have e : 𝔉.b j i r c = (p : ℚ_[p]) ^ (2 * j) • 𝔉.b₀ i r c := rfl
    rw [e]
    exact (norm_smul_le _ _).trans hj
  filter_upwards [small] with j hj k
  have h := Vec.OverconvergentProduct.det_near (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hj k
  have h1 : ‖(Vec.latPt (𝔉.b j) k).det - 1‖ < ‖(1 : K)‖ := by rw [norm_one]; linarith
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
  rw [sub_add_cancel] at this
  rw [this, max_eq_right h1.le, norm_one]

end ArtinAllFieldsProofs.AnalyticPairing.Frame
