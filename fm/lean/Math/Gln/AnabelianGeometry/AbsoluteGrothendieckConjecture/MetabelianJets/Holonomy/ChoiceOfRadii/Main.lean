import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.ChoiceOfRadii.TowerIndices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.SingleLevelStatement

namespace AbsoluteGrothendieck.TM.HolonomyTower.ChoiceOfRadii
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_good_radius_line (hS : T0.ThickLeafTheorem p) (M : Dat p) (hL : M.L1) {g : ℕ} (G : GaussField₂ p g) {c : Fin g → Fin M.h → ℂ_[p]}
    (hP : M.IsPt c Fin.elim0 Fin.elim0) {μ : ℝ} (hμ : 0 < μ) : ∃ r, (M.ln G c).Good μ r := by
  obtain ⟨Γ, δ, -, hr⟩ := hS M g 0 G c Fin.elim0 Fin.elim0 hL hP μ 1 hμ one_pos
  obtain ⟨r, hr0, hG, hA⟩ := hr μ⁻¹
  refine ⟨Fin.cons r fun i => δ i * r, hG, ?_, fun i => i.elim0, Γ, hA⟩
  show 1 ≤ μ * r
  calc (1 : ℝ) = μ * μ⁻¹ := (mul_inv_cancel₀ hμ.ne').symm
    _ ≤ μ * r := mul_le_mul_of_nonneg_left hr0 hμ.le

theorem exists_good_radius_plane (hS : T0.ThickLeafTheorem p) (M : Dat p) (hL : M.L1) {g : ℕ} (G : GaussField₂ p g)
    {c : Fin g → Fin M.h → ℂ_[p]} {z : Fin M.h → ℂ_[p]} {b : ℕ} (hP : M.IsPt c ![z] ![-(b : ℤ)]) {μ C : ℝ}
    (hμ : 0 < μ) (hC : 0 < C) (hz : ∀ a, ‖form z a‖ ≤ C) (R : ℝ) :
    ∃ r, (M.at' G c ![z] ![-(b : ℤ)]).Good μ r ∧ R ≤ r 1 ∧ 0 ≤ r 1 ∧ C * r 1 ≤ μ * r 0 := by
  obtain ⟨Γ, δ, hδ, hr⟩ := hS M g 1 G c ![z] ![-(b : ℤ)] hL hP μ (μ / C) hμ (div_pos hμ hC)
  obtain ⟨r, hr0, hG, hA⟩ := hr (max μ⁻¹ (R / δ 0))
  have h1 : μ⁻¹ ≤ r := (le_max_left _ _).trans hr0
  have h2 : R / δ 0 ≤ r := (le_max_right _ _).trans hr0
  have hrp : 0 ≤ r := (inv_pos.2 hμ).le.trans h1
  have hd : 0 ≤ δ 0 * r := mul_nonneg (hδ 0).1.le hrp
  have h3 : C * (δ 0 * r) ≤ μ * r := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hrp
    rw [mul_comm]
    exact (le_div_iff₀ hC).1 (hδ 0).2
  refine ⟨Fin.cons r fun i => δ i * r, ⟨hG, ?_, fun i a => ?_, Γ, hA⟩, ?_, hd, h3⟩
  · show 1 ≤ μ * r
    calc (1 : ℝ) = μ * μ⁻¹ := (mul_inv_cancel₀ hμ.ne').symm
      _ ≤ μ * r := mul_le_mul_of_nonneg_left h1 hμ.le
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    show ‖((-(b : ℤ) : ℤ) : G.CC) * G.io (form z a)‖ * (δ 0 * r) ≤ μ * r
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hd) h3
    rw [norm_mul, G.io_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (hz a)
  · show R ≤ δ 0 * r
    rw [mul_comm]
    exact (div_le_iff₀ (hδ 0).1).1 h2

theorem holonomyArgumentAssembly_of_holonomyAtOneLevel (hC : HolonomyAtOneLevel p) : HolonomyArgumentAssembly p := by
  intro hMID hyp176 hTOW hLAT hALP hEND hLEV hISO hPos hEx hLoc hTw _ hS hCls hBC hD hBlk X
  by_contra hX
  obtain ⟨T⟩ := hTOW hEx X hX
  obtain ⟨K, hK1, hK⟩ := exists_singleLevelHolonomyConclusion hMID hyp176 ((2 * X.g - 2) * T.V.index)
  refine hEND hEx X T K hK1 fun σ hσ v hv => ?_
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  rw [zero_add]
  obtain ⟨v0, hv0, hz0⟩ := T.ne
  have hn0 : 0 < ‖T.ζ v0‖ := norm_pos_iff.2 hz0
  obtain ⟨i, hi⟩ := T.small (min (ε / (((2 * X.g - 2) * T.V.index : ℕ) + 1)) (‖T.ζ v0‖ / 2))
    (lt_min (by positivity) (by positivity))
  have hi' := hi i le_rfl
  have hv0' : v0 ∉ T.W i := fun h => by
    have := (hi' v0 h).trans (min_le_right _ _)
    linarith
  obtain ⟨M, hM⟩ := (hEx X).1 (T.W i) (T.opn i)
  obtain ⟨Λ⟩ := hLAT hEx hPos X T i M hM
  obtain ⟨⟨B, hB, hAlp⟩, m0, hm0, hsep⟩ := hALP X T i M Λ
  obtain ⟨G⟩ := AbsoluteGrothendieck.W71.GaussFieldEmbeddings.nonempty_gaussField p Λ.g
  obtain ⟨hL1, hL2⟩ := hLoc X M
  obtain ⟨n, μ, hμ, hμa, hμm, hμB, hlev⟩ :=
    hLEV hS hCls hBC hD M.toDat Λ.g G Λ.lv Λ.c i m0 B hL1 Λ.c_wt Λ.c_ind Λ.existsLevelEqZero Λ.levelLe hm0 hB
  obtain ⟨hP0, hP1, -⟩ := hISO hTw X T i M Λ G n B hAlp
  obtain ⟨C, hC0, hCb⟩ := exists_bound_tower_form T
  have hz : ∀ a, ‖form Λ.z a‖ ≤ C := fun a => by
    obtain ⟨y, hy, rfl⟩ := M.pair.2.2.2.1 a
    rw [hM] at hy
    rw [Λ.z_eq y hy]
    exact hCb y (tower_level_le_base T i hy)
  obtain ⟨r, hr, hR, hr1, hCr⟩ := exists_good_radius_plane hS M.toDat hL1 G hP1 (hμ i) hC0 hz
    (T.b * (((2 * X.g - 2) * T.V.index : ℕ) + 1) / ε)
  have hs : 1 ≤ X.s (-(T.b : ℤ)) := (hPos X M).2 T.b T.b_pos ⟨Λ.z, Λ.z_ne, Λ.z_wt⟩
  refine hC hISO hTw hCls hBlk _ K hK X T i M Λ G n μ B m0 ε r _ hAlp hε hsep hμ hμa hμm hμB hlev hL1
    (hL2 T.b T.b_pos) ?_ ?_ (tower_relIndex_ne_zero T i) hr (exists_good_radius_line hS M.toDat hL1 G hP0 (hμ i)) ?_ ?_ σ hσ v hv
  · rw [hM]
    exact not_prime_dvd_mul_sub_one (prime_dvd_tower_index_of_not_mem T i hv0 hv0') (tower_level_index_ne_zero T i) hs
  · rw [((hEx X).2 M).2.1, hM, ← tower_relIndex_mul_index T i]
    ring
  · intro w hw
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hr1) hCr
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_complexPadic_le_one _)).trans (hCb w hw)
  · intro t ht htm w _ y hy h
    exact norm_le_of_norm_mul_add_mul_le T.b_pos ht htm hε ((hi' y hy).trans (min_le_left _ _)) hR h

end
end AbsoluteGrothendieck.TM.HolonomyTower.ChoiceOfRadii
