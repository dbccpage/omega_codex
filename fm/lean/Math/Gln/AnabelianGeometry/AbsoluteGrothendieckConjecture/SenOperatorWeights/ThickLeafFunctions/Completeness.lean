import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Components
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.MonomialSeries

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}
  [CompleteSpace CC]

theorem exists_gaussLe_hasSum_coeff (hr : ∀ i, 0 < r i) {ι : Type} (u : ι → PS m CC) (b : ι → ℝ) (hu : ∀ d, HasGaussNormLe r (u d) (b d))
    (hb : Tendsto b cofinite (𝓝 0)) {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ d, b d ≤ B) :
    ∃ G : PS m CC, HasGaussNormLe r G B ∧ ∀ I, HasSum (fun d => MvPowerSeries.coeff I (u d)) (MvPowerSeries.coeff I G) := by
  have hP : ∀ I : Fin (m + 1) →₀ ℕ, 0 < ∏ i, r i ^ I i := fun I => Finset.prod_pos fun k _ => pow_pos (hr k) _
  have hs : ∀ I, Summable fun d => MvPowerSeries.coeff I (u d) := fun I => by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    have := hb.div_const (∏ i, r i ^ I i)
    rw [zero_div] at this
    exact squeeze_zero_norm (fun d => (le_div_iff₀ (hP I)).mpr ((hu d).2 I)) this
  let G : PS m CC := fun I => ∑' d, MvPowerSeries.coeff I (u d)
  have key : ∀ I C, 0 ≤ C → (∀ d, ‖MvPowerSeries.coeff I (u d)‖ * ∏ i, r i ^ I i ≤ C) →
      ‖MvPowerSeries.coeff I G‖ * ∏ i, r i ^ I i ≤ C := fun I C hC hd =>
    (le_div_iff₀ (hP I)).mp (W71.Fn.fn_tsum_le (hs I) (div_nonneg hC (hP I).le)
      fun d => (le_div_iff₀ (hP I)).mpr (hd d))
  refine ⟨G, ⟨?_, fun I => key I B hB fun d => ((hu d).2 I).trans (hbB d)⟩, fun I => (hs I).hasSum⟩
  unfold MvPowerSeries.IsRestricted
  simp only [finsupp_prod_pow_eq_prod]
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun I =>
    ha.trans_le (mul_nonneg (norm_nonneg _) (hP I).le), fun ε hε => ?_⟩
  have hfin : {d | ¬ b d < ε / 2}.Finite := eventually_cofinite.mp ((tendsto_order.mp hb).2 _ (half_pos hε))
  have hev : ∀ᶠ I : Fin (m + 1) →₀ ℕ in cofinite, ∀ d ∈ {d | ¬ b d < ε / 2},
      ‖MvPowerSeries.coeff I (u d)‖ * ∏ i, r i ^ I i < ε / 2 := by
    refine (eventually_all_finite hfin).mpr fun d _ => ?_
    have h1 := (hu d).1
    unfold MvPowerSeries.IsRestricted at h1
    simp only [finsupp_prod_pow_eq_prod] at h1
    exact (tendsto_order.mp h1).2 _ (half_pos hε)
  refine hev.mono fun I hI => (key I _ (half_pos hε).le fun d => ?_).trans_lt (half_lt_self hε)
  by_cases hd : b d < ε / 2
  · exact ((hu d).2 I).trans hd.le
  · exact (hI d hd).le

omit [IsUltrametricDist CC] [CharZero CC] [CompleteSpace CC] in
theorem hasSum_coeff_mul_left {ι : Type} (e : PS m CC) {u : ι → PS m CC} {G : PS m CC}
    (hu : ∀ I, HasSum (fun d => MvPowerSeries.coeff I (u d)) (MvPowerSeries.coeff I G)) (I : Fin (m + 1) →₀ ℕ) :
    HasSum (fun d => MvPowerSeries.coeff I (e * u d)) (MvPowerSeries.coeff I (e * G)) := by
  classical
  simp only [MvPowerSeries.coeff_mul]
  exact hasSum_sum fun q _ => (hu q.2).mul_left _

theorem HLe_tsum (S : thickLeafComponentSetting io β r Ξ) {ι : Type} (F : ι → PS m CC) (b : ι → ℝ) (hb0 : ∀ d, 0 ≤ b d)
    (hF : ∀ d, HLe β r (F d) (b d)) (hb : Tendsto b cofinite (𝓝 0)) {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ d, b d ≤ B) :
    ∃ (G : PS m CC) (u : ι → (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC) (g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC),
      HLe β r G B ∧ (∀ I, HasSum (fun d => MvPowerSeries.coeff I (F d)) (MvPowerSeries.coeff I G)) ∧
      (∀ d, isComponentDecomposition β r Ξ (F d) (u d)) ∧ isComponentDecomposition β r Ξ G g ∧ ∀ a ∈ Fintype.piFinset Ξ, ∀ I,
        HasSum (fun d => MvPowerSeries.coeff I (u d a)) (MvPowerSeries.coeff I (g a)) := by
  choose u hu hub using fun d => exists_componentDecomposition_gaussLe S (hb0 d) (hF d)
  choose! g hg hgs using fun a (ha : a ∈ Fintype.piFinset Ξ) =>
    exists_gaussLe_hasSum_coeff S.pos (fun d => u d a) b (fun d => hub d a ha) hb hB hbB
  refine ⟨∑ a ∈ Fintype.piFinset Ξ, ex (fun i => β i (a i)) * g a, u, g, ⟨_, g, rfl, hg⟩, fun I => ?_, hu,
    ⟨rfl, fun a ha => (hg a ha).1⟩, hgs⟩
  rw [map_sum]
  refine (hasSum_sum fun a ha => hasSum_coeff_mul_left (ex fun i => β i (a i)) (hgs a ha) I).congr_fun fun d => ?_
  rw [(hu d).1, map_sum]

theorem HLe_of_hasSum (S : thickLeafComponentSetting io β r Ξ) {ι : Type} (F : ι → PS m CC) (b : ι → ℝ) (hb0 : ∀ d, 0 ≤ b d)
    (hF : ∀ d, HLe β r (F d) (b d)) (hb : Tendsto b cofinite (𝓝 0)) {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ d, b d ≤ B)
    {G : PS m CC} (hG : ∀ I, HasSum (fun d => MvPowerSeries.coeff I (F d)) (MvPowerSeries.coeff I G)) :
    HLe β r G B := by
  obtain ⟨G', -, -, h1, h2, -⟩ := HLe_tsum S F b hb0 hF hb hB hbB
  rwa [show G = G' from MvPowerSeries.ext fun I => (hG I).unique (h2 I)]

theorem Hl_complete (S : thickLeafComponentSetting io β r Ξ) (f : ℕ → PS m CC) (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n)
    (hf : ∀ n, HLe β r (f (n + 1) - f n) (b n)) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ G : PS m CC, ∀ n B, (∀ k, n ≤ k → b k ≤ B) → HLe β r (G - f n) B := by
  obtain ⟨B0, hB0⟩ := hb.bddAbove_range
  obtain ⟨G, -, -, -, hG, -⟩ := HLe_tsum S (fun n => f (n + 1) - f n) b hb0 hf
    (by rwa [Nat.cofinite_eq_atTop]) ((hb0 0).trans (hB0 ⟨0, rfl⟩)) fun d => hB0 ⟨d, rfl⟩
  refine ⟨G + f 0, fun n B hB => ?_⟩
  refine HLe_of_hasSum S (fun k => f (k + n + 1) - f (k + n)) (fun k => b (k + n)) (fun k => hb0 _)
    (fun k => hf _) (by rw [Nat.cofinite_eq_atTop]; exact (tendsto_add_atTop_iff_nat n).mpr hb)
    ((hb0 n).trans (hB n le_rfl)) (fun k => hB _ (Nat.le_add_left n k)) fun I => ?_
  have := (hasSum_nat_add_iff' n).mpr (hG I)
  rw [← map_sum, Finset.sum_range_sub, ← map_sub] at this
  rw [show G + f 0 - f n = G - (f n - f 0) by ring]
  exact this
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
