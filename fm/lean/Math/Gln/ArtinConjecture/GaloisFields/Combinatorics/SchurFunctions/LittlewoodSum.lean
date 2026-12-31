import Gln.Functoriality.SmallRank.LFunctions.Asai.LittlewoodIdentity
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
namespace ArtinGaloisProofs.LittlewoodSchurIdentity
open SymplecticTransfer WhittakerFunctionals RankinSelbergTheory CMBaseChange

abbrev PaddedPartition (n : ℕ) := {l : Fin (n + 1) → ℕ // Antitone l ∧ l (Fin.last n) = 0}

def toD {n : ℕ} (l : PaddedPartition n) : Dom (n + 1) :=
  ⟨fun i => (l.1 i : ℤ), fun a b h => by have := l.2.1 h; simp only; omega, lastZ_nonneg fun i => by positivity⟩

theorem toDominant_injective {n : ℕ} : Function.Injective (toD (n := n)) := fun a b e =>
  Subtype.ext (funext fun i => by have := congrFun (congrArg Subtype.val e) i; simp only [toD] at this; omega)

theorem extendDominant_injective {n : ℕ} : Function.Injective (dominantExtendZero (n := n)) := fun a b e =>
  Sum.inr_injective (split_bij.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b) e)

def ofD {n : ℕ} (ν : Dom n) : PaddedPartition n :=
  ⟨fun i => ((dominantExtendZero ν).1 i).toNat, fun a b h => Int.toNat_le_toNat ((dominantExtendZero ν).2.1 h), by
    show (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (n + 1) ν.1 (Fin.last n)).toNat = 0
    rw [ext_last]; rfl⟩

theorem toDominant_ofDominant {n : ℕ} (ν : Dom n) : toD (ofD ν) = dominantExtendZero ν :=
  Subtype.ext (funext fun i => Int.toNat_of_nonneg (Dom.nonneg _ i))

theorem ofDominant_bijective {n : ℕ} : Function.Bijective (ofD (n := n)) := by
  refine ⟨fun a b e => extendDominant_injective (by rw [← toDominant_ofDominant, ← toDominant_ofDominant, e]), fun l => ?_⟩
  refine ⟨⟨fun i => (l.1 i.castSucc : ℤ), fun a b h => by
      have := l.2.1 (Fin.castSucc_le_castSucc_iff.2 h); simp only; omega,
    lastZ_nonneg fun i => by positivity⟩, Subtype.ext (funext fun i => ?_)⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · show (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (n + 1) _ (Fin.last n)).toNat = _
    rw [ext_last, l.2.2]; rfl
  · show (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (n + 1) _ i.castSucc).toNat = _
    rw [ext_cast]; simp

def LittlewoodRightSide {n : ℕ} (z : Fin n → ℂ) : ℂ := (1 - ∏ i, z i) * (DN z)⁻¹

theorem gen {n : ℕ} {y : Fin (n + 1) → ℂ} (hi : Function.Injective y) (h0 : ∀ i, y i ≠ 0)
    (h1 : ∀ i, ‖y i‖ < 1) : HasSum (fun l : PaddedPartition n => schur (toD l).1 y) (LittlewoodRightSide y) := by
  have ht := littlewood_hasSum_schur_of_injective (n + 1) y hi h0 h1
  have hb : Summable ((fun μ : Dom (n + 1) => schur μ.1 y) ∘ dominantExtendZero) :=
    ht.summable.comp_injective extendDominant_injective
  have ha : HasSum ((fun μ : Dom (n + 1) => schur μ.1 y) ∘ shiftD) ((∏ i, y i) * (DN y)⁻¹) :=
    hs_congr (ht.mul_left (∏ i, y i)) (fun μ => schur_add_one hi h0 μ.2.1) rfl
  have e := (split_sum _ ha hb.hasSum).unique ht
  have hb2 : HasSum ((fun μ : Dom (n + 1) => schur μ.1 y) ∘ dominantExtendZero) (LittlewoodRightSide y) := by
    convert hb.hasSum using 1
    rw [LittlewoodRightSide]; linear_combination (-1 : ℂ) * e
  rw [← (Equiv.ofBijective _ ofDominant_bijective).hasSum_iff]
  refine hs_congr hb2 (fun ν => ?_) rfl
  simp only [Function.comp, Equiv.ofBijective_apply, toDominant_ofDominant]

theorem continuousAt_littlewoodProduct {n : ℕ} {y : Fin n → ℂ} (h1 : ∀ i, ‖y i‖ < 1) : ContinuousAt (LittlewoodRightSide (n := n)) y := by
  have c : Continuous (fun z : Fin n → ℂ => DN z) := by unfold DN PairDenominator; fun_prop
  exact ContinuousAt.mul (by fun_prop) (c.continuousAt.inv₀ (littlewoodDenominator_ne_zero h1))

theorem lim {n : ℕ} (Q : (Fin (n + 1) → ℂ) → Prop)
    (hQ : ∀ z, (∀ i, ‖z i‖ < 1) → Q z → HasSum (fun l : PaddedPartition n => JT (toD l).1 z) (LittlewoodRightSide z))
    {y : Fin (n + 1) → ℂ} (h1 : ∀ i, ‖y i‖ < 1) {u : ℂ → Fin (n + 1) → ℂ}
    (tt : Tendsto u (𝓝[≠] 0) (𝓝 y)) (g : ∀ᶠ t in 𝓝[≠] 0, Q (u t)) :
    HasSum (fun l : PaddedPartition n => JT (toD l).1 y) (LittlewoodRightSide y) := by
  have hy : ‖y‖ < 1 := (pi_norm_lt_iff one_pos).2 h1
  obtain ⟨d, b, d0, d1, su, bd⟩ := exists_summable_bound_jacobiTrudi hy
  have su' : Summable (b ∘ toD) := su.comp_injective toDominant_injective
  have nb : {z : Fin (n + 1) → ℂ | ‖z‖ ≤ ‖y‖ + d} ∈ 𝓝 y :=
    Filter.mem_of_superset (Metric.ball_mem_nhds y d0) fun z hz => by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have := norm_sub_norm_le z y
      show ‖z‖ ≤ ‖y‖ + d
      linarith
  have c1 := (continuousOn_tsum (s := {z : Fin (n + 1) → ℂ | ‖z‖ ≤ ‖y‖ + d})
    (f := fun (l : PaddedPartition n) z => JT (toD l).1 z) (fun l => (continuous_JT _).continuousOn) su'
    (fun l z hz => bd _ z hz)).continuousAt nb
  have sm : Summable fun l : PaddedPartition n => JT (toD l).1 y :=
    .of_norm_bounded su' fun l => bd _ y (by simp; linarith)
  rw [← tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.comp tt) ((continuousAt_littlewoodProduct h1).tendsto.comp tt) ?_]
  · exact sm.hasSum
  filter_upwards [tt.eventually nb, g] with x u1 u2
  refine (hQ _ (fun i => ?_) u2).tsum_eq
  exact ((norm_le_pi_norm _ i).trans u1).trans_lt d1

theorem hasSum_jacobiTrudi_littlewoodProduct {n : ℕ} {y : Fin (n + 1) → ℂ} (h0 : ∀ i, y i ≠ 0) (h1 : ∀ i, ‖y i‖ < 1) :
    HasSum (fun l : PaddedPartition n => JT (toD l).1 y) (LittlewoodRightSide y) := by
  obtain ⟨u, tt, g⟩ := generic h0
  refine lim (fun z => Function.Injective z ∧ ∀ i, z i ≠ 0) (fun z z1 zq => ?_) h1 tt g
  exact hs_congr (gen zq.1 zq.2 z1) (fun l => (schur_eq_jacobiTrudi (toD l).2.1 (Dom.nonneg _) zq.2).symm) rfl

theorem all {n : ℕ} {y : Fin (n + 1) → ℂ} (h1 : ∀ i, ‖y i‖ < 1) :
    HasSum (fun l : PaddedPartition n => JT (toD l).1 y) (LittlewoodRightSide y) := by
  refine lim (fun z => ∀ i, z i ≠ 0) (fun z z1 zq => hasSum_jacobiTrudi_littlewoodProduct zq z1) h1 (u := fun t i => y i + t) ?_ ?_
  · exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  · refine Filter.eventually_all.2 fun i => ?_
    by_cases hy : y i = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [hy] using ht
    · have : Tendsto (fun t : ℂ => y i + t) (𝓝[≠] 0) (𝓝 (y i)) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      exact this.eventually_ne hy

end ArtinGaloisProofs.LittlewoodSchurIdentity
