import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GenericRank.RanksOnLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GenericRank.LatticeImage

namespace AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly Module
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

variable [CompactSpace F]

theorem index_cast_pos_of_isOpen {W : Subgroup F} (hW : IsOpen (W : Set F)) : (0 : ℝ) < W.index := by
  have : Finite (F ⧸ W) := Subgroup.quotient_finite_of_isOpen _ hW
  exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

theorem le_of_forall_le_add_div_prime_pow (x y c : ℝ) (h : ∀ k : ℕ, 1 ≤ k → x ≤ y + c / (p : ℝ) ^ k) : x ≤ y := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have t : Filter.Tendsto (fun k : ℕ => y + c / (p : ℝ) ^ k) Filter.atTop (nhds (y + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp))
  simpa using ge_of_tendsto t (Filter.eventually_atTop.2 ⟨1, h⟩)

theorem rank_div_index_le_generic_rank_div_index {W N : Subgroup F} (hW : IsOpen (W : Set F)) {D : KillingFloorOfRankTwoLe p W N} (hD : LevelRankBounds D) {M : Subgroup F}
    (hM : IsOpen (M : Set F)) (k : ℕ) (hMW : M ≤ W) (hk : floorLevelSubgroup D k ≤ M) :
    (kap p M N : ℝ) / M.index ≤ (floorChainData D).kg / W.index := by
  have h1 : (kap p M N : ℝ) ≤ (floorChainData D).kg * M.relIndex W := by exact_mod_cast hD.1 M k hMW hk
  have h2 : (M.relIndex W : ℝ) * W.index = M.index := by exact_mod_cast Subgroup.relIndex_mul_index hMW
  rw [div_le_div_iff₀ (index_cast_pos_of_isOpen hM) (index_cast_pos_of_isOpen hW), ← h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (index_cast_pos_of_isOpen hW).le

theorem index_floorLevelSubgroup {W N : Subgroup F} {D : KillingFloorOfRankTwoLe p W N} (hD : LevelRankBounds D) (k : ℕ) :
    ((floorLevelSubgroup D k).index : ℝ) = (p : ℝ) ^ (k * D.h) * W.index := by
  have := Subgroup.relIndex_mul_index (show floorLevelSubgroup D k ≤ W from fun v hv => hv.1)
  rw [hD.2.1] at this
  exact_mod_cast this.symm

theorem generic_rank_div_index_mono {W W' N : Subgroup F} (hW : IsOpen (W : Set F)) (hW' : IsOpen (W' : Set F)) {D : KillingFloorOfRankTwoLe p W N}
    {D' : KillingFloorOfRankTwoLe p W' N} (hD : LevelRankBounds D) (hD' : LevelRankBounds D') (h1 : W' ≤ W) (h2 : floorLevelSubgroup D 1 ≤ W')
    (h3 : ∀ v ∈ W', D'.ab v = 0 → D.ab v = 0) : ((floorChainData D).kg : ℝ) / W.index ≤ (floorChainData D').kg / W'.index := by
  obtain ⟨c, hc⟩ := hD.2.2
  refine le_of_forall_le_add_div_prime_pow (p := p) _ _ ((floorChainData D).kg * c / W.index) fun k hk => ?_
  have ho : IsOpen (floorLevelSubgroup D k : Set F) := isOpen_divisibleClassSubgroup hW D.chr.1 k
  obtain ⟨l, hl⟩ := exists_level_le_of_ker_le_open hW' ho D'.chr.1 fun v hv e => ⟨h1 hv, fun j => by simp [h3 v hv e]⟩
  have hu := rank_div_index_le_generic_rank_div_index hW' hD' ho l (fun v hv => h2 ⟨hv.1, fun j => (pow_dvd_pow _ hk).trans (hv.2 j)⟩) hl
  obtain ⟨n, a1, a2, -⟩ := hc k
  refine le_trans ?_ (add_le_add_left hu _)
  rw [index_floorLevelSubgroup hD]
  have hq : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hQ : (0 : ℝ) < (p : ℝ) ^ (k * D.h) := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hw := index_cast_pos_of_isOpen hW
  have a1' : (n : ℝ) * (p : ℝ) ^ k ≤ c * (p : ℝ) ^ (k * D.h) := by exact_mod_cast a1
  have a2' : ((floorChainData D).kg : ℝ) * (p : ℝ) ^ (k * D.h) ≤ kap p (floorLevelSubgroup D k) N + (floorChainData D).kg * n := by exact_mod_cast a2
  have k0 : (0 : ℝ) ≤ (floorChainData D).kg := Nat.cast_nonneg _
  generalize (p : ℝ) ^ k = q at *
  generalize (p : ℝ) ^ (k * D.h) = Q at *
  rw [← sub_nonneg]
  have : (kap p (floorLevelSubgroup D k) N : ℝ) / (Q * W.index) + (floorChainData D).kg * c / W.index / q - (floorChainData D).kg / W.index =
      (kap p (floorLevelSubgroup D k) N * q + (floorChainData D).kg * (c * Q) - (floorChainData D).kg * Q * q) / (Q * W.index * q) := by
    field_simp
  rw [this]
  refine div_nonneg ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left a1' k0, mul_le_mul_of_nonneg_right a2' hq.le]

theorem radical_rank_le_one_add_mul_sub {W N : Subgroup F} {D : KillingFloorOfRankTwoLe p W N} (hD : LevelRankBounds D) (C : ℕ) (τ : ℝ)
    (h : ∀ k, (finrank ℂ_[p] (Rad p (floorLevelSubgroup D k) N) : ℝ) + C * kap p (floorLevelSubgroup D k) N ≤ C * (1 + τ * (floorLevelSubgroup D k).index)) :
    (rkRad p (floorChainData D) : ℝ) ≤ 1 + C * (τ * W.index - (floorChainData D).kg) := by
  obtain ⟨c, hc⟩ := hD.2.2
  refine le_of_forall_le_add_div_prime_pow (p := p) _ _ (C + (C * (floorChainData D).kg + rkRad p (floorChainData D)) * c) fun k _ => ?_
  obtain ⟨n, a1, a2, a3⟩ := hc k
  have a4 := h k
  rw [index_floorLevelSubgroup hD] at a4
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hq : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  have hQ : (p : ℝ) ^ k ≤ (p : ℝ) ^ (k * D.h) :=
    pow_le_pow_right₀ hp (Nat.le_mul_of_pos_right _ (by have := D.two; omega))
  have a1' : (n : ℝ) * (p : ℝ) ^ k ≤ c * (p : ℝ) ^ (k * D.h) := by exact_mod_cast a1
  have a2' : ((floorChainData D).kg : ℝ) * (p : ℝ) ^ (k * D.h) ≤ kap p (floorLevelSubgroup D k) N + (floorChainData D).kg * n := by exact_mod_cast a2
  have a3' : (rkRad p (floorChainData D) : ℝ) * (p : ℝ) ^ (k * D.h) + 1 ≤ finrank ℂ_[p] (Rad p (floorLevelSubgroup D k) N) +
      (p : ℝ) ^ (k * D.h) + rkRad p (floorChainData D) * n := by exact_mod_cast a3
  have k0 : (0 : ℝ) ≤ (floorChainData D).kg := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ rkRad p (floorChainData D) := Nat.cast_nonneg _
  have C0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  generalize (p : ℝ) ^ k = q at *
  generalize (p : ℝ) ^ (k * D.h) = Q at *
  generalize ((floorChainData D).kg : ℝ) = κ at *
  generalize (rkRad p (floorChainData D) : ℝ) = r at *
  have b1 : (r - 1 - C * (τ * W.index - κ)) * Q ≤ C + (C * κ + r) * n := by
    nlinarith [mul_le_mul_of_nonneg_left a2' C0]
  have b2 : (r - 1 - C * (τ * W.index - κ)) * q * Q ≤ (C + (C * κ + r) * c) * Q := by
    nlinarith [mul_le_mul_of_nonneg_right b1 hq.le, mul_le_mul_of_nonneg_left hQ C0,
      mul_le_mul_of_nonneg_left a1' (add_nonneg (mul_nonneg C0 k0) r0)]
  have b3 := (le_div_iff₀ hq).2 (le_of_mul_le_mul_right b2 (hq.trans_le hQ))
  linarith

end
end AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
