import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.RankBound

namespace AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly Module
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

variable (p) in
structure KillingFloorOfRankTwoLe (W N : Subgroup F) where
  g : ℕ
  h : ℕ
  s : ProPSurfaceGroupDuality.Gen g 0 → W
  ab : F → Fin h → ℤ_[p]
  ψ : W →* (padicIntMvPowerSeries p h)ˣ
  sys : Sys p W g s
  chr : Chr p W ab ψ
  two : 2 ≤ h
  kill : ∀ y ∈ N, ab y = 0

def floorChainData {W N : Subgroup F} (D : KillingFloorOfRankTwoLe p W N) : ChainFormData p := al p D.s D.ab D.ψ N
def floorLevelSubgroup {W N : Subgroup F} (D : KillingFloorOfRankTwoLe p W N) (k : ℕ) : Subgroup F := divisibleClassSubgroup D.chr.1 k

theorem finsum_mem_le_mul_ncard {X : Type} (Ξ : Set X) (hf : Ξ.Finite) (f : X → ℕ) (m : ℕ) (h : ∀ x ∈ Ξ, f x ≤ m) :
    ∑ᶠ x ∈ Ξ, f x ≤ m * Ξ.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, Set.ncard_eq_toFinset_card _ hf, mul_comm]
  exact Finset.sum_le_card_nsmul _ _ _ fun ζ hz => h ζ ((Set.Finite.mem_toFinset hf).1 hz)

theorem finrank_radicalAt_eq_generic_rank (A : ChainFormData p) (ζ : Fin A.h → ℂ_[p]) (h1 : A.kz ζ = A.kg)
    (h2 : finrank ℂ_[p] (A.SpanOfValuesAt ζ) = finrank (padicIntMvPowerSeries p A.h) A.J) : finrank ℂ_[p] (A.radicalAt ζ) = rkRad p A := by
  have a1 : finrank ℂ_[p] (A.radicalAt ζ) ≤ finrank ℂ_[p] (A.SpanOfValuesAt ζ) := Submodule.finrank_mono inf_le_left
  have a2 : finrank (padicIntMvPowerSeries p A.h) A.rad ≤ finrank (padicIntMvPowerSeries p A.h) A.J := Submodule.finrank_mono inf_le_left
  unfold ChainFormData.kz ChainFormData.kg at h1
  unfold rkRad
  omega

theorem kg_le_two_mul_genus {W N : Subgroup F} (D : KillingFloorOfRankTwoLe p W N) : (floorChainData D).kg ≤ 2 * D.g := by
  have a1 : finrank (padicIntMvPowerSeries p (floorChainData D).h) (floorChainData D).J ≤ (floorChainData D).R :=
    (Submodule.finrank_le _).trans (by simp)
  have a2 : (floorChainData D).R = 2 * D.g := by simp [floorChainData, al, two_mul]
  unfold ChainFormData.kg
  omega

theorem generic_rank_mul_pow_le_finsum_level (hGen : Gen_Cut p) (A : ChainFormData p) (hO : A.Ok) : ∃ c : ℕ, ∀ k, ∃ n : ℕ, n * p ^ k ≤ c * p ^ (k * A.h) ∧
    A.kg * p ^ (k * A.h) ≤ ∑ᶠ ζ ∈ Lev p A.h k, A.kz ζ + A.kg * n ∧
    rkRad p A * p ^ (k * A.h) ≤ ∑ᶠ ζ ∈ Lev p A.h k, finrank ℂ_[p] (A.radicalAt ζ) + rkRad p A * n := by
  obtain ⟨c, hc⟩ := (hGen A hO).2
  refine ⟨c, fun k => ?_⟩
  have hf := as_lev_fin (p := p) A.h k
  have hB : Set.Finite {ζ | ζ ∈ Lev p A.h k ∧ (A.kz ζ ≠ A.kg ∨
      finrank ℂ_[p] (A.SpanOfValuesAt ζ) ≠ finrank (padicIntMvPowerSeries p A.h) A.J)} := hf.subset fun ζ hz => hz.1
  have b1 := as_sum_lb _ hf A.kz A.kg _ hB fun ζ hz hb => by
    by_contra hne
    exact hb ⟨hz, Or.inl hne⟩
  have b2 := as_sum_lb _ hf (fun ζ => finrank ℂ_[p] (A.radicalAt ζ)) (rkRad p A) _ hB fun ζ hz hb =>
    finrank_radicalAt_eq_generic_rank _ ζ (by by_contra hne; exact hb ⟨hz, Or.inl hne⟩) (by by_contra hne; exact hb ⟨hz, Or.inr hne⟩)
  rw [as_lev_card] at b1 b2
  exact ⟨_, hc k, b1, b2⟩

theorem succ_le_add_add_of_le_of_add_eq {x r q s t : ℕ} (h1 : x ≤ s + t) (h2 : r + q = 1 + s) : x + 1 ≤ r + q + t := by omega

def LevelRankBounds {W N : Subgroup F} (D : KillingFloorOfRankTwoLe p W N) : Prop :=
    (∀ (M : Subgroup F) (k : ℕ), M ≤ W → floorLevelSubgroup D k ≤ M → kap p M N ≤ (floorChainData D).kg * M.relIndex W) ∧
    (∀ k, (floorLevelSubgroup D k).relIndex W = p ^ (k * D.h)) ∧
    ∃ c : ℕ, ∀ k, ∃ n : ℕ, n * p ^ k ≤ c * p ^ (k * D.h) ∧
      (floorChainData D).kg * p ^ (k * D.h) ≤ kap p (floorLevelSubgroup D k) N + (floorChainData D).kg * n ∧
      rkRad p (floorChainData D) * p ^ (k * D.h) + 1 ≤
        finrank ℂ_[p] (Rad p (floorLevelSubgroup D k) N) + p ^ (k * D.h) + rkRad p (floorChainData D) * n

theorem levelRankBounds_holds [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (hOk : FloorSatisfiesDuality p) (hGen : Gen_Cut p) (hShp : Shp_Cut p) (hp : p ≠ 2) (hF : ProP p F)
    {W N : Subgroup F} (hW : IsOpen (W : Set F)) (hNW : N ≤ W) (hN : ∀ v ∈ W, ∀ y ∈ N, v * y * v⁻¹ ∈ N)
    (D : KillingFloorOfRankTwoLe p W N) : LevelRankBounds D := by
  classical
  have hO : (floorChainData D).Ok := (hOk F W N D.g D.h D.s D.ab D.ψ hF hW D.sys D.chr fun y _ hy => D.kill y hy).1
  obtain ⟨hS, -⟩ := hShp F W N D.g D.h D.s D.ab D.ψ hp D.two hF hW D.sys D.chr hNW hN D.kill
  have hG1 := (hGen _ hO).1
  obtain ⟨c, hc⟩ := generic_rank_mul_pow_le_finsum_level hGen _ hO
  have hL := fun k => hS (floorLevelSubgroup D k) k (Lev p D.h k) (fun v hv => hv.1) (fun v hv hd => ⟨hv, hd⟩) (by
    ext ζ
    exact ⟨fun e => ⟨e, fun v hv => as_ev_th_lev e hv.2⟩, fun e => e.1⟩)
  refine ⟨fun M k hM hk => ?_, fun k => by rw [← (hL k).2.1, as_lev_card], c, fun k => ?_⟩
  · obtain ⟨hf, h1, h2, -⟩ := hS M k _ hM (fun v hv hd => hk ⟨hv, hd⟩) rfl
    rw [h2, ← h1]
    exact finsum_mem_le_mul_ncard _ hf _ _ fun ζ hz => hG1 ζ ⟨k, hz.1⟩
  obtain ⟨-, -, h2, h3⟩ := hL k
  obtain ⟨n, a1, a2, a3⟩ := hc k
  rw [as_lev_card] at h3
  exact ⟨n, a1, a2.trans (Nat.add_le_add_right h2.ge _), succ_le_add_add_of_le_of_add_eq a3 h3⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
