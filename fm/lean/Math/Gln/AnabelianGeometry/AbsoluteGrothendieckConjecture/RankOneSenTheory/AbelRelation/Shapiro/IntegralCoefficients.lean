import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.FourierAnalysis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.LogDerivatives

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem torsionPointEvalRingHom_C {h n : ℕ} {z : Fin h → ℂ_[p]} (hz : isTorsionPointOfLevel p n z) (c : ℤ_[p]) :
    torsionPointEvalRingHom z hz (C c) = (rankOneBaseCp p).ι c := by
  show constantCoeff (taylorRingHom z (norm_lt_one_of_isTorsionPointOfLevel hz) (C c)) = _
  rw [taylorRingHom_apply, log_T_C, constantCoeff_C]

theorem range_closed : IsClosed (Set.range (rankOneBaseCp p).ι) :=
  ((AddMonoidHomClass.isometry_of_norm (rankOneBaseCp p).ι
    AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe).isUniformInducing.isComplete_range).isClosed

def levelTorsionPoint {h n : ℕ} (ζ : ℂ_[p]) (k : Fin h → ZMod (p ^ n)) : Fin h → ℂ_[p] :=
  fun i => rootOfUnityChar ζ (k i) - 1

def levelTorsionValues {h : ℕ} (n : ℕ) (ζ : ℂ_[p]) (f : padicIntMvPowerSeries p h) : (Fin h → ZMod (p ^ n)) → ℂ_[p] :=
  fun k => padicSeriesTaylorCoeff p (levelTorsionPoint ζ k) f 0

section

variable {h n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
include hζ

theorem isTorsionPointOfLevel_levelTorsionPoint (k : Fin h → ZMod (p ^ n)) : isTorsionPointOfLevel p n (levelTorsionPoint ζ k) := by
  intro i
  unfold levelTorsionPoint
  rw [add_sub_cancel, rootOfUnityChar_pow_N hζ]

def integralFourierSubring (h : ℕ) : Subring ((Fin h → ZMod (p ^ n)) → ℂ_[p]) where
  carrier := {V | ∀ a, discreteFourierCoeff ζ V a ∈ (rankOneBaseCp p).ι.range}
  zero_mem' := fun a => by
    refine ⟨0, ?_⟩
    unfold discreteFourierCoeff
    simp
  one_mem' := fun a => by
    classical
    have e1 : (1 : (Fin h → ZMod (p ^ n)) → ℂ_[p]) =
        fun k => ∑ b, (if b = 0 then (1 : ℂ_[p]) else 0) * rootOfUnityChar ζ (b ⬝ᵥ k) := by
      funext k
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        zero_dotProduct, rootOfUnityChar_zero hζ, Pi.one_apply]
    rw [e1, discreteFourierCoeff_of hζ]
    split_ifs
    · exact ⟨1, map_one _⟩
    · exact ⟨0, map_zero _⟩
  add_mem' := fun {V W} hV hW a => by
    obtain ⟨x, hx⟩ := hV a
    obtain ⟨y, hy⟩ := hW a
    refine ⟨x + y, ?_⟩
    unfold discreteFourierCoeff at hx hy ⊢
    rw [map_add, hx, hy, ← mul_add, ← Finset.sum_add_distrib]
    simp only [Pi.add_apply, add_mul]
  neg_mem' := fun {V} hV a => by
    obtain ⟨x, hx⟩ := hV a
    refine ⟨-x, ?_⟩
    unfold discreteFourierCoeff at hx ⊢
    rw [map_neg, hx, ← mul_neg, ← Finset.sum_neg_distrib]
    simp only [Pi.neg_apply, neg_mul]
  mul_mem' := fun {V W} hV hW a => by
    classical
    have e1 : V * W = fun k => ∑ a, (∑ b, discreteFourierCoeff ζ V b * discreteFourierCoeff ζ W (a - b)) *
        rootOfUnityChar ζ (a ⬝ᵥ k) := by
      funext k
      calc (V * W) k = (∑ b, discreteFourierCoeff ζ V b * rootOfUnityChar ζ (b ⬝ᵥ k)) *
            (∑ x, discreteFourierCoeff ζ W x * rootOfUnityChar ζ (x ⬝ᵥ k)) := by
            rw [Pi.mul_apply, ← discreteFourierCoeff_inv hζ V k, ← discreteFourierCoeff_inv hζ W k]
        _ = ∑ b, ∑ x, discreteFourierCoeff ζ V b * discreteFourierCoeff ζ W x * rootOfUnityChar ζ ((x + b) ⬝ᵥ k) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [add_dotProduct, rootOfUnityChar_add hζ]
            ring
        _ = ∑ b, ∑ a, discreteFourierCoeff ζ V b * discreteFourierCoeff ζ W (a - b) * rootOfUnityChar ζ (a ⬝ᵥ k) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            exact Fintype.sum_equiv (Equiv.addRight b) _ _ (fun x => by
              simp only [Equiv.coe_addRight, add_sub_cancel_right])
        _ = ∑ a, (∑ b, discreteFourierCoeff ζ V b * discreteFourierCoeff ζ W (a - b)) * rootOfUnityChar ζ (a ⬝ᵥ k) := by
            rw [Finset.sum_comm]
            simp only [Finset.sum_mul]
    rw [e1, discreteFourierCoeff_of hζ]
    exact Subring.sum_mem _ fun b _ => Subring.mul_mem _ (hV b) (hW (a - b))

theorem integralFourierSubring_const (x : ℤ_[p]) :
    (fun _ => (rankOneBaseCp p).ι x) ∈ integralFourierSubring hζ h := by
  classical
  intro a
  have e1 : (fun _ : Fin h → ZMod (p ^ n) => (rankOneBaseCp p).ι x) =
      fun k => ∑ b, (if b = 0 then (rankOneBaseCp p).ι x else 0) * rootOfUnityChar ζ (b ⬝ᵥ k) := by
    funext k
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      zero_dotProduct, rootOfUnityChar_zero hζ, mul_one]
  show discreteFourierCoeff ζ _ a ∈ _
  rw [e1, discreteFourierCoeff_of hζ]
  split_ifs
  · exact ⟨x, rfl⟩
  · exact ⟨0, map_zero _⟩

theorem integralFourierSubring_coord (i : Fin h) :
    (fun k : Fin h → ZMod (p ^ n) => rootOfUnityChar ζ (k i)) ∈ integralFourierSubring hζ h := by
  classical
  intro a
  have e1 : (fun k : Fin h → ZMod (p ^ n) => rootOfUnityChar ζ (k i)) =
      fun k => ∑ b, (if b = Pi.single i 1 then (1 : ℂ_[p]) else 0) * rootOfUnityChar ζ (b ⬝ᵥ k) := by
    funext k
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      single_dotProduct]
  show discreteFourierCoeff ζ _ a ∈ _
  rw [e1, discreteFourierCoeff_of hζ]
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

theorem integralFourierSubring_closed : IsClosed (integralFourierSubring hζ h : Set ((Fin h → ZMod (p ^ n)) → ℂ_[p])) := by
  have : (integralFourierSubring hζ h : Set ((Fin h → ZMod (p ^ n)) → ℂ_[p])) =
      ⋂ a, (fun V => discreteFourierCoeff ζ V a) ⁻¹' Set.range (rankOneBaseCp p).ι := by
    ext V
    simp only [Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [this]
  refine isClosed_iInter fun a => range_closed.preimage ?_
  unfold discreteFourierCoeff
  exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
    (continuous_apply k).mul continuous_const)

theorem levelTorsionValues_mem (f : padicIntMvPowerSeries p h) : levelTorsionValues n ζ f ∈ integralFourierSubring hζ h := by
  classical
  set F := MvPowerSeries.map (rankOneBaseCp p).ι f with hF
  let t : (Fin h →₀ ℕ) → (Fin h → ZMod (p ^ n)) → ℂ_[p] := fun J k =>
    coeff J F * ∏ i, (((J i).choose ((0 : Fin h →₀ ℕ) i) : ℕ) : ℂ_[p]) *
      levelTorsionPoint ζ k i ^ (J i - (0 : Fin h →₀ ℕ) i)
  have hsum : ∀ k, HasSum (fun J => t J k) (levelTorsionValues n ζ f k) := fun k => by
    obtain ⟨r, hr0, hr1, hzr⟩ := tay_rad (levelTorsionPoint ζ k)
      (norm_lt_one_of_isTorsionPointOfLevel (isTorsionPointOfLevel_levelTorsionPoint hζ k))
    have hs := summable_taylorCoeffAt_terms hr0 hzr (mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int f)) 0
    have : levelTorsionValues n ζ f k = taylorCoeffAt (levelTorsionPoint ζ k) F 0 := taylorSeries_apply_eq_taylorCoeffAt _ f 0
    rw [this]
    exact hs.hasSum
  have htend : Tendsto (fun s : Finset (Fin h →₀ ℕ) => ∑ J ∈ s, t J) atTop
      (𝓝 (levelTorsionValues n ζ f)) := by
    refine tendsto_pi_nhds.2 fun k => ?_
    have := (hsum k)
    simp only [Finset.sum_apply]
    exact this
  have hmem : ∀ J, t J ∈ integralFourierSubring hζ h := fun J => by
    have e1 : t J = (fun _ => (rankOneBaseCp p).ι (coeff J f)) *
        ∏ i, ((fun k : Fin h → ZMod (p ^ n) => rootOfUnityChar ζ (k i)) - 1) ^ (J i) := by
      funext k
      simp only [t, hF, coeff_map, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, Pi.sub_apply,
        Pi.one_apply, Finsupp.coe_zero, Pi.zero_apply, Nat.choose_zero_right, Nat.cast_one,
        one_mul, Nat.sub_zero, levelTorsionPoint]
    rw [e1]
    exact Subring.mul_mem _ (integralFourierSubring_const hζ _) (Subring.prod_mem _ fun i _ =>
      Subring.pow_mem _ (Subring.sub_mem _ (integralFourierSubring_coord hζ i) (Subring.one_mem _)) _)
  exact (integralFourierSubring_closed hζ).mem_of_tendsto htend
    (Eventually.of_forall fun s => Subring.sum_mem _ fun J _ => hmem J)

def torsionValueCoeff (f : padicIntMvPowerSeries p h) (a : Fin h → ZMod (p ^ n)) : ℤ_[p] :=
  Classical.choose (levelTorsionValues_mem hζ f a)

theorem torsionValueCoeff_spec (f : padicIntMvPowerSeries p h) (a : Fin h → ZMod (p ^ n)) :
    (rankOneBaseCp p).ι (torsionValueCoeff hζ f a) = discreteFourierCoeff ζ (levelTorsionValues n ζ f) a :=
  Classical.choose_spec (levelTorsionValues_mem hζ f a)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
