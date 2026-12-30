import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.DifferentiableEvaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def jetMultiIndex {h : ℕ} (t : Fin (h + 1)) : Fin h →₀ ℕ :=
  Fin.cases 0 (fun l => Finsupp.single l 1) t

def jetBasisIndex {h R : ℕ} (x : Fin (R * (h + 1))) : Fin R × (Fin h →₀ ℕ) :=
  ((finProdFinEquiv.symm x).1, jetMultiIndex (finProdFinEquiv.symm x).2)

theorem jetMultiIndex_zero {h : ℕ} : jetMultiIndex (0 : Fin (h + 1)) = 0 := by
  simp [jetMultiIndex]

theorem jetMultiIndex_succ {h : ℕ} (l : Fin h) : jetMultiIndex l.succ = Finsupp.single l 1 := by
  simp [jetMultiIndex]

theorem jetMultiIndex_inj {h : ℕ} : Function.Injective (jetMultiIndex (h := h)) := by
  intro s t hst
  induction s using Fin.cases with
  | zero =>
    induction t using Fin.cases with
    | zero => rfl
    | succ l =>
      rw [jetMultiIndex_zero, jetMultiIndex_succ] at hst
      exact absurd hst.symm (by simp)
  | succ l =>
    induction t using Fin.cases with
    | zero =>
      rw [jetMultiIndex_zero, jetMultiIndex_succ] at hst
      exact absurd hst (by simp)
    | succ l' =>
      rw [jetMultiIndex_succ, jetMultiIndex_succ] at hst
      rw [(Finsupp.single_left_inj one_ne_zero).1 hst]

theorem jetMultiIndex_deg {h : ℕ} (t : Fin (h + 1)) : (jetMultiIndex t).degree ≤ 1 := by
  induction t using Fin.cases with
  | zero => simp [jetMultiIndex_zero]
  | succ l => simp [jetMultiIndex_succ]

theorem two_le_degree_of_not_mem_range_jetMultiIndex {h : ℕ} {M : Fin h →₀ ℕ} (hM : M ∉ Set.range (jetMultiIndex (h := h))) :
    2 ≤ M.degree := by
  by_contra hlt
  have hlt : M.degree < 2 := by omega
  apply hM
  rcases (Nat.lt_succ_iff.1 hlt).lt_or_eq with h0 | h1
  · refine ⟨0, ?_⟩
    rw [jetMultiIndex_zero]
    exact ((Finsupp.degree_eq_zero_iff M).1 (by omega)).symm
  · have hne : M ≠ 0 := by
      rintro rfl
      simp at h1
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hne
    have hk0 : M k ≠ 0 := by simpa using hk
    have hkle := Finsupp.le_degree k M
    have hk1 : M k = 1 := by omega
    refine ⟨k.succ, ?_⟩
    rw [jetMultiIndex_succ]
    have hle : Finsupp.single k 1 ≤ M := by
      rw [Finsupp.single_le_iff]
      omega
    have hsum := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, h1] at hsum
    have h0 : (M - Finsupp.single k 1).degree = 0 := by omega
    rw [Finsupp.degree_eq_zero_iff, tsub_eq_zero_iff_le] at h0
    exact le_antisymm hle h0

theorem jetBasisIndex_inj {h R : ℕ} : Function.Injective (jetBasisIndex (h := h) (R := R)) := by
  intro x y hxy
  simp only [jetBasisIndex, Prod.mk.injEq] at hxy
  apply finProdFinEquiv.symm.injective
  exact Prod.ext hxy.1 (jetMultiIndex_inj hxy.2)

theorem jetBasisIndex_deg {h R : ℕ} (x : Fin (R * (h + 1))) : (jetBasisIndex x).2.degree ≤ 1 :=
  jetMultiIndex_deg _

theorem coeff_mul_prod_pow_eq_zero_of_degree_lt {h : ℕ} {K : Type} [CommRing K] (f : MvPowerSeries (Fin h) K)
    (g : Fin h → MvPowerSeries (Fin h) K) (hg : ∀ k, constantCoeff (g k) = 0)
    {L M : Fin h →₀ ℕ} (hLM : L.degree < M.degree) :
    coeff L (f * ∏ k, g k ^ M k) = 0 := by
  apply coeff_of_lt_order
  have h1 : (M.degree : ℕ∞) ≤ (∏ k, g k ^ M k).order := by
    refine le_trans ?_ (le_order_prod _ _)
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
    exact Finset.sum_le_sum fun k _ => le_order_pow_of_constantCoeff_eq_zero _ (hg k)
  calc (L.degree : ℕ∞) < M.degree := by exact_mod_cast hLM
    _ ≤ (∏ k, g k ^ M k).order := h1
    _ ≤ f.order + (∏ k, g k ^ M k).order := le_add_self
    _ ≤ _ := le_order_mul

def firstJetMap {h R : ℕ} (c : ℂ_[p]) :
    (Fin R × (Fin h →₀ ℕ) → ℂ_[p]) →ₗ[ℂ_[p]] (Fin (R * (h + 1)) → ℂ_[p]) where
  toFun v x := v (jetBasisIndex x) * (c ^ (jetBasisIndex x).2.degree)⁻¹
  map_add' v w := by
    funext x
    simp [add_mul]
  map_smul' r v := by
    funext x
    simp [mul_assoc]

theorem firstJetMap_apply {h R : ℕ} (c : ℂ_[p]) (v : Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (x : Fin (R * (h + 1))) :
    firstJetMap c v x = v (jetBasisIndex x) * (c ^ (jetBasisIndex x).2.degree)⁻¹ := rfl

def firstJetAction {h R : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) :
    padicInertiaSubgroup p → Fin (R * (h + 1)) → Fin (R * (h + 1)) → ℂ_[p] :=
  fun σ x y => (rankOneBaseCp p).ι (coeff (jetBasisIndex x).2
    (U σ (jetBasisIndex x).1 (jetBasisIndex y).1 * ∏ k, galoisSubstSeries p a σ k ^ (jetBasisIndex y).2 k))

theorem firstJetMap_rho (hp2 : p ≠ 2) {h R : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (n : ℕ) (hc : sharpRootEpsilonSubOne p hp2 n ≠ 0)
    (σ : padicInertiaSubgroup p) (v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]) :
    firstJetMap (sharpRootEpsilonSubOne p hp2 n) (semilinearMatrixAction p (rescaledActionMatrix p hp2 a U n) σ v) =
      semilinearMatrixAction p (firstJetAction a U) σ (firstJetMap (sharpRootEpsilonSubOne p hp2 n) v) := by
  have hcn : sharpRadiusElement p (cpTiltData p hp2) (epsilonSubOne p hp2) n = sharpRootEpsilonSubOne p hp2 n := rfl
  rw [semilinearMatrixAction_eq_sum]
  funext x
  rw [firstJetMap_apply]
  unfold semilinearMatrixAction
  rw [← tsum_mul_right, tsum_eq_sum (s := Finset.univ.image jetBasisIndex)]
  · rw [Finset.sum_image (fun y _ y' _ hyy' => jetBasisIndex_inj hyy')]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [firstJetMap_apply]
    show untiltCocycleMatrix p (cpTiltData p hp2) a U (epsilonSubOne p hp2) n σ (jetBasisIndex x) (jetBasisIndex y) *
        σ • v (jetBasisIndex y) * (sharpRootEpsilonSubOne p hp2 n ^ (jetBasisIndex x).2.degree)⁻¹ =
      firstJetAction a U σ x y * σ • (v (jetBasisIndex y) * (sharpRootEpsilonSubOne p hp2 n ^ (jetBasisIndex y).2.degree)⁻¹)
    have key : σ • (v (jetBasisIndex y) * (sharpRootEpsilonSubOne p hp2 n ^ (jetBasisIndex y).2.degree)⁻¹) =
        σ • v (jetBasisIndex y) * ((σ • sharpRootEpsilonSubOne p hp2 n) ^ (jetBasisIndex y).2.degree)⁻¹ := by
      have e0 : ∀ t : ℂ_[p], σ • t = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ t :=
        fun _ => rfl
      rw [e0, e0, e0, map_mul, map_inv₀, map_pow]
    rw [untiltCocycleMatrix_apply, hcn, key]
    unfold firstJetAction
    have hcx : sharpRootEpsilonSubOne p hp2 n ^ (jetBasisIndex x).2.degree ≠ 0 := pow_ne_zero _ hc
    calc _ = (sharpRootEpsilonSubOne p hp2 n ^ (jetBasisIndex x).2.degree * (sharpRootEpsilonSubOne p hp2 n ^ (jetBasisIndex x).2.degree)⁻¹) *
          ((rankOneBaseCp p).ι (coeff (jetBasisIndex x).2 (U σ (jetBasisIndex x).1 (jetBasisIndex y).1 *
            ∏ k, galoisSubstSeries p a σ k ^ (jetBasisIndex y).2 k)) * (σ • v (jetBasisIndex y) *
            ((σ • sharpRootEpsilonSubOne p hp2 n) ^ (jetBasisIndex y).2.degree)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hcx, one_mul]
  · intro y hy
    obtain ⟨j, M⟩ := y
    have hM : M ∉ Set.range (jetMultiIndex (h := h)) := by
      rintro ⟨t, rfl⟩
      apply hy
      refine Finset.mem_image.2 ⟨finProdFinEquiv (j, t), Finset.mem_univ _, ?_⟩
      simp [jetBasisIndex]
    have hdeg : (jetBasisIndex x).2.degree < M.degree := by
      have := jetBasisIndex_deg x
      have := two_le_degree_of_not_mem_range_jetMultiIndex hM
      omega
    show untiltCocycleMatrix p (cpTiltData p hp2) a U (epsilonSubOne p hp2) n σ (jetBasisIndex x) (j, M) *
        σ • v (j, M) * (sharpRootEpsilonSubOne p hp2 n ^ (jetBasisIndex x).2.degree)⁻¹ = 0
    rw [untiltCocycleMatrix_apply, coeff_mul_prod_pow_eq_zero_of_degree_lt _ _ (galoisSubstSeries_const a σ) hdeg]
    simp

theorem firstJetMap_le {h R : ℕ} (c : ℂ_[p]) {v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]} (hv : tendstoZeroCofinite p v)
    (x : Fin (R * (h + 1))) : ‖firstJetMap c v x‖ ≤ (1 + ‖c‖⁻¹) * vectorSupNorm p v := by
  rw [firstJetMap_apply, norm_mul, mul_comm]
  refine mul_le_mul ?_ (op_le_vnorm hv _) (norm_nonneg _) (by positivity)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (jetBasisIndex_deg x) with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    simp

def firstJetLift {h R : ℕ} (c : ℂ_[p]) (y : Fin (R * (h + 1)) → ℂ_[p]) :
    Fin R × (Fin h →₀ ℕ) → ℂ_[p] :=
  fun b => ∑ x, if jetBasisIndex x = b then y x * c ^ (jetBasisIndex x).2.degree else 0

theorem firstJetMap_lift {h R : ℕ} {c : ℂ_[p]} (hc : c ≠ 0) (y : Fin (R * (h + 1)) → ℂ_[p]) :
    firstJetMap c (firstJetLift c y) = y := by
  funext x
  rw [firstJetMap_apply]
  unfold firstJetLift
  rw [Finset.sum_eq_single x]
  · rw [if_pos rfl, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc), mul_one]
  · intro x' _ hx'
    rw [if_neg (fun h => hx' (jetBasisIndex_inj h))]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

theorem firstJetLift_c0 {h R : ℕ} (c : ℂ_[p]) (y : Fin (R * (h + 1)) → ℂ_[p]) :
    tendstoZeroCofinite p (firstJetLift c y) :=
  op_c0_fin (Set.range jetBasisIndex) (Set.finite_range _) fun b hb => by
    unfold firstJetLift
    exact Finset.sum_eq_zero fun x _ => if_neg fun h => hb ⟨x, h⟩

theorem firstJetMap_single {h R : ℕ} (c c' : ℂ_[p]) (j : Fin R) :
    firstJetMap c (Pi.single (j, (0 : Fin h →₀ ℕ)) (1 : ℂ_[p])) =
      firstJetMap c' (Pi.single (j, (0 : Fin h →₀ ℕ)) (1 : ℂ_[p])) := by
  funext x
  rw [firstJetMap_apply, firstJetMap_apply]
  by_cases hx : jetBasisIndex x = (j, 0)
  · rw [hx]
    simp
  · rw [Pi.single_eq_of_ne hx]
    simp

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
