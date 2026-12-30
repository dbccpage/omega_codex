import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.RankOnFunctions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.FoxModuleRank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.FoxDataExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.MagnusDerivative

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime
open AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rk_of (hAN : MatrixFamilyRankLeTwo p) (hBAS : BasicProperties₂AtEveryPrime p) (hCYC : SenOperatorCyclicRelationAtEveryPrime p) (hFIB : foxFibresAtTorsionPoints p) : NilpotentPartRankLeTwoAtEveryPrime p := by
  intro B c T hT hc hTw
  have hp2 : 2 ≤ p := c.hyp.1.1
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hB := hBAS B c T hT ⊤ ⟨inferInstance, by simp, le_top⟩
  have hHm := (hCYC B c T hT hc).1
  obtain ⟨h, b, a, U, rh, s, π, hF⟩ := rk_ex p c hc
  obtain ⟨-, C0, hC0⟩ := existsBoundedActionDerivative_holds_atEveryPrime p hp3 B.H0 a U hF.mod
  obtain ⟨T0, hM0, -, hD0⟩ := hC0 0
  obtain ⟨μ, hμ, hT1, hT2⟩ := rk_read p hp2 c hF T0 hM0 hD0 T hT
  set P := senMatrixConstTerm p T0 with hP
  have hun := rk_uniq p hμ hF.free
  have hHH := fun r => hHm _ (rk_H_hom p hμ r)
  have hPol : ∀ r, rk_H p μ r ∈ Pol p (⊤ : Subgroup c.F) 2 := fun r => by
    have h1 := (hB.ext _ (hHH r)).1
    have h2 : xt p ⊤ 1 (fun v : (⊤ : Subgroup c.F) => rk_H p μ r v) = rk_H p μ r := funext fun y => by simp [xt]
    rwa [h2] at h1
  have hE : ∀ k : ℤ, ∀ φ ∈ WeightHomSpan p c.ρ ⊤ k, (fun i => φ (b i)) ᵥ* P = (k : ℂ_[p]) • fun i => φ (b i) := by
    intro k φ hφ
    funext i
    have h1 := hB.wt 2 k φ hφ _ (hPol fun i => φ (b i)) (fun v => (hun φ ((hB.sub k).2 φ hφ).1 v).symm) (b i)
    rwa [hT1, rk_H_b p hμ] at h1
  have hPP : P * P = P := by
    have key : ∀ r : Fin h → ℂ_[p], r ᵥ* (P * P) = r ᵥ* P := by
      intro r
      obtain ⟨φ0, h0, φ1, h1, e⟩ := hB.dec _ (hHH r)
      have hr : r = (fun i => φ0 (b i)) + fun i => φ1 (b i) := funext fun i => by
        rw [← rk_H_b p hμ r i]
        exact congrFun e (b i)
      have e0 := hE 0 φ0 h0
      have e1 := hE 1 φ1 h1
      simp only [Int.cast_zero, zero_smul, Int.cast_one, one_smul] at e0 e1
      rw [← vecMul_vecMul, hr, add_vecMul, e0, e1, zero_add, e1]
    ext i j
    simpa using congrFun (key (Pi.single i 1)) j
  obtain ⟨φA, hφA⟩ := foxModule_rank_le_two p hAN hFIB c hp2 hc hTw hF T0 hM0 hD0 hPP
  refine ⟨fun v => rk_H p μ (-(φA ᵥ* P)) v, hB.tw 2 1 _ (hHH _) _ (hPol _) (fun _ => rfl) fun v => ?_,
    fun φ hφ => ?_⟩
  · rw [hT1, neg_vecMul, vecMul_vecMul, hPP]
    simp
  set y : Fin h → ℂ_[p] := fun i => φ (b i) with hy
  have hy0 : y ᵥ* P = 0 := by simpa using hE 0 φ hφ
  obtain ⟨hx, hrk⟩ := hφA y hy0
  set x : Fin h → ℂ_[p] := fun i => s i * y (π i) with hxdef
  set D := firstOrderMatrixCombination p (sharpRootEpsilonSubOneAtEveryPrime p hp2 0) T0 y with hD
  obtain ⟨n1, n2, hn⟩ := rk_two _ hrk
  refine ⟨fun v => rk_H p μ n1 v, fun v => rk_H p μ n2 v, fun κ hκ f hf => ?_⟩
  set kk : Fin h → ℂ_[p] := fun i => κ (b i) with hkk
  have hk1 : kk ᵥ* P = kk := by simpa using hE 1 κ hκ
  obtain ⟨a1, a2, ha⟩ := hn kk
  have hφu := hun φ ((hB.sub 0).2 φ hφ).1
  have hκu := hun κ ((hB.sub 1).2 κ hκ).1
  have hdiff : isContinuousHomToCp p ⊤ fun v : (⊤ : Subgroup c.F) => f v - rk_Q p μ y kk v := by
    refine ⟨(hf.1.1.sub (rk_Q_cont p hμ y kk)).comp continuous_subtype_val, fun u v => ?_⟩
    have h1 := hf.2.2 u v
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h1
    rw [hφu u, hκu v] at h1
    simp only [Subgroup.coe_mul, rk_Q_mul p hμ]
    linear_combination h1
  obtain ⟨r, hr⟩ : ∃ r, f = rk_Q p μ y kk + rk_H p μ r := ⟨_, funext fun v => by
    have := hun _ hdiff ⟨v, Subgroup.mem_top v⟩
    rw [Pi.add_apply, ← this]
    ring⟩
  have hNN : NN p T f = rk_H p μ (kk ᵥ* (D * P)) := by
    have h1 : T f - f = rk_H p μ (kk ᵥ* D + r ᵥ* P - r) := by
      rw [hr, map_add, hT1, hT2 y kk hy0 hk1, rk_H_sub, rk_H_add]
      ring
    rw [NN, h1, hT1, sub_vecMul, add_vecMul, vecMul_vecMul, vecMul_vecMul, hPP, add_sub_cancel_right]
  have o1 : om p (taAtEveryPrime c) (tbAtEveryPrime c) φ κ = kk ⬝ᵥ x := hF.auxiliaryForm φ κ
  have o2 : om p (taAtEveryPrime c) (tbAtEveryPrime c) φ (fun v => rk_H p μ (-(φA ᵥ* P)) v) = -(φA ⬝ᵥ x) := by
    rw [hF.auxiliaryForm]
    simp only [rk_H_b p hμ]
    show (-(φA ᵥ* P)) ⬝ᵥ x = _
    rw [neg_dotProduct, ← dotProduct_mulVec, hx]
  have hrow : kk ᵥ* (D * P) - (kk ⬝ᵥ x) • (-(φA ᵥ* P)) + (-(φA ⬝ᵥ x)) • kk = a1 • n1 + a2 • n2 := by
    rw [← ha, ← vecMul_vecMul kk (P * _) P, ← vecMul_vecMul kk P, hk1, vecMul_sub, vecMul_add, vecMul_smul,
      vecMul_one, vecMul_vecMulVec, sub_vecMul, add_vecMul, smul_vecMul, smul_vecMul, hk1, vecMul_vecMul]
    simp [sub_eq_add_neg]
  refine ⟨a1, a2, fun v => ?_⟩
  have h2 := congrFun (congrArg (rk_H p μ) hrow) v
  simp only [rk_H_add, rk_H_sub, rk_H_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
  rw [hNN, o1, o2, hκu v]
  exact h2

end

end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime
