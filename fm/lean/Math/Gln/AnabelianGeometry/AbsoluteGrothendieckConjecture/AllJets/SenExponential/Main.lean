import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.SenExponential.WeightZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.ModuleStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open AbsoluteGrothendieck.IwasawaAlgebraModules (TT)

theorem matrixEnd_subIntScalarMatrix {I : Type} [Fintype I] [DecidableEq I] (Θ : I → I → ℂ_[p]) (w : ℤ) :
    TT p (subIntScalarMatrix p Θ w) = TT p Θ - (w : Module.End ℂ_[p] (I → ℂ_[p])) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  have h1 := infiniteMatrixMulVec_subIntScalarMatrix p Θ w v i
  rw [infiniteMatrixMulVec_eq_matrixFunLinearMap, infiniteMatrixMulVec_eq_matrixFunLinearMap] at h1
  refine h1.trans ?_
  rw [LinearMap.sub_apply, Module.End.intCast_apply, Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul]
  rfl

theorem senExponentialVectorsSpan_holds₂ : SenExponentialVectorsSpan p := by
  intro hp I _ _ H B Θ L hH hB hΘ hW
  have h1 := fun w : ℤ => derivOfCyclotomicTwist_holds p I H H B Θ w hH le_rfl hB hΘ
  choose H' ho hle hx using fun w : ℤ => mem_span_senExponentialVectors_weight_zero p hp hH (h1 w).1 (h1 w).2 L
  simp only [matrixEnd_subIntScalarMatrix] at hx
  set G : Set (I → ℂ_[p]) := {y | ∃ w : ℤ, ((TT p Θ - (w : Module.End ℂ_[p] (I → ℂ_[p]))) ^ L) y = 0 ∧
    ∀ σ ∈ H' w, semilinearMatrixAction p (repMatrixComplexPadic p (cyclotomicTwistRep p B w)) σ y = ∑ i ∈ Finset.range L,
      (padicLogLimit p (cyclotomicCharCp p σ) ^ i / (i.factorial : ℂ_[p])) •
        ((TT p Θ - (w : Module.End ℂ_[p] (I → ℂ_[p]))) ^ i) y} with hG
  have hGt : Submodule.span ℂ_[p] G = ⊤ := by
    rw [eq_top_iff, ← show _ = ⊤ from hW, Submodule.span_le]
    rintro x ⟨w, hw⟩
    refine Submodule.span_mono (fun y hy => ?_) (hx w x hw)
    exact ⟨w, hy⟩
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent ℂ_[p] G
  have : Finite b := hli.finite
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  choose w hw1 hw2 using fun a : Fin N => hb (e.symm a).2
  refine ⟨H ⊓ ⨅ a, H' (w a), N, fun a => e.symm a, w, ?_, inf_le_left, ?_, fun a => ⟨hw1 a, fun σ hσ => ?_⟩⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hH.inter (isOpen_iInter_of_finite fun a => ho _)
  · rw [← hGt, ← hsp]
    congr 1
    ext y
    exact ⟨fun ⟨a, h⟩ => h ▸ (e.symm a).2, fun h => ⟨e ⟨y, h⟩, by simp⟩⟩
  · have h2 := hw2 a σ (Subgroup.mem_iInf.1 hσ.2 a)
    have h3 : (fun i : I => ∑ j : I, padicIntToComplexPadic p (B σ i j) * σ • (e.symm a : I → ℂ_[p]) j) =
        cyclotomicCharCp p σ ^ w a • semilinearMatrixAction p (repMatrixComplexPadic p (cyclotomicTwistRep p B (w a))) σ (e.symm a) := by
      funext i
      simp only [semilinearMatrixAction, tsum_fintype, repMatrixComplexPadic, cyclotomicTwistRep, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
        padicIntToComplexPadic, map_mul, map_inertiaCyclotomicChar_zpow, Finset.mul_sum, ← mul_assoc,
        ← zpow_add₀ (chiC_ne0 p σ), add_neg_cancel, zpow_zero, one_mul]
    rw [h3, h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_div_assoc]
    rfl

end
end AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
