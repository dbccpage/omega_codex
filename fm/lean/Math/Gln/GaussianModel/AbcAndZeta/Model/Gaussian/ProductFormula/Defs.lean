import Gln.ForMathlib.NumberField.House.MatrixRowNorm
import Gln.ForMathlib.NumberField.Prime.Weight
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Rank.DilationSlope

open Finset Real NumberField IsDedekindDomain Discrete ValuedModule

noncomputable section

namespace Gaussian

variable {K : Type} [Field K] [NumberField K]

variable (K) in
@[ext] structure RankFamily : Type 1 where
  scale : NNReal
  rank : GaussianRank K
  rankAt (𝔭 : HeightOneSpectrum (𝓞 K)) : GaussianRank (𝓞 (AlgebraicClosure K))
  hasOrderGE (𝔭) (a : 𝓞 K) :
    HasOrderGE ((rankAt 𝔭).dilationSlope scale) (algebraMap _ _ a) (𝔭.ord (a : K))
  dilationSlope_le (𝔭) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (𝓞 K)) (p) :
    (rankAt 𝔭).dilationSlope scale (v.mapAlgebraMap _) p ≤
      rank.dilationSlope scale (v.mapAlgebraMap K) p

open GaussianRank in
def RankFamily.rotate (a : {a : Fin 2 → NNReal // a 0 ^ 2 + a 1 ^ 2 = 1}) (i : RankFamily K) :
    RankFamily K where
  scale := i.scale
  rank := i.rank.rotate a
  rankAt 𝔭 := (i.rankAt 𝔭).rotate a
  hasOrderGE 𝔭 x := by
    have order := i.hasOrderGE 𝔭 x
    simp only [HasOrderGE, dilationSlope_rotate] at order ⊢
    convert order <;> simp [funext_iff, Prod.ext_iff]
  dilationSlope_le 𝔭 := by simp [dilationSlope_rotate, i.dilationSlope_le]

theorem RankFamily.rotate_comm (a b) : (rotate (K := K) a).Commute (rotate b) := fun i => by
  have h₁ (a) (i : RankFamily K) : (i.rotate a).scale = i.scale := rfl
  have h₂ (a) (i : RankFamily K) : (i.rotate a).rank = i.rank.rotate a := rfl
  have h₃ (a) (i : RankFamily K) (𝔭) : (i.rotate a).rankAt 𝔭 = (i.rankAt 𝔭).rotate a := rfl
  refine RankFamily.ext ?_ ?_ (funext fun 𝔭 => ?_)
  · rw [h₁, h₁, h₁, h₁]
  · rw [h₂, h₂, h₂, h₂, i.rank.rotate_comm b a]
  · rw [h₃, h₃, h₃, h₃, (i.rankAt 𝔭).rotate_comm b a]

structure IsLocalDegreeFamily (J : LabelledMatrixFun K (PartitionProfile × ℝ))
    (Δ : HeightOneSpectrum (𝓞 K) → LabelledMatrixFun (𝓞 (AlgebraicClosure K))
      (PartitionProfile × ℝ)) :
    Prop extends IsGaussianDegree J where
  isConvexDegree : ∀ 𝔭, IsConvexDegree (Δ 𝔭)
  hasOrderGE : ∀ 𝔭 (a : 𝓞 K), HasOrderGE (Δ 𝔭) (algebraMap _ _ a) (𝔭.ord (a : K))
  le : ∀ 𝔭 {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)}, v.mulVec.Surjective → ∀ p,
    Δ 𝔭 (v.mapAlgebraMap _) p ≤ J (v.mapAlgebraMap K) p
  sum_defect_le : ∀ (P : Finset _) {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)},
    v.mulVec.Surjective → ∀ p,
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (J (v.mapAlgebraMap K) p - Δ 𝔭 (v.mapAlgebraMap _) p) ≤
      ∑ j, log (v.rowNorm j)

end Gaussian
