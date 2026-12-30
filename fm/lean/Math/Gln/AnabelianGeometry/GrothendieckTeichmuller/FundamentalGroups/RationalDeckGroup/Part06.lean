import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Centre
noncomputable section
open Classical Matrix
namespace PadicSections.GrothendieckTeichmullerTheory.R

private lemma affine_mul_eq (g : M2) (t : Fin 2 → ProfiniteIntegerRing₂) (h : M2) (r : Fin 2 → ProfiniteIntegerRing₂) :
    aff g t * aff h r = aff (g * h) (t ᵥ* h + r) := by
  unfold aff
  rw [fromBlocks_multiply]
  congr 1 <;> ext i j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

private lemma affine_one_zero₂ : aff 1 0 = 1 := by
  unfold aff
  rw [← fromBlocks_one]
  congr 1

private lemma affine_inj (g : M2) (t : Fin 2 → ProfiniteIntegerRing₂) (h : M2) (r : Fin 2 → ProfiniteIntegerRing₂) (e : aff g t = aff h r) :
    g = h ∧ t = r := by
  refine ⟨?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    simpa [aff, fromBlocks] using congrFun (congrFun e (Sum.inl i)) (Sum.inl j)
  · funext j
    simpa [aff, fromBlocks] using congrFun (congrFun e (Sum.inr ())) (Sum.inl j)

private lemma affine_eq_one_of_commute₂ (g : M2) (t : Fin 2 → ProfiniteIntegerRing₂)
    (h : ∀ s r, Commute (aff g t) (oo s r)) : aff g t = 1 := by
  apply affine_eq_one_of_commute g t
  · intro s
    have := (h 1 s).eq
    simpa [oo] using this
  · have := (h (-1) 0).eq
    simpa [oo] using this

theorem CO_of_Lib (L : BaseFacts) : UniformizationAuxStatement :=
  ⟨affine_mul_eq, affine_one_zero₂, affine_inj, affine_eq_one_of_commute₂⟩

end PadicSections.GrothendieckTeichmullerTheory.R
