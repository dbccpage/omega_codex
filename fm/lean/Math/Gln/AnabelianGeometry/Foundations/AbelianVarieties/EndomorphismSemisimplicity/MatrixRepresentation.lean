import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.DivisibleMatrices

noncomputable section

open Classical

namespace PadicSections.G.EndomorphismAlgebraLemma

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians Matrix

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem alg (hMx1 : TorsionMapsHaveIntegralMatrices) (hRk : HomFinitelyGeneratedIntegral) (hHm : HomClosedUnderOperations) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {l : ℕ} [Fact l.Prime] {ζ : ℕ → Ω} {n : Type} [Fintype n]
    {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} {Ψ : Matrix n n ℤ_[l]} {r : ℕ} {Ef : Fin r → IntermediateField k Ω}
    {z : Fin r → T.M} (hlp : l ≠ p) (hGc : PointsGenerateAfterReduction k T Ef z) (hTl : IsTorsionBasisWithWeilPairing l T ζ ι Ψ) :
    ∃ mat : (ThetaQuotientGroup T →+ ThetaQuotientGroup T) → Matrix n n ℚ_[l],
      (∀ u, Mx ι ι u (mat u)) ∧ (∀ u a, Mx ι ι u a → a = mat u) ∧
      (∀ u w, mat (u + w) = mat u + mat w) ∧ (∀ u w, mat (w.comp u) = mat w * mat u) ∧
      mat (AddMonoidHom.id _) = 1 ∧
      (∀ u w, u ∈ Hom k T T → w ∈ Hom k T T → mat u = mat w → u = w) ∧
      (∀ (s : ℕ) (u : Fin s → (ThetaQuotientGroup T →+ ThetaQuotientGroup T)), (∀ i, u i ∈ Hom k T T) → LinearIndependent ℤ u →
        LinearIndependent ℚ_[l] (fun i => mat (u i))) := by
  have hRk' := hRk p K k Ω hp hU h h T T hT hT l ζ n n ι ι Ψ Ψ r Ef z hlp hGc hTl hTl
  obtain ⟨hι, hιr, -⟩ := hTl
  have hex := fun u => PadicSections.G.HomMatrixExistence.existsUnique_integral_torsionMatrix hMx1 ι ι hι hι hιr u
  let mat : (ThetaQuotientGroup T →+ ThetaQuotientGroup T) → Matrix n n ℚ_[l] := fun u => Classical.choose (hex u).1.exists
  have hmat : ∀ u, Mx ι ι u (mat u) := fun u => Classical.choose_spec (hex u).1.exists
  have uniq : ∀ u a, Mx ι ι u a → a = mat u := fun u a ha => (hex u).1.unique ha (hmat u)
  have hmadd : ∀ u w, mat (u + w) = mat u + mat w := fun u w =>
    (uniq _ _ (PadicSections.G.HomMatrixExistence.isTorsionMatrix_add (hmat u) (hmat w))).symm
  have hHm0 := hHm p K k Ω hp hU h h h T T T hT hT hT
  refine ⟨mat, hmat, uniq, hmadd, ?_, ?_, ?_, ?_⟩
  · intro u w
    refine (uniq _ _ ?_).symm
    intro x
    rw [AddMonoidHom.comp_apply, hmat u x, hmat w, Matrix.mulVec_mulVec]
  · refine (uniq _ _ ?_).symm
    intro x
    rw [Matrix.one_mulVec]; rfl
  · intro u w hu hw he
    have hsub : u - w ∈ Hom k T T := by
      rw [sub_eq_add_neg]; exact (hHm0.1 u hu (-w) (hHm0.1 w hw w hw).2).1
    have h0 : Mx ι ι (u - w) 0 := by
      have := PadicSections.G.HomMatrixExistence.isTorsionMatrix_add (hmat u) (PadicSections.G.HomMatrixExistence.isTorsionMatrix_neg (hmat w))
      rw [he, add_neg_cancel, ← sub_eq_add_neg] at this
      exact this
    exact sub_eq_zero.1 (hRk'.2.1 _ hsub h0)
  · intro s u hu hind
    exact hRk'.2.2.2 s u (fun i => mat (u i)) (fun i => ⟨hu i, hmat _⟩) hind

end PadicSections.G.EndomorphismAlgebraLemma
