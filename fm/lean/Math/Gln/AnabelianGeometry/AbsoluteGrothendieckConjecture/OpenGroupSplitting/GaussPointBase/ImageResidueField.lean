import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.ImageField

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (P : gaussFieldModel p d) (K : IntermediateField (completedMaxUnramified p) ℂ_[p])
  [FiniteDimensional (completedMaxUnramified p) K]

theorem exists_norm_aeval_lt_one_imageField (Q : Polynomial (imageField P K)) (hm : Q.Monic) (hd : 0 < Q.natDegree)
    (hc : ∀ i, ‖(Q.coeff i : P.Cl.F.Cp)‖ ≤ 1) :
    ∃ x ∈ imageField P K, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x Q‖ < 1 := by
  let e := imageFieldEquiv P K
  have he : ∀ z : K, ((e z : imageField P K) : P.Cl.F.Cp) = P.PadicComplexEmbeddingPart.io (z : ℂ_[p]) :=
    fun z => rfl
  let Q0 : Polynomial K := Q.map (e.symm : imageField P K →+* K)
  have hQ : Q0.map (e : K →+* imageField P K) = Q := by
    simp only [Q0, Polynomial.map_map, ← RingEquiv.coe_ringHom_trans, RingEquiv.symm_trans_self]
    exact Polynomial.map_id
  have hQ0m : Q0.Monic := hm.map _
  have hQ0d : 0 < Q0.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective e.symm.injective]; exact hd
  have hQ0c : ∀ i, ‖(Q0.coeff i : ℂ_[p])‖ ≤ 1 := by
    intro i
    rw [← P.PadicComplexEmbeddingPart.io_norm, ← he, Polynomial.coeff_map]
    simpa using hc i
  obtain ⟨x0, hx0K, hx0, hx0P⟩ := exists_norm_aeval_lt_one_finiteExt K Q0 hQ0m hQ0d hQ0c
  refine ⟨P.PadicComplexEmbeddingPart.io x0, io_mem_imageField P K x0 hx0K, by rw [P.PadicComplexEmbeddingPart.io_norm]; exact hx0, ?_⟩
  have hcomp : ((imageField P K).subtype).comp (e : K →+* imageField P K) =
      P.PadicComplexEmbeddingPart.io.comp (algebraMap K ℂ_[p]) := by
    ext z; rfl
  have key : Polynomial.aeval (P.PadicComplexEmbeddingPart.io x0) Q = P.PadicComplexEmbeddingPart.io (Polynomial.aeval x0 Q0) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, ← hQ,
      Polynomial.eval₂_map]
    congr 1
  rw [key, P.PadicComplexEmbeddingPart.io_norm]
  exact hx0P

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
