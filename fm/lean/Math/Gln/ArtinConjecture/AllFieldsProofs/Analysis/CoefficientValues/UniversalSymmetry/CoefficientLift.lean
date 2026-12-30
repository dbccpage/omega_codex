import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]

theorem coef_lift (P : Par N) (w : ℕ) (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N) (hw : ω.w = w) (x : GL (Fin N) K)
    (hx : x ∈ iwahoriSubgroup₈ K N) (hy : ω.y = mats x.val) :
    (∃ φ : GL (Fin N) K → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ φ = P.coef f ω) ∧
      ∃ ψ : GL (Fin N) K → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ ψ = P.hi w := by
  obtain ⟨b, rfl⟩ : ∃ b, idOrInverseTranspose P.o b = x := ⟨_, Circ.orient_orient₂ ..⟩
  have m' : idOrInverseTranspose P.o b⁻¹ ∈ iwahoriSubgroup₈ K N := by simpa
  obtain ⟨g, t⟩ := BoundaryVector.translate P m' f
  obtain rfl : ω = (BoundaryVector.om w).mul (idOrInverseTranspose P.o b) := AffinoidPoint.ext (by rw [hw]; simp [BoundaryVector.om]) (by rw [hy, BoundaryVector.om_mul_y_eq_mats hx])
  have e : P.coef f ((BoundaryVector.om w).mul (idOrInverseTranspose P.o b)) = fun k => P.coef g (BoundaryVector.om w) (k * b) := funext fun k => by
    rw [← mul_inv_cancel_right k b, t, inv_mul_cancel_right, AffinoidPoint.mul_mul _ (iwahori_le_monoid m') (iwahori_le_monoid hx), map_inv, inv_mul_cancel,
      show (BoundaryVector.om w : AffinoidPoint K N).mul 1 = BoundaryVector.om w from AffinoidPoint.ext (by simp) ((BoundaryVector.om_mul_y_eq_mats (one_mem _)).trans (funext fun _ => by simp [mats, BoundaryVector.om]))]
  exact ⟨⟨fun k => BoundaryVector.cf P w g (k * b), funext fun k => BoundaryVector.map_integralCoef_eq_coef.trans (congrFun e k).symm⟩,
    ⟨BoundaryVector.cf P w (BoundaryVector.tp K P), funext fun k => BoundaryVector.map_integralCoef_eq_coef.trans (congrFun BoundaryVector.coef_top_eq_highest k)⟩⟩

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
