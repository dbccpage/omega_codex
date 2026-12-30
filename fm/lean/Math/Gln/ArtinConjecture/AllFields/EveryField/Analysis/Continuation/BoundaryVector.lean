import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.DominantCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Main
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}

theorem Par.sym (P : Par N) (hS : S.IsUniv) {h a} (H : P.Holds F h a) : ∀ᶠ y in farOn ℂ_[p] 𝔈 S P.s P.big,
    ∀ (w : ℕ) (f) (ω : AffinoidPoint K N), ω.w = w → ∀ x ∈ iwahoriSubgroup₈ K N, ω.y = mats x.val → ∀ φ ψ : GL (Fin N) K → NormalClosureIntegers K,
    algebraMap _ ℂ_[p] ∘ φ = P.coef f ω → algebraMap _ ℂ_[p] ∘ ψ = P.hi w → ∀ α β γ,
    let l := mu F (!P.s) S (NormalClosureIntegers K) (algebraMap _ _ ∘ (nearCen N F h).indicator ψ) β
    E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (l * mu F P.s S (NormalClosureIntegers K) (algebraMap _ _ ∘ φ) α) y.2 * tn F P.s (P.hi w) y.1 γ =
      E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (l * mu F P.s S (NormalClosureIntegers K) (algebraMap _ _ ∘ ψ) γ) y.2 * tn F P.s (P.coef f ω) y.1 α := by
  refine eventually_inf_principal.2 ((BoundaryVector.main hS H).mono fun y main k w f ω hw x m hy φ ψ hφ hψ α β γ => ?_)
  obtain ⟨b, rfl⟩ : ∃ b, idOrInverseTranspose P.o b = x := ⟨_, Circ.orient_orient₂ ..⟩
  have m' : idOrInverseTranspose P.o b⁻¹ ∈ iwahoriSubgroup₈ K N := by simpa
  obtain ⟨g, t⟩ := BoundaryVector.translate P m' f
  obtain rfl : ω = (BoundaryVector.om w).mul (idOrInverseTranspose P.o b) := AffinoidPoint.ext (by simpa) (by rw [hy, BoundaryVector.om_mul_y_eq_mats m])
  have e : P.coef f ((BoundaryVector.om w).mul (idOrInverseTranspose P.o b)) = fun k => P.coef g (BoundaryVector.om w) (k * b) := funext fun k => by
    rw [← mul_inv_cancel_right k b, t, inv_mul_cancel_right, AffinoidPoint.mul_mul _ (iwahori_le_monoid m') (iwahori_le_monoid m), map_inv, inv_mul_cancel,
      show (BoundaryVector.om w : AffinoidPoint K N).mul 1 = BoundaryVector.om w from AffinoidPoint.ext (by simp) ((BoundaryVector.om_mul_y_eq_mats (one_mem _)).trans (funext fun _ => by simp [mats, BoundaryVector.om]))]
  obtain rfl : φ = fun k => BoundaryVector.cf P w g (k * b) := funext fun k => BoundaryVector.inj ((congrFun (hφ.trans e) k).trans BoundaryVector.map_integralCoef_eq_coef.symm)
  obtain rfl : ψ = BoundaryVector.cf P w (BoundaryVector.tp K P) := funext fun k => BoundaryVector.inj (by rw [BoundaryVector.map_integralCoef_eq_coef, BoundaryVector.coef_top_eq_highest, ← hψ]; rfl)
  simpa only [BoundaryVector.doubleMeasure_product_eq_mul S H m, BoundaryVector.doubleMeasure_product_eq_mul (b := 1) S H (by simp), BoundaryVector.tv, mul_one, BoundaryVector.coef_top_eq_highest, e] using main k.1 k.2 b m α β γ w g (BoundaryVector.tp K P)

end ArtinAllFields.EF.An
