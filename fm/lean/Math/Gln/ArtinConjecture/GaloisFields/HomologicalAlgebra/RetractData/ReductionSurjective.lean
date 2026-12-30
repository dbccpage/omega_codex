import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.ReductionEquivariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ReductionSurjective

variable {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc : ℕ)

theorem coefficientReduction_surjective {a b : Ideal (LevelWeightDiamondAlgebra D c n)} (h : a ≤ b) : Function.Surjective (coefficientModuleReduction W0 h) :=
  LinearMap.rTensor_surjective _ (fun y => Ideal.Quotient.factor_surjective h y)

theorem exists_lift_coefficientReduction (k : ℕ) (y : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc)) :
    ∃ x : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc),
      ∀ g, y.1 g = coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) (x.1 g) := by
  choose s hs using coefficientReduction_surjective D c W0 n (freeIdeal_le_indexedIdeal D c n j k)
  let r : FiniteAdelicGL₁₁ D → FiniteAdelicGL₁₁ D := fun g => (QuotientGroup.mk g : FiniteAdelicGL₁₁ D ⧸ LevelSubgroup D n cc).out
  have hr : ∀ g, (r g)⁻¹ * g ∈ LevelSubgroup D n cc := fun g =>
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  let x : FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n (aFree D c n j) := fun g =>
    coefficientModuleRep D c W0 n (aFree D c n j) cc (⟨(r g)⁻¹ * g, hr g⟩ : LevelSubgroup D n cc)⁻¹ (s (y.1 (r g)))
  have hx : ∀ (u : LevelSubgroup D n cc) g,
      x (g * u) = coefficientModuleRep D c W0 n (aFree D c n j) cc u⁻¹ (x g) := by
    intro u g
    have e : r (g * u) = r g := by
      simp only [r]
      rw [QuotientGroup.mk_mul_of_mem g u.2]
    have e' : (⟨(r (g * u))⁻¹ * (g * u), hr _⟩ : LevelSubgroup D n cc) = ⟨(r g)⁻¹ * g, hr g⟩ * u :=
      Subtype.ext (by simp only [Subgroup.coe_mul, e, mul_assoc])
    simp only [x]
    rw [e', e, mul_inv_rev, map_mul]
    rfl
  refine ⟨⟨x, hx⟩, fun g => ?_⟩
  show y.1 g = coefficientModuleReduction W0 _ (coefficientModuleRep D c W0 n (aFree D c n j) cc _ (s (y.1 (r g))))
  rw [ArtinGaloisProofs.InverseLimitCochains.qM_coefficientModuleRep D c W0 n j cc k, hs]
  have h2 := y.2 ⟨(r g)⁻¹ * g, hr g⟩ (r g)
  simpa only [mul_inv_cancel_left] using h2

end ArtinGaloisProofs.ReductionSurjective

theorem ArtinGalois.Fam.redSurj_holds : ArtinGalois.Fam.RedSurj := by
  unfold ArtinGalois.Fam.RedSurj
  intro B D c W0 n j cc k _ q y'
  choose x hx using ArtinGaloisProofs.ReductionSurjective.exists_lift_coefficientReduction D c W0 n j cc k
  exact ⟨fun σ => x ((y' : (Fin q → GL (Fin D.N) D.K) →
    Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc)) σ), fun σ g => hx _ g⟩
