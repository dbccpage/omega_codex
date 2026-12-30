import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityEquation.PartialDerivatives
namespace AbsoluteGrothendieck.DeterminantFactorization.AssociativityEquation
open MvPolynomial Matrix
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem as_van {d d' : ℕ} (e : GaussCompletion K d →+* GaussCompletion K d') (δ : GaussCompletion K d → GaussCompletion K d')
    (hc : Continuous δ) (ha : ∀ x y, δ (x + y) = δ x + δ y) (hm : ∀ x y, δ (x * y) = e x * δ y + e y * δ x)
    (hκ : ∀ c, δ (gaussCompletionConst K d c) = 0) (hth : ∀ j, δ (gaussCompletionVar K d j) = 0) (x : GaussCompletion K d) : δ x = 0 := by
  have hP : ∀ P : MvPolynomial (Fin (d + 1)) K, δ (toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d) P)) = 0 := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c =>
      have := hκ c
      rwa [gaussCompletionConst, RingHom.comp_apply,
        IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d), algebraMap_eq] at this
    | add P Q hP hQ => rw [RingHom.map_add, RingHom.map_add, ha, hP, hQ, add_zero]
    | mul_X P j hP =>
      have := hth j
      rw [gaussCompletionVar] at this
      rw [RingHom.map_mul, RingHom.map_mul, hm, hP, this, mul_zero, mul_zero, add_zero]
  refine isClosed_property (p := fun x => δ x = 0) denseRange_ι (isClosed_eq hc continuous_const)
    (fun f => ?_) x
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_fractionRing f
  have h1 := hm (toGaussCompletion K d f) (toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d) b))
  rw [← RingHom.map_mul, h, hP, hP, mul_zero, zero_add] at h1
  have h2 : e (toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d) b)) ≠ 0 :=
    fun h0 => algebraMap_fractionRing_mvPolynomial_ne_zero hb ((toGaussCompletion K d).injective (e.injective (h0.trans (by rw [RingHom.map_zero, RingHom.map_zero]))))
  exact (mul_eq_zero.1 h1.symm).resolve_left h2

def as_G (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) : as_S K (GaussCompletion K d) (d + 1) :=
  ⟨gaussCompletionConst K d, gaussCompletionVar K d, gaussCompletionPderiv K d, gaussCompletionPderiv_continuous, gaussCompletionPderiv_add, gaussCompletionPderiv_mul, gaussCompletionPderiv_κ, gaussCompletionPderiv_th⟩

theorem as_main : AssociativityEquationRigidity := by
  intro K _ _ _ _ hK M M' M'' e e'' r r'' A B hM hM' hM'' he he'' hr hA hB hE
  have h02 := hE 0 2
  rw [hA 0 2 (Or.inr rfl), hB 0 2 (Or.inl rfl), zero_add, zero_add] at h02
  exact as_core (as_G K 1) (as_G K 2) (fun e δ => as_van e δ) (fullConstantsEqBase_thm K hK 1) M M' M'' e e'' r (r'' 0 1)
    hM hM' hM'' ⟨he.1.continuous, he.2⟩ ⟨he''.1.continuous, he''.2⟩ hr h02
end
end AbsoluteGrothendieck.DeterminantFactorization.AssociativityEquation
