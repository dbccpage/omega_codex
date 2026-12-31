import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.Coefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineLiftingRing
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

def finiteLocalCNL {E : PField p} [FiniteDimensional ℚ_[p] E] (A : Type) [CommRing A] [IsLocalRing A] [Finite A]
    [Algebra (LocalLiftingRing.OE E) A]
    (lam : ∀ o : LocalLiftingRing.OE E, ‖(o : PadicAlgCl p)‖ < 1 → algebraMap (LocalLiftingRing.OE E) A o ∈ IsLocalRing.maximalIdeal A)
    (res : ∀ a : A, ∃ o : LocalLiftingRing.OE E, a - algebraMap (LocalLiftingRing.OE E) A o ∈ IsLocalRing.maximalIdeal A) : LocalLiftingRing.CompleteNoetherianLocalAlgebra E :=
  haveI : CA.IsCNL A := CA.isCNL_of_finite_of_isLocalRing ((algebraMap (LocalLiftingRing.OE E) A).comp (integersRingEquiv₂ E).toRingHom) (by
    letI := ((algebraMap (LocalLiftingRing.OE E) A).comp (integersRingEquiv₂ E).toRingHom).toAlgebra
    exact Module.Finite.of_finite)
  { R := A, cr := ‹_›, alg := ‹_›, noeth := inferInstance, lr := ‹_›, complete := inferInstance, lam := lam, res := res }

theorem finiteLocalCNL_R {E : PField p} [FiniteDimensional ℚ_[p] E] (A : Type) [CommRing A] [IsLocalRing A] [Finite A]
    [Algebra (LocalLiftingRing.OE E) A]
    (lam : ∀ o : LocalLiftingRing.OE E, ‖(o : PadicAlgCl p)‖ < 1 → algebraMap (LocalLiftingRing.OE E) A o ∈ IsLocalRing.maximalIdeal A)
    (res : ∀ a : A, ∃ o : LocalLiftingRing.OE E, a - algebraMap (LocalLiftingRing.OE E) A o ∈ IsLocalRing.maximalIdeal A) :
    (finiteLocalCNL A lam res).R = A := rfl

theorem quot_finite (T : Type) [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [Finite (IsLocalRing.ResidueField T)]
    (n : ℕ) : Finite (T ⧸ IsLocalRing.maximalIdeal T ^ n) :=
  have : Finite (T ⧸ IsLocalRing.maximalIdeal T) := ‹Finite (IsLocalRing.ResidueField T)›
  Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n

end ArtinAllFieldsProofs.CrystallineLiftingRing
