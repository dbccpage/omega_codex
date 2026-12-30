import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
open scoped TensorProduct
namespace ArtinGalois.AinfAnnulus
noncomputable section

section Base
variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

def PolynomialVariableImage : R := algebraMap (Polynomial ℤ_[p]) R Polynomial.X

abbrev AnnulusTensor : Type := R ⊗[Polynomial ℤ_[p]] Q p


def iR : R →+* AnnulusTensor p R := (Algebra.ofId R (AnnulusTensor p R)).toRingHom

theorem baseChangeInclusion_apply_eq_tmul_one (x : R) : iR p R x = x ⊗ₜ 1 := by
  simp [iR, Algebra.TensorProduct.algebraMap_apply]

def AnnulusTensorVariable : AnnulusTensor p R := iR p R (PolynomialVariableImage p R)

abbrev AnnulusBaseChange : Type := AdicCompletion (Ideal.span {AnnulusTensorVariable p R}) (AnnulusTensor p R)

abbrev AnnulusQuotientBaseChange : Type := AdicCompletion (Ideal.span {PolynomialVariableImage p R}) (R ⊗[Polynomial ℤ_[p]] N p)

def annulusTensorAction (g : Γ p) : AnnulusTensor p R →ₐ[R] AnnulusTensor p R := Algebra.TensorProduct.map (AlgHom.id R R) (annulusActionPolynomial p g)

theorem span_le_comap (g : Γ p) :
    Ideal.span {AnnulusTensorVariable p R} ≤ (Ideal.span {AnnulusTensorVariable p R}).comap (annulusTensorAction p R g).toRingHom := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
  change annulusTensorAction p R g (iR p R (PolynomialVariableImage p R)) ∈ _
  rw [baseChangeInclusion_apply_eq_tmul_one, annulusTensorAction, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, ← baseChangeInclusion_apply_eq_tmul_one]
  exact Ideal.subset_span (Set.mem_singleton _)

def annulusBaseChangeAction (g : Γ p) : AnnulusBaseChange p R →+* AnnulusBaseChange p R := compMap _ _ (annulusTensorAction p R g).toRingHom (span_le_comap p R g)

def annulusQuotBaseChangeAction (g : Γ p) : AnnulusQuotientBaseChange p R →ₗ[R] AnnulusQuotientBaseChange p R :=
  (AdicCompletion.map (Ideal.span {PolynomialVariableImage p R})
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : R →ₗ[R] R) (annulusCokernelAction p g))).restrictScalars R

def thetaR (g : Γ p) : AdicCompletion (Ideal.span {PolynomialVariableImage p R}) R := theta p (PolynomialVariableImage p R) g

theorem span_le_comap_alg :
    Ideal.span {PolynomialVariableImage p R} ≤ (Ideal.span {AnnulusTensorVariable p R}).comap (iR p R) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
  exact Ideal.subset_span (Set.mem_singleton _)

def iRC : AdicCompletion (Ideal.span {PolynomialVariableImage p R}) R →+* AnnulusBaseChange p R :=
  compMap (Ideal.span {PolynomialVariableImage p R}) (Ideal.span {AnnulusTensorVariable p R}) (iR p R) (span_le_comap_alg p R)

def annulusBaseChangeTheta (g : Γ p) : AnnulusBaseChange p R := iRC p R (thetaR p R g)

def annulusTwistedAction (g : Γ p) (y : AnnulusBaseChange p R) : AnnulusBaseChange p R := annulusBaseChangeTheta p R g * annulusBaseChangeAction p R g y

def annulusQuotTwistedAction (g : Γ p) (y : AnnulusQuotientBaseChange p R) : AnnulusQuotientBaseChange p R := thetaR p R g • annulusQuotBaseChangeAction p R g y
end Base
end
end ArtinGalois.AinfAnnulus
